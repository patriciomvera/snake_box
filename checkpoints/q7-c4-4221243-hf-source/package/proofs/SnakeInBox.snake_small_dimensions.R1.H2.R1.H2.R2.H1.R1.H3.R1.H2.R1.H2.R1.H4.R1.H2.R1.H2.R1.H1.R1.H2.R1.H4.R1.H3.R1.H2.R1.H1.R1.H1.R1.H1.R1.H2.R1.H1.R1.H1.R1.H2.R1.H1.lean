import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (lf 155653) (lf 12685107379) (lf 9076870068535266394310) (lf 3383707)) (node (lf 1946361877) (lf 47833655336967) (lf 140203773452463) (lf 13087604776)) (node (lf 123705863954585) (lf 62128917192721) (lf 1148555360443678942) (lf 126458870415456)) (node (lf 11879686309) (lf 1826911) (lf 3342663) (lf 11879686309))) (node (node (lf 11074117765) (lf 139101174472877) (lf 13282160193960349040712) (lf 92369177608216)) (node (lf 83573018345606) (lf 99135754527527676485861384) (lf 132507192107185) (lf 123157382692916)) (node (lf 1466531) (lf 186923151458324) (lf 3482023) (lf 1466531)) (node (lf 16040452263) (lf 140202699612319) (lf 3359063) (lf 16040452263))) (node (node (lf 13356032135) (lf 140200551866527) (lf 909419) (lf 10940022812)) (node (lf 120407194837147) (lf 6241787981) (lf 1859795) (lf 1925312)) (node (lf 2751782919) (lf 48934106505241) (lf 3309861) (lf 2751782919)) (node (lf 434227) (lf 1013431976714764448) (lf 3342691) (lf 434227))) (node (node (lf 113810124972175) (lf 1859779) (lf 139104127393965) (lf 10603905054)) (node (lf 8191210140627843104918) (lf 5302181903) (lf 16980598971) (lf 123158724870216)) (node (lf 11342766245) (lf 14967070875) (lf 3506485) (lf 11342766245)) (node (lf 170427658059798) (lf 130307766132933) (lf 3375473) (lf 170427658059798)))) (node (node (node (lf 1597573) (lf 12550824091) (lf 9076870068535266164902) (lf 3539327)) (node (lf 3556941829) (lf 98531217785703672605851654) (lf 8855513644349823500462) (lf 125355600674856)) (node (lf 106113677893785) (lf 132506252353743) (lf 1148553160883421374) (lf 16913301604)) (node (lf 15906218149) (lf 69825498701911) (lf 3490121) (lf 15906218149))) (node (node (lf 1543577607) (lf 139100905906333) (lf 16175145191) (lf 13087473688)) (node (lf 18143619751945) (lf 119311039013061) (lf 1085498367650955440) (lf 15772057652)) (node (lf 55528357437477) (lf 52232641372183) (lf 3178761) (lf 55528357437477)) (node (lf 26941189333009) (lf 1144036915530023070) (lf 3490135) (lf 26941189333009))) (node (node (lf 22541666164741) (lf 12953575613) (lf 1958123) (lf 10469531676)) (node (lf 1286173) (lf 14027432133) (lf 2023655) (lf 13422362691)) (node (lf 127005338443943) (lf 53332287234073) (lf 3424553) (lf 127005338443943)) (node (lf 837768498751226002) (lf 1859683) (lf 3506533) (lf 837768498751226002))) (node (node (lf 7674638256168252850316) (lf 4899512325) (lf 69826572574823) (lf 12080021539)) (node (lf 1318945) (lf 16040730831) (lf 139105000063196) (lf 15772221512)) (node (lf 1433773) (lf 1810525) (lf 3473719) (lf 1433773)) (node (lf 1482921) (lf 1044961022799544484) (lf 3539313) (lf 1482921)))) (node (node (node (lf 873787397950718084) (lf 33538661785629) (lf 57731273498697) (lf 12886081552)) (node (lf 2080579607) (lf 1035937878814244998) (lf 62129856946225) (lf 131952670539816)) (node (lf 123708011454621) (lf 123709085556881) (lf 3187075) (lf 139653412798566)) (node (lf 3288719399) (lf 52232909938719) (lf 3293515) (lf 3288719399))) (node (node (lf 4764917767) (lf 8523341871) (lf 132506789388489) (lf 125354526933016)) (node (lf 10330573015638421454856) (lf 8560262142083443769480) (lf 811059) (lf 1572931)) (node (lf 55528894341157) (lf 1540279456911376406) (lf 3408153) (lf 55528894341157)) (node (lf 62125695639569) (lf 106390194929471084095537232) (lf 3318163) (lf 62125695639569))) (node (node (lf 40134926016521) (lf 869299194305052832) (lf 62129722662957) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 15906480325) (lf 1908953) (lf 15301640259)) (node (lf 57727112241189) (lf 14564270233) (lf 3195179) (lf 57727112241189)) (node (lf 1387141674136125460) (lf 8634112179769926238370) (lf 3424615) (lf 1387141674136125460))) (node (node (lf 10109040946669330530323) (lf 125907840344261) (lf 110620845065368920025317422) (lf 1335363)) (node (lf 53328528777241) (lf 16040845519) (lf 139104060407996) (lf 15301640278)) (node (lf 1925295) (lf 6510321693) (lf 3277117) (lf 1925295)) (node (lf 1384601) (lf 57731273482279) (lf 3506547) (lf 1384601)))) (node (node (node (lf 4630814725) (lf 139100906021045) (lf 57731273269289) (lf 85772107743256)) (node (lf 5838675991) (lf 57729259986953) (lf 111225898279995991999184944) (lf 12080144436)) (node (lf 417827) (lf 119860928987282) (lf 3326211) (lf 17047576702)) (node (lf 11879702695) (lf 123710025195679) (lf 3391829) (lf 11879702695))) (node (node (lf 11208351879) (lf 140200686117051) (lf 16175145129) (lf 131951596797976)) (node (lf 7969714099905612644488) (lf 1794253) (lf 2023635) (lf 15033958496)) (node (lf 6641602578041397330052) (lf 5973401673) (lf 3522847) (lf 6641602578041397330052)) (node (lf 106114751766673) (lf 123710025212121) (lf 3514795) (lf 106114751766673))) (node (node (lf 110511187370119) (lf 811075) (lf 139104396091565) (lf 92369580261406)) (node (lf 52231030448159) (lf 1695823) (lf 8523833403) (lf 2064451)) (node (lf 89464347790445215167578120) (lf 14832853203) (lf 3326251) (lf 89464347790445215167578120)) (node (lf 846776247694688404) (lf 13134568226422340206660) (lf 3342697) (lf 846776247694688404))) (node (node (lf 1220629) (lf 1630279) (lf 140203907735759) (lf 2064547)) (node (lf 88521357631633) (lf 1712209) (lf 14093889002893577404510) (lf 16107044950)) (node (lf 4094042157) (lf 139103053766813) (lf 3178821) (lf 4094042157)) (node (lf 4094124059) (lf 13208337187768711561254) (lf 3187075) (lf 4094124059))))) (node (node (node (node (lf 9518817198302440767492) (lf 12685107355) (lf 9076870068535266394278) (lf 3408255)) (node (lf 1677893637) (lf 56629748359175) (lf 131407143362735) (lf 109962437656616)) (node (lf 106113677910161) (lf 123709085573321) (lf 1148555360443678910) (lf 16913268832)) (node (lf 15906250925) (lf 53332690034775) (lf 3375433) (lf 15906250925))) (node (node (lf 13221601413) (lf 139101174472861) (lf 132506789404901) (lf 98966247473176)) (node (lf 1253401) (lf 119310502125765) (lf 132507057856721) (lf 125356405981236)) (node (lf 1859747) (lf 186922882859028) (lf 3514795) (lf 1859747)) (node (lf 16040583343) (lf 140202699514015) (lf 3408215) (lf 16040583343))) (node (node (lf 1122313) (lf 140200551768223) (lf 876643) (lf 92369446043676)) (node (lf 981871590655615122) (lf 6241755205) (lf 1859763) (lf 16107700336)) (node (lf 6912548903) (lf 6510288969) (lf 3211559) (lf 6912548903)) (node (lf 483379) (lf 1013431976714698912) (lf 3375461) (lf 483379))) (node (node (lf 113810124955783) (lf 1613893) (lf 8855504637150434525356) (lf 123155906297886)) (node (lf 8191210140627843104910) (lf 100949364644900102929432590) (lf 17114816731) (lf 125357748158536)) (node (lf 11879653543) (lf 14698569883) (lf 3522869) (lf 11879653543)) (node (lf 170428463366166) (lf 130307766132901) (lf 3441009) (lf 170428463366166)))) (node (node (node (lf 1204359) (lf 16845856923) (lf 9076870067985174806694) (lf 85771570872336)) (node (lf 1237015) (lf 127007486189767) (lf 9372026984762365821102) (lf 126455112319016)) (node (lf 123705863938201) (lf 123709085573265) (lf 9408965512754617893054) (lf 139653278580836)) (node (lf 15906349229) (lf 53332690001951) (lf 3539273) (lf 15906349229))) (node (node (lf 2617319431) (lf 7084401006900703232156) (lf 15638257865) (lf 109961363914776)) (node (lf 10330320810210796666888) (lf 8560262142083443769540) (lf 1085497268139327664) (lf 131953475846196)) (node (lf 29139809902597) (lf 1540282755513507910) (lf 3391763) (lf 29139809902597)) (node (lf 62125695688745) (lf 1843297) (lf 3539287) (lf 62125695688745))) (node (node (lf 40133852209157) (lf 12953575601) (lf 1925347) (lf 109961632350236)) (node (lf 33537319477275) (lf 14832771277) (lf 17114783975) (lf 704579)) (node (lf 783718705347707014) (lf 15101272265) (lf 3457321) (lf 783718705347707014)) (node (lf 1482805) (lf 6913040483) (lf 3539301) (lf 1482805))) (node (node (lf 7674638256168252850312) (lf 6778626117) (lf 69826572574799) (lf 12080930868)) (node (lf 18144022470681) (lf 14966972615) (lf 139105000063164) (lf 16913072200)) (node (lf 1532077) (lf 6510321755) (lf 3506487) (lf 1532077)) (node (lf 1482905) (lf 1062975421309026468) (lf 3359091) (lf 1482905)))) (node (node (node (lf 1409359877) (lf 1423171021246398492) (lf 57731273498665) (lf 9664225296)) (node (lf 47830836387863) (lf 1035941177349128326) (lf 62129856913489) (lf 16912810024)) (node (lf 123708011454617) (lf 132506252353737) (lf 3227907) (lf 16108052592)) (node (lf 4228259887) (lf 69825364418639) (lf 3342667) (lf 4228259887))) (node (node (lf 4765048839) (lf 8523341855) (lf 15638241481) (lf 126454038577176)) (node (lf 10330573015638421438472) (lf 8560262142083443753096) (lf 203417839222834) (lf 1597632)) (node (lf 88255274378863047984037892) (lf 1540282755446259734) (lf 3473689) (lf 88255274378863047984037892)) (node (lf 106114751783057) (lf 106389051217826615441096736) (lf 3375457) (lf 106114751783057))) (node (node (lf 40134926082057) (lf 1597507) (lf 13429734148749316948012) (lf 15771861020)) (node (lf 8117414155484147122316) (lf 13758931085) (lf 16510681304) (lf 15435874371)) (node (lf 26940786663433) (lf 123159866572952) (lf 3244331) (lf 26940786663433)) (node (lf 1387137825643986964) (lf 1876069) (lf 3457383) (lf 1387137825643986964))) (node (node (lf 12013756563) (lf 125907571875973) (lf 140203907735783) (lf 704547)) (node (lf 53328528744465) (lf 14966972559) (lf 2089087) (lf 15435874390)) (node (lf 1053944579064430754) (lf 6241755165) (lf 3277119) (lf 1053944579064430754)) (node (lf 105565197238424) (lf 57731273252903) (lf 3539315) (lf 105565197238424)))) (node (node (node (lf 9463472261) (lf 139100906021021) (lf 62129454227497) (lf 86871619387416)) (node (lf 5838659603) (lf 99135754527527676485877828) (lf 111225344864161882050265136) (lf 13087703092)) (node (lf 811043) (lf 6241689621) (lf 3350935) (lf 16913399920)) (node (lf 16040468655) (lf 140202833862863) (lf 3473749) (lf 16040468655))) (node (node (lf 13355835527) (lf 106115691307167) (lf 15638012073) (lf 16912678936)) (node (lf 1269787) (lf 1053962173398220994) (lf 2023603) (lf 15302393956)) (node (lf 8412490009117514285188) (lf 5973401625) (lf 3326241) (lf 8412490009117514285188)) (node (lf 132504104607917) (lf 123710025179297) (lf 3539297) (lf 132504104607917))) (node (node (lf 110510650499205) (lf 1614019) (lf 139104127590605) (lf 98966650126366)) (node (lf 86441664369572614550798358) (lf 5436465223) (lf 8255135803) (lf 2064579)) (node (lf 10920940888539839889416) (lf 14832853147) (lf 3375413) (lf 10920940888539839889416)) (node (lf 4228177943) (lf 13134568226422340206628) (lf 3178861) (lf 4228177943))) (node (node (lf 1677893651) (lf 47834058006599) (lf 140203907735727) (lf 98967321215016)) (node (lf 106113677910173) (lf 53331750412361) (lf 14093889002893577404478) (lf 2064470)) (node (lf 7315267629) (lf 139103322218701) (lf 3227973) (lf 7315267629)) (node (lf 8254890043) (lf 13208364209916567142438) (lf 3219847) (lf 8254890043))))) (node (node (node (node (lf 1106053) (lf 12819325107) (lf 8781695141208057757862) (lf 3441023)) (node (lf 3556974613) (lf 56630687948871) (lf 140203773255855) (lf 11274993704)) (node (lf 123705863954577) (lf 132505178595529) (lf 1148555360443547838) (lf 139653010145376)) (node (lf 12684992677) (lf 69825498701915) (lf 3408201) (lf 12684992677))) (node (node (lf 11074183301) (lf 139100905971885) (lf 15638257893) (lf 12886147096)) (node (lf 18143619768341) (lf 119311039013063) (lf 1085498367919587536) (lf 126455917625396)) (node (lf 1351717) (lf 186923151294484) (lf 3547567) (lf 1351717)) (node (lf 16040452239) (lf 1144037465621479630) (lf 3424599) (lf 16040452239))) (node (node (lf 22541666164743) (lf 864796144299262110) (lf 1007723) (lf 98966515908636)) (node (lf 981886983818403986) (lf 7315497029) (lf 1126035161941164210) (lf 2064576)) (node (lf 6912532487) (lf 6510288921) (lf 3375401) (lf 6912532487)) (node (lf 417811) (lf 1013431976446263456) (lf 3391845) (lf 417811))) (node (node (lf 113811198828687) (lf 5167980613) (lf 9298240007368015970476) (lf 16912728094)) (node (lf 8191210140627843072142) (lf 14027448519) (lf 17114816699) (lf 126457259802696)) (node (lf 483375) (lf 16846119067) (lf 3359031) (lf 483375)) (node (lf 1396149972701069334) (lf 1062977070778040516) (lf 3457393) (lf 1396149972701069334)))) (node (node (node (lf 1597575) (lf 1548349) (lf 1908841) (lf 92368640737296)) (node (lf 1677910035) (lf 127007486173319) (lf 1974385) (lf 11275165736)) (node (lf 106113677893777) (lf 123709085556937) (lf 70927023743073) (lf 15772467302)) (node (lf 15906218125) (lf 69825498701903) (lf 3162443) (lf 15906218125))) (node (node (lf 4764803079) (lf 1564735) (lf 15638257833) (lf 10201251864)) (node (lf 10330573015638421454868) (lf 8560226109437932765320) (lf 1007715) (lf 16912908340)) (node (lf 55528894308389) (lf 12617996333166656798742) (lf 3522835) (lf 55528894308389)) (node (lf 26941055115281) (lf 53332690051105) (lf 3178845) (lf 26941055115281))) (node (node (lf 22541666230281) (lf 12953559217) (lf 2056427) (lf 10469687324)) (node (lf 51131384569883) (lf 15906513101) (lf 2023657) (lf 1597526)) (node (lf 1384489) (lf 123709622395033) (lf 3522857) (lf 1384489)) (node (lf 29140480991253) (lf 106993846205060452603936802) (lf 3359079) (lf 29140480991253))) (node (node (lf 7674638256168252833928) (lf 6778560517) (lf 69826438291535) (lf 1572899)) (node (lf 53328528793625) (lf 16040714439) (lf 139104999932092) (lf 139651399532616)) (node (lf 1925293) (lf 6241869853) (lf 3522871) (lf 1925293)) (node (lf 1581225) (lf 1062977070777794724) (lf 3391859) (lf 1581225)))) (node (node (node (lf 4630585349) (lf 106115557187765) (lf 62129454243913) (lf 9664380944)) (node (lf 1677910023) (lf 1646665) (lf 62129856716849) (lf 139649252048936)) (node (lf 303139) (lf 123709085524113) (lf 3252619) (lf 2064491)) (node (lf 7449485359) (lf 69825364418591) (lf 3359055) (lf 7449485359))) (node (node (lf 11208302727) (lf 11732696719070832476190) (lf 15638241449) (lf 10201423896)) (node (lf 14563877015) (lf 12175328519692063703106) (lf 2056439) (lf 13423345736)) (node (lf 88255274414894044026257412) (lf 1777753) (lf 3490073) (lf 88255274414894044026257412)) (node (lf 132504104607919) (lf 106390194929471084095537184) (lf 3408225) (lf 132504104607919))) (node (node (lf 79791760533807327459983364) (lf 565315) (lf 139104396091621) (lf 16912711708)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 2056315) (lf 1925187)) (node (lf 57727112241161) (lf 6376104027) (lf 3260715) (lf 57727112241161)) (node (lf 11363464594523139899412) (lf 55531981545509) (lf 3506535) (lf 11363464594523139899412))) (node (node (lf 14161240211) (lf 918844288368394372) (lf 132507192058063) (lf 1335382)) (node (lf 10625473221738958618640) (lf 16040714383) (lf 69827243532351) (lf 876630)) (node (lf 1417261) (lf 12839366271999406604316) (lf 3350935) (lf 1417261)) (node (lf 4228358203) (lf 13208364209916567371846) (lf 3252619) (lf 4228358203)))) (node (node (node (lf 11074084997) (lf 106115557138605) (lf 57731139051561) (lf 10200834072)) (node (lf 5838725143) (lf 99135754491495030974873608) (lf 111225898279994892218925104) (lf 109963242962996)) (node (lf 1351843) (lf 186923151458372) (lf 3416479) (lf 17047715966)) (node (lf 12819226791) (lf 123710025097375) (lf 3490133) (lf 12819226791))) (node (node (lf 11208417415) (lf 140200686117039) (lf 8855486620552901755048) (lf 139648178307096)) (node (lf 87421711769747) (lf 1679437) (lf 2056419) (lf 15436611686)) (node (lf 1368103) (lf 53332287348809) (lf 3178789) (lf 1368103)) (node (lf 132504104607889) (lf 123709890961569) (lf 3195235) (lf 132504104607889))) (node (node (lf 110511187370117) (lf 1630403) (lf 139104127590573) (lf 12886196254)) (node (lf 7010483411371519295630) (lf 6375989319) (lf 17114833147) (lf 17046683715)) (node (lf 10920940892388331929608) (lf 14967070931) (lf 3391797) (lf 10920940892388331929608)) (node (lf 170428463464486) (lf 13134550210374361710628) (lf 3285391) (lf 170428463464486))) (node (node (lf 3556941843) (lf 56630151028807) (lf 132507191861423) (lf 12886278184)) (node (lf 123705863954589) (lf 62127843434569) (lf 14093889002893577273406) (lf 17046683734)) (node (lf 4094009381) (lf 139103322218653) (lf 3260741) (lf 4094009381)) (node (lf 8254906427) (lf 128108608413863) (lf 3416479) (lf 8254906427))))) (node (node (node (node (lf 1204357) (lf 12819325083) (lf 9076843046387410583718) (lf 3506559)) (node (lf 3557007381) (lf 56630687883271) (lf 9372026984762366017710) (lf 123156577386536)) (node (lf 123708011454623) (lf 114912858284177) (lf 1148555359906676926) (lf 15772450916)) (node (lf 11611185293) (lf 53332690001999) (lf 3457353) (lf 11611185293))) (node (node (lf 13221798021) (lf 139100905971869) (lf 128108608659625) (lf 10201096216)) (node (lf 48929945346057) (lf 119310502125705) (lf 1085498367919587504) (lf 12080472116)) (node (lf 29140078370853) (lf 48934106488855) (lf 3383707) (lf 29140078370853)) (node (lf 1450033) (lf 1008928926708908190) (lf 3473751) (lf 1450033))) (node (node (lf 40133315338245) (lf 1144019871287689390) (lf 1941739) (lf 12886179868)) (node (lf 981886983952621714) (lf 7315628109) (lf 2089207) (lf 17047224446)) (node (lf 88859811084653856798556166) (lf 5973286937) (lf 3408169) (lf 88859811084653856798556166)) (node (lf 12148170899) (lf 1013430876934635680) (lf 3457381) (lf 12148170899))) (node (node (lf 7674638247921714299016) (lf 6778593349) (lf 1957999) (lf 11275624488)) (node (lf 8191210140077751713934) (lf 14966989007) (lf 139105067180253) (lf 13422649416)) (node (lf 10994736881380318609442) (lf 9224371956933029675162) (lf 3408183) (lf 10994736881380318609442)) (node (lf 1581237) (lf 1062977070778040484) (lf 3482023) (lf 1581237)))) (node (node (node (lf 1597587) (lf 33539064504349) (lf 62129454243941) (lf 98965710602256)) (node (lf 47830433718291) (lf 927851487757353094) (lf 70926084202605) (lf 15771959336)) (node (lf 123705863938193) (lf 132506252353741) (lf 3162371) (lf 16913317990)) (node (lf 1433647) (lf 69825364451415) (lf 3244363) (lf 1433647))) (node (node (lf 2617434119) (lf 8523341883) (lf 16175145189) (lf 123155503644696)) (node (lf 10330573011789929414664) (lf 8560262138234951729288) (lf 1007667) (lf 139650057355316)) (node (lf 55528088969221) (lf 1540282755513507862) (lf 3375385) (lf 55528088969221)) (node (lf 62125695672361) (lf 70925010313249) (lf 3277149) (lf 62125695672361))) (node (node (lf 40133852274697) (lf 12953559201) (lf 1941613) (lf 125354795368476)) (node (lf 6936696433977169445004) (lf 14832738501) (lf 2023641) (lf 15033172035)) (node (lf 22542605918217) (lf 15101272217) (lf 3162411) (lf 22542605918217)) (node (lf 1387141674136125476) (lf 15504023779) (lf 3408231) (lf 1387141674136125476))) (node (node (lf 1543675923) (lf 97926681079912863791333380) (lf 69826438291503) (lf 1573027)) (node (lf 18143888220177) (lf 13893165199) (lf 1139548160517701820) (lf 15033172054)) (node (lf 1532079) (lf 6510321741) (lf 3178813) (lf 1532079)) (node (lf 1581209) (lf 1892455) (lf 3424627) (lf 1581209)))) (node (node (node (lf 4630683653) (lf 139101174472891) (lf 62129454243881) (lf 126453501706256)) (node (lf 47830433718279) (lf 40136939708425) (lf 111225898279995991999184976) (lf 12886376500)) (node (lf 319523) (lf 132505178546321) (lf 3293443) (lf 2064619)) (node (lf 7449600047) (lf 140202833862875) (lf 3375445) (lf 7449600047))) (node (node (lf 13355786375) (lf 106115691405471) (lf 16175145161) (lf 15771828248)) (node (lf 14563942553) (lf 1695949) (lf 2023651) (lf 1572950)) (node (lf 125906229502117) (lf 6510288983) (lf 3522841) (lf 125906229502117)) (node (lf 132503030849681) (lf 106390194929471083827036192) (lf 3490145) (lf 132503030849681))) (node (node (lf 110510650499207) (lf 581699) (lf 139104396091597) (lf 139648446742556)) (node (lf 1302559) (lf 15906480269) (lf 8523833435) (lf 16107044931)) (node (lf 10920940892388331929636) (lf 14967087323) (lf 3309867) (lf 10920940892388331929636)) (node (lf 1387141674136010772) (lf 57731139018789) (lf 3539303) (lf 1387141674136010772))) (node (node (lf 7748434236364146507923) (lf 1026932878448541828) (lf 132507192058031) (lf 15436374118)) (node (lf 88521357631641) (lf 8781650092566125265038) (lf 69826438225983) (lf 1925206)) (node (lf 3288703013) (lf 139103322218715) (lf 3547567) (lf 3288703013)) (node (lf 4094124083) (lf 13208364209916567371814) (lf 3449251) (lf 4094124083)))) (node (node (node (lf 13221568645) (lf 139101174472885) (lf 62129453998121) (lf 10939990040)) (node (lf 5838659591) (lf 99135754527523827993837576) (lf 132507192107241) (lf 12080300084)) (node (lf 1368227) (lf 1531274456746983444) (lf 3449251) (lf 1368227)) (node (lf 11745419407) (lf 140202833862815) (lf 3539285) (lf 11745419407))) (node (node (lf 13355901063) (lf 140200686117023) (lf 893035) (lf 86871887822876)) (node (lf 102815008792731) (lf 5436448837) (lf 2056371) (lf 1572971)) (node (lf 3154452519) (lf 53332287348761) (lf 3227941) (lf 3154452519)) (node (lf 1466419) (lf 1013431976714764496) (lf 3309923) (lf 1466419))) (node (node (lf 96217938927759) (lf 1728707) (lf 130307497500845) (lf 10603749406)) (node (lf 8191075032088930599054) (lf 7449731143) (lf 16980599003) (lf 13422477384)) (node (lf 10920940892388331913224) (lf 16846151899) (lf 3473717) (lf 10920940892388331913224)) (node (lf 170428463464470) (lf 13134568226422339960868) (lf 3342703) (lf 170428463464470))) (node (node (lf 29139004497941) (lf 56630687899719) (lf 140203773452495) (lf 11274838056)) (node (lf 106113677910169) (lf 62128917192777) (lf 14093884496544365527102) (lf 125359358771296)) (node (lf 7315365933) (lf 139103053652125) (lf 3227975) (lf 7315365933)) (node (lf 12819341499) (lf 131407143297191) (lf 3359103) (lf 12819341499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7e13f833d0655 0x1c8614283870655 0x8e611c823d02e5 0xcb211ec5fd0b89) (w 0x2c429785270b42 0x70404281d08b8b 0x1c9630085a08e47 0x12c40f047278b06)) (q (w 0x148c2e9856b07f2 0xcb42d385a90a42 0x148613f84190286 0x14bc394c6010ac9) (w 0x2140e080ad03be 0x8c409f81dc8e57 0x14f42a9813302ce 0x143c28985110a2a))) (q (q (w 0xcec056453d8006 0x1c94297472d8132 0x77a398c32f0e5f 0x18142b584fd095e) (w 0x16942d4851f0a46 0x1cd60e081de8e67 0x13742744737813a 0x1cee19c83208e73)) (q (w 0xcc22ffc6010bfd 0xcba39ec339013a 0x2741ca873f8e66 0x19f23a1c3390e83) (w 0x1154351474583e2 0x5ca3a3c6ab0d5a 0x1b8211bc2370476 0x18ba11dc351069e)))) (q (q (q (w 0x8ee11d862b0696 0x165a370c4dd09d9 0xc7c3a4c5a10c02 0x1d160f787448e97) (w 0x198e08980ff0cc5 0xc8a3a6c6010b65 0x17ac259474f8e92 0x89427645eb8a4e)) (q (w 0x10ac269475189ba 0x179c2d347538992 0x156a3abc5d30eab 0x17f42cc47598e52) (w 0x1aea3aec5b50eb7 0x18c23afc67d086a 0x16823b0c62b0866 0x16e42db474d8e9a))) (q (q (w 0x14742ae81d28b6f 0x18840f686248ec7 0x137427547658e8a 0x18fe084863e8ecf) (w 0xf1a2b2c56503b9 0x131c37e47698626 0x173430085e08ed7 0x1db622a84f08bc3)) (q (w 0xad42ab85b10b21 0xb84195476f82ce 0xda410684ec85c3 0x59c28d85588ee3) (w 0x1dce25883dc8ab3 0x5ca3bac22709d9 0x17f42ae477789c2 0xdfc22b84f08ef3))))) (q (q (q (q (w 0x16742dc856088af 0xc8c3bec1d30ef7 0x171c2f3859a8eff 0x1e0e1ee83230f03) (w 0x16723c2c4c709a5 0x42435c459d8b72 0x18042e641098216 0x1e261bc82ba8f0f)) (q (w 0xf122abc55702cd 0xf023c5c101073e 0xdf43ba478d86b6 0xd5c16782ba8f1f) (w 0x1e461e283c705d6 0xdf426984b509d9 0x1e5626484d28f27 0xe923cbc33507fa))) (q (q (w 0x37417583a586c2 0x14942d5479981ca 0xcaa3cdc56d0666 0x16923cec5230b52) (w 0x1e7e19586050bee 0x144a3d0c4dd0a01 0x1e8e00185530bea 0xf941f4818908c9)) (q (w 0x1e96112817288cb 0x15262f185f70a91 0x163a10cc2190f49 0xe2419547a58bea) (w 0x16642fe85848f4f 0x1eae22d83e48f53 0x7723d6c45b07cd 0x8a40b947af8382)))) (q (q (q (w 0xdfc3c4421b8436 0x1e2609683dc8453 0x39406f8207048d 0x91e28d851881bf) (w 0x16a228cc18502e5 0x1ec62b5851b8b72 0xc823d9c12d02ad 0x5ca3dac371010e)) (q (w 0x137c27082bb08c2 0x8a410d84f109da 0x8cc07d861a8453 0x70411181dd04a2) (w 0x6740cc814903e6 0x18dc09e811f0452 0xd4c145863b0396 0xeac264825d09a6))) (q (q (w 0x16a4291856b07fa 0x149c2cb87b50c32 0x9e41c4832b0b42 0x79c31242298f2e) (w 0x8a43dbc62308c3 0x4b420e83dc8453 0x18f4114862c8f73 0x148c2b587ae8453)) (q (w 0x1eee116832b0b52 0x52c3dd81e90c45 0x140c1c0819d0c5a 0x47c13c84dd0a02) (w 0x8a431d8041027a 0x8a63cb83ff0992 0x1eee35d82670d69 0x1ef625481830949)))))) (q (q (q (q (q (w 0x58e0cc81630295 0x782272c4e502e5 0x70419687bf8f62 0x16e42c4432d8132) (w 0x1f0619686968b13 0xc7229bc5250a6d 0x20432247c384ce 0x145428980028f8b)) (q (w 0x145629385648a27 0x159619087490f4d 0xc823e3c19d0295 0x66412845998b32) (w 0xbe425247c9833a 0x2fe05f80e08f97 0x1a8a3e6c04d0161 0x15323e7c69d04ce))) (q (q (w 0x14942b6454d8a4a 0x2140e081d28adb 0x149629285628fa3 0x16622b1c7a302cd) (w 0x154c0b347a3810a 0x163e2c782b48aa7 0x179210ac21502e5 0x58c25445e58bce)) (q (w 0x17f429847d3823e 0x8f42a3455d8aba 0x1f5e04281d28fab 0x1f6604882330e55) (w 0x14cc2c3c5e70b0d 0x1f1604287c48fb7 0x2ca039c0730391 0x1ea419147db8fb6)))) (q (q (q (w 0x1f7622e83e68f53 0xc8a3efc5fd0f45 0x78a3f0c3e904c6 0x3c432347e38122) (w 0x1f9e3ad85308fcb 0xa3f4c36f0639 0x1f8a287c5110a1e 0x14742cc45118466)) (q (w 0x1fae0f386c48b33 0x152a3f6c3710641 0x1cbc198454b8bce 0x168a3f7c0990e5a) (w 0x1fbc19883ad0fbe 0x4f413c8099065a 0x1ab404286fb0f2e 0xcc23efc2290fd6))) (q (q (w 0x2640e087f18f7e 0x139622684e48fe7 0x1fd619087e70159 0x1fde08f81e90295) (w 0x1fda3fcc2630639 0x57433e47f78082 0x2a40a48493092a 0x15941da87f70762)) (q (w 0x168429385b30a8a 0x78425784f90f82 0x148c2b5813d0132 0x147c30283890b52) (w 0x9e43cb87a70b4a 0x124e2cc85668153 0x58a24ac4dd0a05 0x8b40f14163823e))))) (q (q (q (q (w 0x1abc0f386c68a3f 0x78c11684950b4b 0xcc42d485230ad6 0x12523fbc0990fe6) (w 0x1adc37e81ed0f8e 0x1f1e09e811f0fee 0x1fde11180fb0f91 0x1fdc3e287ed0c89)) (q (w 0x165c39982330cb6 0x168435585270a1a 0x2643d38389065a 0x40c30a47fb827a) (w 0x22c026838101ca 0x16d405680b3076a 0x1f6428e86610a62 0x2141b880f10f46))) (q (q (w 0x198407487d88a3b 0x193411187f70f92 0x1a1434f850d0a3a 0x67c0ce87fb0df2) (w 0x47c0f681e70296 0x3cc18d872c8a3b 0x19c20d861107b2 0x113c22d82d70d76)) (q (w 0x12c426f84f10576 0x7840cf8775044e 0x15ac33e814b0c8e 0xda41b8852f0b86) (w 0x2a4293852303d2 0x14342d085a90f82 0x1b0c04c87a70712 0x12a428e86b70d82)))) (q (q (q (w 0xa9c14587c702c6 0x1f7c2698353054a 0xeac264827904ba 0xff4020813d023e) (w 0x19e114879707fe 0x2a6096841d02b5 0x1a5a03bc0bd00ed 0x19c0f5816383de)) (q (w 0xc6e30085448453 0x197428ec2330e85 0x1ad436180e50a1a 0x7bc05b80b50d6e) (w 0x6640ce84a909a6 0xbac08f814d0296 0x97414782ef05ca 0xff426487450082))) (q (q (w 0x1b1a0ccc06707fe 0x6643d0852383de 0x974264828f05d6 0x66603383ff0082) (w 0x664293c35109a5 0x66603383fd0992 0x1fc4072809d0cc9 0xa3c0cf819d05d6)) (q (w 0x2dc05a814b0df6 0x70426981f106a2 0x132408f813d0332 0xff4020825d04f2) (w 0x19e11480670f2e 0x13120ccc351051d 0xcc20cfc20b0412 0x8520f2c1e50f62))))))) (q (q (q (q (q (q (w 0x6642694215843a 0x66612e850905d6 0x1c1410ec34f09a5 0x6740f8814a8453) (w 0x10408f82290332 0xa3c1a587028333 0x125428482eb09a6 0x97408f814b033a)) (q (w 0x1fcc37d419d8082 0x134c19a863b0d5a 0x8a613c813d09ba 0x1d0e311833b0d3d) (w 0xa3c3cbc34b09a5 0x7a4114850105d6 0x13241fe8067033a 0x1e8e020825d07fe))) (q (q (w 0x1bbc350833b0659 0x14041c087a30c5e 0x7a413c813d0452 0xff41ff8067033a) (w 0x1fcc37e419d8992 0x169413c8795066a 0x6640ce813d0c7a 0x13241fe83ff00ce)) (q (w 0x67630085c28333 0x8a6119809d03c9 0x1fba196c28b06a5 0x14c0ae43fd8676) (w 0x17c03543ff883e 0x1e8e23484f88b4b 0x132421283cf080d 0x5662a681588f63)))) (q (q (q (w 0x16823e0c2670645 0x1d2419047c78636 0x1c5c10a47df865e 0xe7c2824215843e) (w 0x1fde3dd83228fdf 0x1fee1fd87570661 0x1dba3fec2ed0915 0xa7a237c46d08de)) (q (w 0x17dc2f1476f8e4e 0x12661fb85d10932 0xce439d87490661 0x17541fc45d184fe) (w 0x7942d484b10b72 0xc341e341e58662 0x10dc38945a986f6 0x1e041ec45e38dd2))) (q (q (w 0x1e062f385d28e93 0xa543e783390645 0xc6e18d85cc8fff 0x14022e6c4af09fd) (w 0x179c2e3480188ce 0x179e22a84ea8b8f 0x113422384eb0e2d 0x6760ce85a09007)) (q (w 0x9fc133833107ba 0x12f428145a18796 0x201e16683c6900b 0xfda123c2470005) (w 0xf2c1fc48098796 0x9fc3fd480b84fe 0x1394281480d88d2 0x174c3aa832e901f))))) (q (q (q (q (w 0x1d5619c832e8ba7 0x2046110821702e5 0x1b0a302c60509f1 0x15dc29c48138362) (w 0xad43d2857a8a73 0x12f41f5457b84de 0x141240ac4e90f4b 0x205e27281730482)) (q (w 0x141e28384b50a11 0x47401081870275 0x72609081c8830f 0x1222149c25d0525) (w 0x112424344898892 0x98613083d0890f 0xc62147c25d051d 0x96c13b425f84be))) (q (q (w 0x9d612d827484ef 0xa4208fc11f0295 0x1124245414b84ba 0xa46223846284bb) (w 0x4e209dc11d0275 0x8240394139823a 0x82622487fc80e7 0x51a18cc43f08a5)) (q (w 0x9541374147822e 0xa2612b828884df 0xf321e8c44108e1 0x45409943cd8886) (w 0x4d608a81348267 0x202a229c3370f4d 0x96c3c844638822 0x122e19b856488e3)))) (q (q (q (w 0x2032170c39305c1 0x11042374509882a 0x14f608a853c88df 0x1c2001c5170005) (w 0x14b403845178a56 0x14ae2a7816680e3 0x59a296c55102cd 0x163415a41678aaa)) (q (w 0x15462c882b48a9f 0xb8a15ac5930569 0x17041e642e38b2a 0x15962de83cc8aab) (w 0x12ca1e6c5bf0799 0x17bc259458d8bda 0x164e2f984b28b23 0xb8a259c5f10965))) (q (q (w 0x17f428b42e38c02 0x16362fe858c8a2f 0x14d22c8c5f70b21 0x15dc03845358b72) (w 0x14ae2fc852a80e3 0x14b22a7c5f90a9d 0x17ec2b2452d8bf6 0x14fe2fa853e8acb)) (q (w 0x15f22bbc5f50afd 0x17740b3457d8bba 0xe2d8800282cf 0x14ea2a8c5b10aa1) (w 0x96c008453b8aea 0x94e129801084b7 0x422bac6810021 0x1b6c008457f8d66)))))) (q (q (q (q (q (w 0x16c636680108b2b 0x422dcc6290021 0x3c15d40118d36 0x2600482ba801f) (w 0x982006c00d0575 0x48403941238246 0x486338825280e7 0xf32129c11b0aa9)) (q (w 0x46c2b242618236 0xaee33385748237 0x16521e6c66f0afd 0x19d42d845558cf2) (w 0x15d630f85b88acb 0x1682008c66b0021 0x4b41ef457f8822 0x4b43b981ce8b2b))) (q (q (w 0x16c600e813a8b43 0x16863bc823d0b41 0x13b22dcc56d03bd 0x9122dec2910316) (w 0x13743d085050346 0x1aac23486a48b7f 0x16f62de84e88b83 0xc040af85490939)) (q (w 0x1b2180c1b1009a 0x20418f406d831a 0x152617f82a0893b 0x177605987e7063d) (w 0x1dda2f6c75b0645 0x17be27884ed0306 0x5ca2f8c4dd0a09 0x144a2f9c1b90366)))) (q (q (q (w 0x50c1fb45f5811a 0x20222fbc3cb08d2 0xeb419045f98286 0x17f60e281de8bf7) (w 0x18061b583850769 0x18a627582d50521 0x191a338c0910fe9 0xfe207cc61101f2)) (q (w 0xb5427646818286 0x3400783cc8d37 0x5040f046b38012 0xf2c23483f48d9b) (w 0x17d604a85f48db7 0x36a3b9c09103bd 0x59c2b940db8a72 0xc7211ac1f5046a))) (q (q (w 0x176c18c453984aa 0x77221fc43f0a9e 0x5ec18c4573845e 0x15ce0e185728633) (w 0x2022018c03107f1 0xc20cac1950322 0x8b40ee4031805e 0x1e4622c82368eef)) (q (w 0x1ff60ec84bf09d9 0x13a2163c2c707b1 0x9c12d480b889e 0x20360a781e084b7) (w 0x85240cc54b02b9 0x96a10ac21f0cf2 0x1b04359411d823a 0x13ee26c84fa84b7))))) (q (q (q (q (w 0x1e82048c09103c1 0x11643b346b388f2 0x1e442554225844a 0x342b2479184a2) (w 0x159637b800f0012 0x203a18dc31b02b9 0x203e0dd81b50472 0x50c1ee87d502b5)) (q (w 0x50c0ad47d58796 0xc5c08187909037 0xb7c1fc4791837a 0x50c1e584130bf2) (w 0x207e23384f8903b 0x101c20081a102e5 0x13b422c84bd09c2 0x1384275482189e2))) (q (q (w 0x476006811c9047 0x11cc28084bd0805 0x12f420048258852 0x209423980670a02) (w 0x15b42eb48258852 0xe341c2858e904f 0xe3628a8544870b 0x5ca28ac22708ad)) (q (w 0x33a0dac1bb036a 0x47a414c1d9030e 0x20ae20384010342 0xaaa091c44b0245) (w 0xaaa00fc2b1003e 0xb2c277482d84ee 0x68c24444ef859a 0x1a6e34d8766905f)))) (q (q (q (w 0x20c623d82430a05 0x972419c1e70d6d 0x167418e483585d2 0x5140f048378b92) (w 0x155c2a980030bea 0x95414d86c89073 0x6c034483b84ae 0x664201401b80d6)) (q (w 0x1a626384f30802 0x6661ce83030789 0x20f626384890a05 0x1312149c2eb0525) (w 0xe04195483f84be 0x210e22a84e89083 0x203a422c3690781 0xcba407c4cb08e6))) (q (q (w 0x9ba3a6c3b50e9a 0x100a2bcc50f0af2 0xf9a423c40100ce 0xf3c1f24849879e) (w 0x99c24e484b884a 0x10941e78846893b 0xb84171484d8992 0xb86392846b04f6)) (q (w 0xfe2171c75707e9 0x131c2f8446b8eae 0x1d263a48322909f 0xf1224ec3470939) (w 0xd5419048518626 0x214e04c833086ab 0x1a6242ac3cf0989 0x79c42bc20d0e46)))))))) (q (q (q (q (q (q (q (w 0x7a433f485989da 0x2164358485b8d32 0x14941ad83650db2 0x1b241a088530b56) (w 0xc8a42cc6cb04ae 0x3a41e0485d810a 0xd2c1e0485f8696 0xcca430c36106b6)) (q (w 0xff2399c3950e66 0x44432488638102 0x95c42f88610d62 0xc7a42fc35b06c2) (w 0x215a430c08106e2 0x1b6432484ed0eea 0x168c292875b10c2 0x1b3c19f88530b56))) (q (q (w 0x95412b885910be 0x215e365835b06ca 0x189c42cc1ef0d61 0x119c426485790ae) (w 0x218608083c090bf 0x219612b833b10a5 0x742430c34f10c1 0x69407248678ef6)) (q (w 0x19407248698a0e 0x36e06d85aa80cb 0x21ae08581010185 0x1cce04e82570e65) (w 0x36e12b80db0665 0x21b600780090241 0x62409c486f8612 0x21ce11184f090e3)))) (q (q (q (w 0x1a0612c82570d01 0x192437c30f10dd 0x7c4164065873a 0x137411084ea803f) (w 0x16e42d5482d88ba 0xb9427780088b73 0x1b2a157c2b3055e 0x17aa277c08507fa)) (q (w 0x20c243ac25909aa 0xb34004483189ba 0x1b2a43bc3c7073a 0x21ee392887990ca) (w 0xc8a43bc8770781 0xcd443ec8750b2e 0x95436a808510ee 0x138406381c10242))) (q (q (w 0x954042887c8243 0x1b3c1a288778382 0x138406380fb0242 0x189c11184f109da) (w 0x21ec2cb412183de 0x1b3c04283450646 0x7bc313812106fa 0x215c12a81e70d32)) (q (w 0x21e431341218d62 0xc942cb872503de 0xda43248255010e 0x21ee29285ca90f3) (w 0x79c27688790d31 0x48406282030416 0x1d2a090c8570d62 0x95403f88650676))))) (q (q (q (q (w 0x2141fe420386d2 0xdf432f86cf01da 0x95c1018649017a 0x189c0f386990d96) (w 0x80e35884ed03de 0x1d2e2f5855b03a1 0x7bc313833b10ed 0x1ac436581e70d32)) (q (w 0x21de0e0877290af 0xc92101c8570405 0xcec3a7485786d2 0x1b2c03f825510ca) (w 0x88c10f86490d32 0x80c42c86270d62 0x106434041218242 0x1a060f8867e8407))) (q (q (w 0x1cda437c6d510dd 0x134a3cdc09d0f36 0x21f626488798852 0x36e119839501b5) (w 0xcca43fc4250f29 0x21da440c2570132 0x2143a748778466 0x95419a86cb10ca)) (q (w 0xfd426a88008e9f 0x96412b87870bd6 0x48609086d89003 0x1b62400c8010db9) (w 0x444358488386fa 0xa7c3938852910b 0x189c20f80530682 0x95c0f481eb0cfe)))) (q (q (q (w 0xcf429c472784aa 0x5ac062837d0d9e 0xda41ad82d50522 0x73c10684ed09d6) (w 0x172429288750b3a 0x4b43dc85cb0b86 0x10b4212867f0da2 0x132412c825509a6)) (q (w 0x1c9c34c86d90382 0x3f41e04727891a 0x1c9c43c86d690eb 0x48400587530d92) (w 0xd4a393c4c90d96 0x1ac243cc3ab10b2 0x222634c888783ce 0x1b3c1a786270e9e))) (q (q (w 0x217243cc8790e9f 0x1d6c444885d84aa 0x189c432888b8b46 0xcd4365887906a2) (w 0x80c42d47278e4e 0x169c3ad878110ba 0x189c36488650b46 0x1b3c19a834f0696)) (q (w 0xb9c187800c90b7 0x21e61e083c706c2 0xe0431388610cbd 0x95c19588650e7a) (w 0x1a04313473d8672 0x1d6c3c0885d0406 0x1b3c39e85a30b4e 0x1a0644386990672)))))) (q (q (q (q (q (w 0x22c313886b01c9 0xe7439285d110ca 0x165c0318207010e 0x30c0628649001a) (w 0xd6c1be837b0a72 0x1a6419c868106d2 0x1b4c00586d5110e 0x81c41e40638d9e)) (q (w 0x31c1d4816f0416 0xf1c43c836105ce 0x30a103c00b0782 0x1b62105c361110a) (w 0x1412031c6cb00c6 0x1a062638501105e 0xd9434080db0db9 0xc341818313001a))) (q (q (w 0x81c074820b077e 0x1b3c00580bb0daa 0x18c36486d310b6 0x2ee365865f013a) (w 0x2ec1ad88830185 0x1e3205dc6cf0016 0x16a400680c386c2 0x1b6435881070332)) (q (w 0x18c36480bb0daa 0x1c9c36986cf10b6 0x1a02031c1210d96 0x50c3f940bb8332) (w 0x1a64313867f067e 0x95c0f381ef03da 0xcfc42940db8d62 0x36c365412184ae)))) (q (q (q (w 0x18e03187270da6 0x94206dc1ed0d61 0x201c27842078942 0xd6e0e0858c8417) (w 0x21b21b0c00d10dd 0x115441144a1801a 0xc2436a83608d03 0xd8636a84a08613)) (q (w 0xfa2250c37706cd 0x219c19146d5879e 0x1cf61bd86d88e4f 0x4041d4478d877e) (w 0xf1c08986b08fe7 0x2642dc41138e7a 0xe0436581c11102 0x1b7412786e08e7b))) (q (q (w 0x41c32f873d0466 0xdec1df83c70d62 0x1cf636c81130c4e 0x14e61b4833b0a71) (w 0x184c0f4804d0cfd 0x218c2e28649021e 0x3a404c82570676 0x168c3ad8539078e)) (q (w 0x1b2c08986271102 0x80c369410f8702 0x44e21b84290d92 0x1cf434c810f0f19) (w 0x14e619c86ca821f 0x1c8a2e2c6db1001 0x8cc3cd4649841a 0xe6439ec6dd0cbe))))) (q (q (q (q (w 0x1e361c08257072e 0xd841ce839b0e79 0x1b2c1c082570f1a 0x13bc313473d9112) (w 0x216434c80e904ae 0x43c39e83c5110e 0x1b4429c87c2821f 0x80c09e86d30f62)) (q (w 0x15343ad878702ba 0xa742c585850b06 0x1b2430981b100a2 0xc0c18582e50dae) (w 0xda41bb83610612 0x103417c825504ae 0x12f42de44ef89a6 0x4f436987b10816))) (q (q (w 0x15343c3815d0406 0x14414e858b0b06 0x1b5c36486130362 0xc0c18582e905ca) (w 0x95412b83610612 0x93c35842e985f2 0xf0417484df09da 0x43c269840d09de)) (q (w 0x178424d42e98db2 0x107c0d884690406 0xc2c36b86c90c26 0x113c1b083090606) (w 0xbe403184e906ce 0x80c028831a8817 0x1b24309841f0362 0xc24181830b0dae)))) (q (q (q (w 0x50c205837706c2 0x131c26486dd0da6 0x1b6417484b50972 0x123c36b4203821e) (w 0x1b44206811307b2 0x13fc264885509a6 0x50c0df84af0da6 0x1e0430381e303be)) (q (w 0x169c28d856d047a 0xccc39985ab0b46 0x1b7432f809d0466 0xd741cb835f0732) (w 0xe0417386cb06c2 0x96412a82570406 0x1e3434c4113821e 0x10e4269420383d2))) (q (q (w 0x1b641bb85bc85d3 0xc6c26f86d88637 0x19fc17484d3086a 0x1e1c2e242e98226) (w 0x704027829d0b06 0x7a40f886990c4e 0x1b44206825504ae 0x134c21686d3086a)) (q (w 0xc2c36b86c90c26 0xd84184830305ce 0x19fc08782f905d2 0xce441d42e98226) (w 0x10541fa85d50b12 0x1b2c12c8257052a 0x1b4c26386dd08d2 0xddc36c431b8992))))))) (q (q (q (q (q (q (w 0xc0c1b0833386ce 0xbe4031831b0d92 0xba425c84b5021e 0x1b5c19983088637) (w 0x12d408780630636 0xd82031c2e90972 0x1b2c03182e70406 0x18e08781130cfe)) (q (w 0x205436887b91111 0xb24165825904aa 0x57c09286d9059a 0x162c2c2854d047a) (w 0x107c02881b1053a 0x95412b80db0cfe 0x1b5c18686c905f2 0x18c1888613061e))) (q (q (w 0x1461d5874f021e 0x189c090833f1115 0x1b2c02886cf10b2 0x18e3f380ae80a3) (w 0x12a206dc2270ed9 0x21c41f2410f860a 0xaca089c4c107d2 0x137442141218626)) (q (w 0xf641b4880a82bf 0x80e0e6858c8363 0x1d9214ec39b0d65 0x21439642b38132) (w 0xb2e0cd825c8593 0xa7a174c28508a5 0xa7e231827f029e 0x13a43b684e10a31)))) (q (q (q (w 0x6840138275059e 0x115420083e507ce 0x134c1a583cf0f62 0x1a5a184c4290992) (w 0x20404286470eea 0xc6e0138138861f 0xcce1f383e5030a 0x11543b684e9097a)) (q (w 0xd7e1138646867f 0xd8603e8089048d 0x24006800f0ae9 0x26419743678c6e) (w 0x7fc0b9440b8e4a 0x10d627684e90316 0x114e25e822309d5 0x14fc04f86cd0265))) (q (q (w 0x123e2ab85530006 0x13060d282f50911 0x1d52277c1e70cd9 0x1cdc04e856b0a36) (w 0x14e602680b28a33 0x7822bac78107ed 0x1efc19745898132 0x171626584948b17)) (q (w 0xbb414745e188e6 0x11e408746138806 0x46408b8588821f 0x4662398068822f) (w 0x4543e88759022d 0x1da208ac4ef0cd2 0x6341484117869a 0x7bc30e434d85ae))))) (q (q (q (q (w 0x13b208ac66d022a 0x1d8c2a344ef86fa 0x11ee23d88108b13 0x46230ec2e7078d) (w 0x9c13a41198852 0xf9c1f2837f004f 0xdec105462789e2 0x149410681ce8417)) (q (w 0x19a611184568cbf 0x19ca150c0430541 0x9641304115822a 0x94e12c825284c3) (w 0x209208dc2590235 0x132442342598996 0x19ce26385048cdb 0x17da33fc4c910a9))) (q (q (w 0x103c36d45f7882e 0x1a6e26e869a8d33 0x14222bfc3390afd 0x104c3ea45098672) (w 0xb861c982e08d67 0x101620284b70811 0xcfa204c4130bf1 0xbf4170433f885e)) (q (w 0xdac1b782b485c3 0x17e61e5878885fb 0x47206dc37d01b5 0x80c191411d801e) (w 0x13c41a680d48407 0x1bc0188562869b 0x74c0e7819303ea 0x14943d781e102ae)))) (q (q (q (w 0x50c0e0856d0a9a 0x5e40e74193822a 0x1534292819302ae 0x55a0c9c1430382) (w 0x104c0ca8197071a 0xa0cac4090286 0x78400b803100de 0x8f439481d307ba)) (q (w 0x7042a385450ef2 0x104c09683cb00a2 0x74a00bc1150286 0x70429281930026) (w 0x124418c401380a2 0x172c1ee83db058a 0x5c0ad81570026 0x104c2ab852b0bb6))) (q (q (w 0x7040ca83cb0286 0x4542048441025a 0xc6162843e802f 0x5c01884db0b25) (w 0xf741ed849102f6 0x207402880130b96 0x56c0ab84090882 0x4e1e581430826)) (q (w 0x15e2018c2530bd5 0x1dec0eb406f822a 0xda4106832102f7 0x205a0c9c4e909d6) (w 0x197426382251062 0xe041c4838b0d8e 0x7820cac6c10cde 0x2643ef41978286)))))) (q (q (q (q (q (w 0x184218cc625044b 0x11f407984a9036e 0x11641828173015a 0x137c27084f104b6) (w 0x191c3ba8515044e 0x19bc18c836906e2 0xcbc2d585370d82 0x2641a586b9032a)) (q (w 0x10dc19a83510c4a 0x3f4063438d8d6e 0x4ec06980d5000e 0x13c40f48459030e) (w 0x138406d822703b2 0xc3c32384bf09be 0x191a06dc0790102 0x20406d818786fa))) (q (q (w 0x36e35c81eb0c4a 0x124612d84750cd9 0x1dd40a183790d7a 0x6fc25f84c303c2) (w 0x1ef42d844bf8a2a 0xc141968475055a 0x137c1bc87748987 0x16ac026815889b7)) (q (w 0x184409284130286 0x6dc3fe86bd065e 0x19b40ca8099034e 0x1ae435b84a900f2) (w 0x1aec1a58305071a 0x7a433e847d0eda 0x56619a81eb0c4a 0x1ff42ce80790fed)))) (q (q (q (w 0x1acc1ec81250b92 0x1eec278844f0796 0x1ad402986bb083a 0xb9414687d2836f) (w 0x6dc35e88210806 0x19bc269833502b2 0x19f423e876d0d82 0x5660f5862503d2)) (q (w 0x1af435a8347036d 0x18940ac8429086e 0x1db40f481eb0cfa 0x12f4270845902e6) (w 0x19bc3ba84f1096a 0xc620acc2270d82 0x7ac3128345032a 0x5641be86b906d2))) (q (q (w 0x20cc26d851504b6 0xaa425241b780f2 0x134c1f2862708fa 0x4dc25a84bd02e6) (w 0x89c22a86810bce 0x119c20486bc826f 0x139c26984a50986 0xc1435d867d096a)) (q (w 0x130c09184c4851b 0x74157825f099e 0x13ac22c813b000e 0xc7435a8263051a) (w 0x76409b86bb0f86 0x15b43ad8781097e 0xcbc2d585a30b4e 0x6dc35b81950132))))) (q (q (q (q (w 0x19f411386c10cde 0x7ac312834503d2 0x5641be86b906d2 0x7626d851504b6) (w 0x1ad40ca80990a41 0x10a421b86bd1066 0x19f43128345003a 0xdf435c81e903d6)) (q (w 0x145426d825b02b2 0x4de14f83dc803b 0x166c3c385870b8e 0xf2c19c87c30b2e) (w 0x10341b481598d6e 0x1af435a84390cfa 0x1aec21b87bb0852 0x11b41fa41b7885e))) (q (q (w 0x13a413e84dd0d8e 0xf64094844f087e 0x1ac42e3878107ba 0xce435b41298796) (w 0x36c094859b0fee 0x5641b6837106e6 0x191c24687bb036e 0x10e433e840d003a)) (q (w 0x10bc35d84290d7a 0x13c206dc4370d6a 0x1c94197412985a2 0x2bc397885282b3) (w 0x26402981b784fe 0xda418a83c6844f 0x1f9419086110d72 0x1d6c05680e901de)))) (q (q (q (w 0x2042d585a30a6e 0x9f619d80990c8e 0x10c13180e90bb9 0xac415583c506d2) (w 0x65435c8313077e 0x214c19782790702 0x89c35a838d04fa 0x19f400e86470102)) (q (w 0xcec06d809903d2 0x9e418441958c4a 0x1d6c39287f710a6 0x14c05785310a5e) (w 0x134c1c683530d6a 0xcec0ca86bd0992 0x204360866f0132 0x19f4312801d0c8e))) (q (q (w 0x7635b80db03d2 0x7206dc2cf004d 0xd8417e401d83d6 0x65608a87c30646) (w 0x9f60e9887b07b9 0x1742146c7310159 0x7dc0ee429f8132 0x9fc1fa41f783ea)) (q (w 0x9fc19842ab8796 0x26c0e281e0855f 0x4d60bb81348563 0x1fba0bbc61d0781) (w 0xe3c27c4309847e 0x1604144431989ae 0xc44185800886e7 0xedc16083b48623))))))))) (q (q (q (q (q (q (q (q (w 0xe3608a846e8583 0x91a1dac1150a1d 0x4542894247822a 0xe08a800287b3) (w 0x154a1fac1150ab1 0x454296443f822a 0x59e08a816688db 0x17d211ac1150469)) (q (w 0x45441c446f822a 0xd8608a836088fb 0x1a1208ac115091d 0x34a247c6f1025a) (w 0x1c0128021018e 0x31e1da8528804b 0x34e26384c90e21 0x204252c0990519))) (q (q (w 0x130e12382b4897f 0x143e1bf837906cd 0xbee17d827b0535 0x186a289c35706cd) (w 0x1456116823f0e6e 0x74a094c2cf0251 0x1d940e08529825a 0x11ee23d84948a57)) (q (w 0x6360c6818b01a9 0x14b603a83630189 0x9422a9c33b065d 0x8aa0c1c18b0306) (w 0x163a0c5c16902de 0x130a115c3870706 0x2640ef455784ca 0x113427545598382)))) (q (q (q (w 0x9c1f34563888e 0x160609e84028af3 0x164e20180410801 0xa222d8c44b0892) (w 0x1eba144c58f0aee 0x50c3f145778286 0x172604280ae8b1f 0x140a2edc537015d)) (q (w 0x93440145f5898e 0x8bc0bf80168c3b 0x1de40e08577039e 0xf6c2a287870e52) (w 0xf2c0968547047a 0x8542b140178826 0x202210ac1710e2e 0x1e1c0ac81e309ee))) (q (q (w 0x1340ae85450e52 0x15160a184130132 0xdca313c01702ad 0x4941f34373848e) (w 0xf9c18d83e48d67 0x112c223816d0d93 0x1b361a5828e82db 0x1b3e2a1817d08d9)) (q (w 0x189a30ec61d0d81 0x189e2098143025a 0x1522fcc2670bf1 0x27c1984055818e) (w 0x14fc21f40c7850e 0x1b4612486c08a7f 0x158c22484c70a06 0x16c408f46d3889a))))) (q (q (q (q (w 0x17dc38684c90806 0x4b40eb855b0f0e 0x18dc329870700fe 0x88c354816d0d1e) (w 0x5c410a81ed03de 0x187425387130896 0x158c10684470892 0x1b0438b86d30e32)) (q (w 0x50c04c850882db 0xcf41c483b082e3 0x9409d421585fe 0x9fc3cf87a2867b) (w 0x140c36887668897 0x112422684cd0e32 0x112638b816d088e 0x1aa40a180170151))) (q (q (w 0x1c1c02986c103ce 0x10a4217868f0e1a 0x5b438985e30872 0x158a054c6370892) (w 0x17dc38b85d70cbe 0x1a3c09681c10892 0x129e0f386a903da 0x73c2b0859d0939)) (q (w 0x88c10683690ca6 0x111c226856309d2 0x7b4347812d0382 0x1ba438b81e70d52) (w 0x5b4253870d0856 0x1bda223c0a90c6e 0x1ba40f6868f02e2 0x1c1c21284330e1a)))) (q (q (q (w 0x18dc224816d088e 0x1b02054c6c10152 0x10fa054c0a903de 0x9b41ee416d88de) (w 0xe4c15a412f825e 0x23c04b8246888f 0x11262368542811f 0x21ca226c543028d)) (q (w 0x12b41fb446d86fa 0xf6224ec4690f46 0x25c05744a7813e 0xa1c1984097808a) (w 0xc72266c08f048e 0x1e82163c26b058e 0x9ac18e45098996 0x130a2a1c2fd056a))) (q (q (w 0x50c20482b10882 0xd7e10f835e8883 0x56a022c045015d 0x135427c40338066) (w 0x56c09a815c8ac7 0x5414b857a826b 0xd5419880af05ba 0xc8419182c30aa6)) (q (w 0x84c0b3857082bb 0x34007801082cf 0x57c35542978012 0x57e35686af0d46) (w 0xd56134827b0985 0x188a0fdc1fb0bd5 0x110c2f5457183ce 0xb7c24b457b888a)))))) (q (q (q (q (q (w 0x6a421f42df85b6 0x16840bf82128353 0x14f21efc23d07be 0x125e09681c1024e) (w 0x14f626c81f509f9 0x76c109817902ad 0x15f413d826e83b7 0xdd42d685af0a9e)) (q (w 0x1544130426f8586 0x10fa130c27b04fe 0x6a20d5c1af0356 0x61c35c41a9835a) (w 0x64402a815a830f 0x1441ec843f0352 0xc8c161806e8323 0x204437041ad8642))) (q (q (w 0x153e054861f0c76 0x5e60bc81f70321 0x6460ee81fd0bd5 0x1aac32d823f0bc1) (w 0xa041aa41dd8d4a 0xb401941fd84ca 0xbc014815a8067 0x75a014c0330662)) (q (w 0xed2017c1270422 0x9bc2d683310136 0xcc2019c2c306ea 0x50c1b9426f8136) (w 0x15dc27b83fa86eb 0x13d401844f78286 0xc60f081df0286 0x5e609681790f65)))) (q (q (q (w 0xa5a2a8c14307f5 0x1aac1bb837b053a 0x2a435086af02be 0xa5e25e83e482bf) (w 0xf9214ec4f50bd5 0x26c2fe457d8846 0x7160e2829d0b5b 0x141a14ec45d0271)) (q (w 0xfe423384b10eee 0x1a5a1fcc1430aa2 0xf3c2be41dd83ba 0x8e605482388afb) (w 0x11c20b9c0a902e5 0x2a411b44718152 0x86e054821a846f 0x2042232c0a908c9))) (q (q (w 0x2a410c45af8152 0x16c605488168433 0x17ba004c0a90011 0x2a42f945e38152) (w 0x36054800c8bd7 0x1e42007c0a9001d 0x2a441045ef8152 0x6d605481b48be7)) (q (w 0x10d22fbc0a9101d 0x2a418844358152 0x476054811c8623 0x6a2054c0a908f5) (w 0xf6402a81530ae6 0x70c0c8405580a2 0x6460e181fa82a7 0x198c31781070c35))))) (q (q (q (q (w 0x4600480108353 0x13a4189830d0521 0x70e26e8751077e 0x182a0fdc00f0aa9) (w 0x3e607c810301f6 0xcc2081c4670951 0x34008447b84f2 0x15b439b4011801e)) (q (w 0x2400782ba8aab 0x3fe07f863e8577 0x15ce30d80850cb5 0x7ea213c4270da9) (w 0x1a820fdc009001a 0xcc22fec62f010a 0x1304072460b8502 0x5cc26582410a0e))) (q (q (w 0x90c43444c18b62 0x186404386228a0f 0x141c260461d8f8a 0x182e04f860a8983) (w 0x3fe07f80f70cb9 0x17c424a82f1074d 0x18de1bc825a874f 0x18fe1d083a304b5)) (q (w 0xaea329c18509e1 0xb6c15a42bb801a 0xedc30082c1011e 0x95c1c480a50106) (w 0x29622783da811f 0x155a160c22d01c9 0x20c12342db84d2 0xf2c163455780f6)))) (q (q (q (w 0x42163c23d0eb6 0xa5a300c399073a 0xe641b3465f88aa 0xabc3ab84628cc7) (w 0x10b4309840688c7 0x1a3e10484028c27 0x16dc197808f0655 0x217c352408f8a36)) (q (w 0x100a2dbc7a309f2 0x1c9423d46a988ee 0x1b062d1885288f7 0x1b4619187e70e59) (w 0x572235c46b10a5 0x15ac3ad85350a36 0x46c22646d38ace 0x113622e81728237))) (q (q (w 0x91a36ac09b05b5 0x31e39082b5018e 0xb341e387f3077d 0x16f427482b70572) (w 0xa6c1c186d48573 0x9fc38f8721055e 0xa443b343bf8c16 0x20dc1ee46d58d36)) (q (w 0x1f0c3ae82148daf 0x214c34c86388db7 0xc8c2cb87250f0e 0x1f2a374c26704fe) (w 0x9fc155829b08ce 0x1c0413f88528def 0x176c2d547078c5e 0xa1c0a281e48bb7))))))) (q (q (q (q (q (q (w 0x1c4e076874c8e1b 0x196c339c23f0ce5 0x1c4e1c587128e2f 0xb86170858305f5) (w 0xc8a0d8c1b10639 0x12142854583802a 0x182c140876e890b 0x1c660d184348a17)) (q (w 0x1c8626e884f0f42 0x1a5a397c37d10e9 0x1422398c1e903da 0xe2c38b450988fe) (w 0xf3c08c47178702 0xddc1bd80108233 0x168c3ad82028e67 0x99c19c82af0afe))) (q (q (w 0x7341ee42038796 0x1d6c11e858d0646 0xe4c0168288839b 0x168c05785530662) (w 0x1334223402d8a62 0x5721c9c02d0aa6 0x158439285350b3a 0x264391815d8ab6)) (q (w 0x111e25b83e887bb 0xa04285802b0fe1 0x154e09e81e0899b 0x166c3928587077d) (w 0x12b417143bf8b2e 0xe24225827f0e3e 0x11c07a42e388d2 0x161c2da8549076e)))) (q (q (q (w 0x91c191859b0eb6 0xbf41aa853b06c2 0x1441b8836f06d6 0x2fa023c27b05fe) (w 0x99c0ae40bf8482 0x214207ac7230e4e 0x21407a42418696 0x1c8a07ac0990382)) (q (w 0xda42cc427b8aba 0x2141ee43558ace 0x2ee1cf80ba876f 0x184a1cfc4390ded) (w 0xa1426143dd8992 0x1ea42a44285850e 0x6b400c83228873 0x663bc875b03a6))) (q (q (w 0xcba225c36b03f9 0x14fc09944c38b72 0x1e0c25881d48267 0x14ee422832083ab) (w 0x756191877b03a9 0x14fe0a282870fe1 0x12522bfc36105f9 0x132e26584810486)) (q (w 0x86c0b9845d0ecd 0x13a205fc507017e 0xa5e22d8271052e 0x59a283c5250e45) (w 0x3c43fa416782fa 0xa0414d459986e2 0xcac02382148537 0x165c3ad87250b6a))))) (q (q (q (q (w 0x161c14d8194808f 0x99c2d185a70eb6 0xa6e1238252842b 0x1c9c3a5826904ce) (w 0x1d6c11e81b08b6b 0xabc10185a309aa 0x6c2101c3cb04ce 0x1d6c11e81cd09aa)) (q (w 0xe0423387a08363 0x168c2e7832b0556 0x131c1e582670362 0x113c1cf41cd84fe) (w 0x742155c5850b9e 0xe8c2d8439f8ee2 0x1cc05e883e8b63 0x143c22e85b08b73))) (q (q (w 0x137410d84ed09d6 0x143c14b45b18c3e 0x213c1d083a306ce 0xa5e26385b10486) (w 0x6c61e582670361 0x18da171c50d05c5 0xaac3a445b186fe 0xf2c13381b10dd2)) (q (w 0xaae0a687648363 0x5f4276838d0ac5 0x181c39187d1041a 0xdbc2d5851b0a4a) (w 0xebc117836906d6 0x129426187df065e 0xe360e080850712 0x16ac27685250c91)))) (q (q (q (w 0x2143ef832f06d2 0x15641d684928c27 0xe04282822d0e56 0x21426e84c70c26) (w 0x18de40f866c875b 0x135421686e98c0e 0x1af41d7851b097a 0x12943ef832f0c26)) (q (w 0xeb43638389071a 0x53402881ed0566 0x7141c946f7810a 0x9ac13687290e4a) (w 0x1c8c393855b0ef2 0xe4e1c781c1010a 0x1fd412d80e90331 0x1cae1b4837b06ee))) (q (q (w 0x3a4106827b0e59 0x197439583c109da 0x12d43098381072a 0x21421d834b09a6) (w 0x12f409287e084f7 0x168c27687d10eb6 0xda435d875f02ba 0x28c14f81b1055e)) (q (w 0x1ad407a820d010a 0x1ae40a682b304f6 0x7b415586b10dee 0x1b3c0a341b18e62) (w 0x7843e8822f0462 0x167c2b685250ab2 0xf4c13387f7099a 0x1ad407a81c1010a)))))) (q (q (q (q (q (w 0x1413a443b8d62 0x4f421387ad07ba 0xf3c3e881e1024a 0x1aec1eec15d0da6) (w 0x6c435e842d0876 0x1bdc35c808504f6 0x53415986b10556 0x6c639881ed0382)) (q (w 0x68c2ac83550869 0xe042808505045a 0x1b1c26e84c70c26 0x7b433782b30362) (w 0x53439882ab010a 0xaae3c380128363 0x4b400b81d30ab6 0x4ac24b43558382))) (q (q (w 0x4c4138054884f 0x4b4313801702b6 0x14fa00bc1430382 0xe7c2e84435813e) (w 0x1e1c27b832a873f 0x1dfa21dc7290e4a 0x13ba24bc12d04ce 0x7f43d344f78446)) (q (w 0x16d42ad84d70e4a 0xc8a26bc1d10e4e 0x16743d383210896 0x112e2ad85610e4a) (w 0x165c2b68191084d 0x1e7425941918b3e 0x84c1b584d903fa 0x6443da83210646)))) (q (q (q (w 0x91c1da82530ade 0x112c0e9817d0256 0xe2404d809f09ae 0x74a26bc1c1092e) (w 0x16ac29281d102ce 0xcbc1b8822f0462 0x70426b87df0986 0x16743da44d78712)) (q (w 0xa6c0c8453f8ac2 0x14940e881d30256 0xb7a0c8c1c10b3e 0x17cc22786390a1a) (w 0xdbc11184f10512 0x9e430c836906d6 0x16743d387b50642 0x157c2b087250bca))) (q (q (w 0x18cc30f80510ab6 0x64409581ac8537 0x27c14d852b03a6 0x1d940e080510136) (w 0x18ac21584d30476 0xa6e0f786330992 0x49413184bd07d1 0x74c19184ed0c62)) (q (w 0x14943ad82230a56 0xdc42d585a30c32 0xa6c3ef832f06d2 0x134c11d83890382) (w 0x18cc264862b0856 0x17cc1a6429b83de 0x9e41b982d90a1e 0xb7e319861f00a2))))) (q (q (q (q (w 0xd9a1b7c44f0b29 0x19a42f98365065a 0x187c1a680d109da 0x29422940d18446) (w 0x143c14584070792 0x73c0bc813d01a2 0x15b42a68525047a 0xb7c19585ab0b46)) (q (w 0x18cc0e083d3025a 0x3ec04f82230c56 0x3820bcc09d0c36 0x117417885b9046e) (w 0x13b4275850f06f2 0xb7e07d82230c3e 0x6841b2c50f0bc5 0x8b43d882d904a2))) (q (q (w 0x1e9c27f827906e6 0x13542c685a30c06 0x21341e7846705be 0x3ec0bc863104a6) (w 0x27404f861b06c2 0x187c0e080510116 0x134c11d83890696 0x18cc264862b0856)) (q (w 0x88c03e808900f2 0x101a1b9c1cb0c3a 0x3441e4850f0516 0xd922dac3d307b6) (w 0x21343d8819b065a 0x73c0bf85b50c62 0x3ec213843f04a2 0x15b4292823d07b2)))) (q (q (q (w 0x168c09e81410c36 0x8bc11982310b56 0x130c197858b045a 0x1f430e822306e6) (w 0xe2414d80790112 0x10ac269823b0696 0x7040e580510c56 0x18cc264861f0eca)) (q (w 0x11c0ca429b83de 0x147417082150c16 0x18e4133850d05fe 0x134c21284290c62) (w 0x1441d5838906a6 0x100a023c2950992 0x1f240bb848309a2 0x138416b817306ce))) (q (q (w 0x63406a84bd09be 0x444236837d09de 0x187411180470bfa 0x187c0e5807900fa) (w 0xa6c0f786330992 0x120c3e48402808f 0x137c270836702e6 0x11b4277845d08b6)) (q (w 0x1094264861f0222 0xb641b340d5879e 0x13c416d84df08b6 0xc8c1b4836d09da) (w 0x18c402881910642 0x50414087f0842b 0x7e411883f48283 0x77c01881d1005e)))))))) (q (q (q (q (q (q (q (w 0x165c2b6852500e2 0x70419087df0b3e 0x4f413c87f080e3 0xd9a0fcc4030802) (w 0x117422d81730906 0x13b427884df09c2 0x186410a807106d2 0x7e40a0861f01aa)) (q (w 0x125c3188425079e 0x1c60e086330992 0x6842ad847b0f61 0x1c410685af03a2) (w 0x1094264861f03f2 0x70424b8631079e 0xb941e140718c66 0x20ac36680d585d6))) (q (q (w 0xfa422e8139000a 0xc8c1b4826307ca 0x27c0c881a90642 0x134c038809b013a) (w 0x18c43178425079e 0xa6c023849709ae 0x1440d886330992 0x7bc3b281c10396)) (q (w 0x16e401080ce808f 0xfa4273845d0272 0x1262010c37907ca 0x11a42868251034e) (w 0x179c22e8639046e 0x8425e83c908a6 0x144131806f058a 0x18c43b082230c3e)))) (q (q (q (w 0x76c0e7407181f6 0x14942bb822f084e 0x76e0e0856d0a9a 0xec42f3850d0c71) (w 0x1bc03882bf096a 0x72c0288369063a 0x1c61c486310446 0xcfc31c850d0939)) (q (w 0x16ec2eb860900e2 0x27430d81db0b3e 0x1e40a183890b16 0x18c40e5861d010e) (w 0x2241da856f002e 0x1f40e0843500a2 0x8ec3c985fc80e3 0x5c111876100e2))) (q (q (w 0x72c044807d0c3a 0x160a038c1c1086a 0x56c2b080550b3a 0x8bc21381d302ae) (w 0x642b385470aee 0xd540a181c100a2 0x18bc0d4853a80ab 0xe241ca875b0476)) (q (w 0xac42c585670702 0x10d403880550136 0x18e2038c1430382 0xfec236846908aa) (w 0x16ac2eb87a70e0e 0x18741da856f03b6 0x72c02880870112 0x1fc404d843507de))))) (q (q (q (q (w 0x17e431881430382 0x85613f843b0b86 0x18bc0d484d102ed 0x137c17183e906ce) (w 0x13b422d8639097a 0xda41318815067e 0xc84191820d024a 0x18c410a81d103a6)) (q (w 0x156c2cb85c30bf2 0x1c413f843b0452 0x1d940f780470286 0x11e0e081cb0362) (w 0x1c6264842b0a4d 0x8bc2d1856f07bd 0x504261832f076a 0x1f404480870382))) (q (q (w 0xf420d4c267025a 0x8bc29e84ff0a1a 0x16540bf821302ca 0x14942ff85c7039e) (w 0x165c2cd84ad05b2 0x1f0c36b825b0b3e 0x7041b4837f06f2 0x596133812d0c8e)) (q (w 0x137c22b84290921 0x5fe276834d097a 0x158417d859d0329 0x8342d081cf0b0a) (w 0x177c2b7816502fe 0x27c07f8361076a 0x4b413381a9013a 0x6c433e81c107a6)))) (q (q (q (w 0x1e435e80710d6a 0x21c323807d0112 0xec14741658712 0x1ec432e82ed0f32) (w 0x130c09e822d0466 0x37a0bfc4f30b16 0x37e24182f105ea 0x68c0d287990f61)) (q (w 0x16c419f825d0342 0x5fc04e865d01be 0x213426980b5016e 0xe240b286bb084a) (w 0x70427981cb0756 0x1af403884c90362 0xa8205ac0870c8e 0x22c2d080b90b0a))) (q (q (w 0x1eec1a681a9041a 0x10a41c082f90d76 0x134c1e083c7084a 0x1ae40c38109069e) (w 0x1e40438647016a 0x1ad426481b10cfa 0x87205ac6bd00e2 0x135c35d86b9084a)) (q (w 0x1ad426481c1092e 0x19f405a86bd00e2 0x12ec03b40b58362 0x17426983cd0226) (w 0x98c05c843300b2 0x5c18e83510d76 0xba438f82fd0d6a 0x197407f859f0b56)))))) (q (q (q (q (q (w 0x162c045809d03b6 0x50c31281cb0712 0x21c323836100f2 0x14404483b50ade) (w 0x1f40e0867d086a 0x9fc18686b480b3 0x16ac1cc832b04b6 0x162c04e81db0cba)) (q (w 0xf040bb83c70702 0x1ae40c38109069e 0x191c1da856f00b2 0x10d4043808900fa) (w 0x189405a81430382 0x6c4023867d00a2 0x8341b4876c80b3 0x74424586c300bb))) (q (q (w 0x154225827f05c6 0x1441c4858b0136 0x1aec0a181c1086a 0x334019407786aa) (w 0x146c0e883210646 0xe3c3bc875b0a2e 0xac42c585670ad6 0x60e080010136)) (q (w 0xf040bb839904b5 0x40410683690416 0x165c32e81d10642 0x9fc21d82290ab6) (w 0x1ae41a7800100aa 0x50c02c835500ee 0x189433e80b5086a 0x1440d881c1008e)))) (q (q (q (w 0xe040bc84c28003 0x1e842698631045a 0x11fc215884d0a06 0x22403c84c70c66) (w 0x18bc370850f00fa 0x72c30e822309de 0xce0e0862b09ba 0x172c2e1854d0555)) (q (w 0x7041e5812d07b6 0x20b411c83a6808f 0x187c3b08631052e 0xde426e84ef098e) (w 0x15631582230dc2 0x1d9c22780470065 0x72c30e80550446 0xe0428c861a8067))) (q (q (w 0x140c3d0822d047e 0x20b411c405989ba 0x11fc21e850500ef 0x134c02c849f05e2) (w 0x143c019829506a6 0x88c3b386e109de 0x188430f81cb0c3a 0x1b82019c4c709ba)) (q (w 0x1ed41b486190446 0x144c37040b58642 0x83423f83cf0f5a 0x140c2f88631024a) (w 0x145429581d303a2 0x2d42cf856d0a4a 0x137421584d30476 0x2de0e0862b098e))))) (q (q (q (q (w 0x4542f3818f0911 0x49c095820d05e2 0x140c2f881f50c62 0xac429581d303a2) (w 0x15b429285150aee 0x50c0e084dd00a2 0x16a414840b98c66 0x88412780a90866)) (q (w 0x1b8427487850492 0x2d41b4862f0476 0x2dc05c859f0642 0x18ac26384dd0c3e) (w 0x153c1dc8352816b 0x131c212848109a6 0x9fc2d5832a816f 0xe0405b86330172))) (q (q (w 0x18c441682390be2 0x187c0e08059092e 0xcc05a8295098e 0x40d886210c7a) (w 0x1661bf82908067 0x15ac132822b0f39 0x10d43d7831d07b2 0x9fc0e08143077e)) (q (w 0x8e42408502816f 0x88c32886410b5e 0x11a05cc4dd0442 0x3360968193089e) (w 0x37e133812d03a9 0x54a019c1ef0065 0x63c2ad843f0e52 0x1d9c106821b039e)))) (q (q (q (w 0x10d4227845107b2 0x50c1e5812d008e 0x10dc35d86c30382 0x1c426986bd0866) (w 0x426263866f06a2 0xe041d185190cb9 0x137428187a1045a 0xbfc11680b68227)) (q (w 0xbc435e86c30a0a 0x1374089847f08f2 0x1f408486b5098e 0xda40d8867d0112) (w 0x21c32385b1030e 0x140c17885f0816f 0x2dc276411389ba 0xe0428c411589ba))) (q (q (w 0x140c3d0865d045a 0x54e26e84810996 0x197407f863f017d 0x1fc422d808b013a) (w 0x9fc0e681430d76 0x13a40e081530d7a 0x1ad426384dd016e 0x19f4044807d0212)) (q (w 0x191c08a821b0362 0x1aea05bc66f010e 0x134c35e8433019a 0x131c26e835100e2) (w 0x141410284c4817f 0x96c0b9835706b2 0x1d9c34d84ed08ba 0x33626384dd0cde))))))) (q (q (q (q (q (w 0x86c0e8853f0c8d 0x11fc35c80cd041a 0xf3c2698069069e 0x54c24b86bb084a) (w 0x3fe263866f0382 0x8342e3836f0ecd 0x1eec3fb80df0b36 0x154206fc6b50d76)) (q (w 0xcac1c0850108ce 0xc842cb87250f0e 0x42626e84ed06d2 0x1c943c3884107f1) (w 0x7040e8855b0e52 0x1af413f8109041a 0x2dc05f86b501fe 0x189433e86c7098e))) (q (q (w 0x1440d880010066 0x40f785708003 0x2de28686da8067 0x8f42c38781026d) (w 0x1e9c1e585a30b4e 0x19ec35086a30f9e 0x1aaa05fc27f052a 0x2fc05b86a50852)) (q (w 0x1a5a05fc6a10d46 0x4019862503d6 0x21c3be87b48003 0x3fe11987408067) (w 0x42625283af0fbd 0x45604283890132 0x1dca09bc0f30f99 0x94432d822d0b9a)))) (q (q (q (w 0x119c23b85af0bde 0x183c0de83170952 0x15b429b8607026e 0x26419785ab0a36) (w 0x54e21583890cd6 0x12f426a851b0dd1 0xe2404c8613065e 0x24c076828c82cb)) (q (w 0xc6c0dd84aa82f3 0xf3c1f283e70552 0x5920bfc42b08aa 0x40a98195822a) (w 0x65433d41a98856 0x421581a90377 0x65435541a98362 0x65621580010352))) (q (q (w 0xda4303856309d9 0x6a619787df0a36 0x73628681650001 0x6e427086290bc5) (w 0x75612885eb0366 0x88c3e285990c89 0x16920edc66b03aa 0xa9415382090596)) (q (w 0x162c09e87b1065a 0x76c42685b7095e 0x14dc30381370c1e 0x196c2d5851b045a) (w 0x26407f832f0e7e 0x654246850d039a 0xe241d584f30146 0x10ac0f381bb09a6))))) (q (q (w 0x183a0cac1b10002 0x16ac0868537026e 0x26425f832f0c8a 0x214252410d81d2) (w 0x6ec0ca80e9021a 0x40d8842b03ce 0x45435541958712 0xf5434441bb8a1a)) (q (w 0x2bc3e88323029e 0x12cc29b85250eb6 0x13542d585a30a36 0x704309832f0b16) (w 0xe6c0850132 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9334529940038045327384),(1,1823994134176776196),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982156111924),(9,886454532439467931273647169572),(11,1416241617112322330874759606889291823928360964),(12,69288037739148315056342265448676605958),(13,7674638256168252850309),(14,139104395722933),(15,70126110225837986101665990),(16,189339549268167982277625542971317204524951893785682068),(18,544759510679549850211432243333),(19,112163609419941),(20,846840451219170722520232132615),(22,38000458812220255624924227427089399869580167528468),(23,11363433064927097757716),(24,8377645419076633698935208627478550),(25,3579064696207275491357),(34,84628054184642345204613127),(35,3984965150914136940585),(40,67),(42,631425891714784926656832798744),(44,76473413595259146729783453),(46,1139543212244574269),(49,12581075788782494711816),(50,68009715161149554038136982),(51,127006949040225),(52,1148548762434330850),(54,71636529450430094686429320),(55,247610980104290664207699984388),(56,15503794329),(57,12081062043),(59,9408979014204631015586),(71,71282447736864191190079033402181492757),(72,1396143374825938969),(75,84628054391816724358004743),(82,13135149190774271000612),(84,631425893670518123384773517474),(90,2843689410638687027311567409164069611801608212),(91,314470925859569905735188537417),(92,77078356160925530810269724),(93,5172633491494854340824332420513951),(95,2598347190369484623560131950386103805194870836),(97,1013430327178428571),(99,465523892308116344901033815991187704791044),(102,631425893043261278031197995182),(104,189339549268170704868928816083951912228809681122000920),(105,16576921702),(106,1013430876330582176),(109,121509458256037),(111,42374274379835028610558392561530380308),(122,262469887906594408006628581401),(124,88521356574736),(127,576530577198080031),(129,1085495067505197167),(132,319417850055138016136498692116),(134,32071276630685765303883009566349533209),(135,9408924972659309617328),(137,1148557009710866622),(138,38992543592464061315850265),(139,8892344074403931488409),(140,140203907670245),(141,30831298194869440427122694),(142,981897982156251301),(143,95668787273862),(144,72846340934460285912645768),(145,15436906723),(148,139101979844796),(151,13134550210374361489413),(153,262473513614020486333089488900),(154,6004316231099598000573751083728900),(155,84628386437713650757320721),(156,810742502202318980),(157,1026915284316102788),(160,26599578093780930645901319),(163,10847144907794660253702),(165,126457260597382),(169,189339092537717826662205997084481519562218518572507161),(172,1860038329056813078),(174,6267527041043087170790134653304852),(175,626472015457704100461051379764),(177,12080848948),(178,42041541457693000130104501451081818137),(179,3910984495092619059228),(182,262463237744553761984097738756),(184,38387564200843729929838617),(185,102266259734690),(187,1013430876934627488),(188,29319919509905212927320084),(189,1535760461839237140),(191,5132046386646723839473382778634408),(193,1067459227310989472),(195,1139532214645293084),(197,864795044384989340),(198,8744747577974843482260),(200,464166252124781137684197294285282458353670),(201,76473782525560044204097556),(202,344406633770594439862712232429699067478103),(203,1396172512689463318),(204,8302007724501753921695),(206,2924887),(207,1108009767241474203),(212,42040648776654488505159798180504846356),(213,14610330271413866733609),(214,6896266879848449680114073011798020),(216,9334813667915155046487),(218,1085473625552068770),(219,255042247670882103814695059464),(221,594265625278697171766402015257),(225,5172640915508128113312758343737525),(226,124833028428547197332283411),(228,102266662445202),(230,626466574848649848477647806489),(234,5132043909858622616824215166517393),(238,77078355863643419344011294),(242,257522661258232982507796873238),(251,170428396429350),(252,4990062092083231716574321881530390),(253,138553096519884),(254,262470492369504218070599090194),(257,5131707152385610470100025035104278),(259,72846599242907868252831904),(260,1144046262788087982),(261,9335065929974206136480),(268,1139514621721690274),(269,1139514621251829917),(274,3468402265407464087572),(275,31133086873886976637083668),(277,119687567288493311217205314),(282,38085074311364760144543774),(284,1148524020670759074),(285,119303454654488),(286,3416421),(288,1085491220154228896),(291,1842008532686258180),(297,224307217989731),(300,1148550411634589793),(301,119860593524928),(302,1144046262788145326),(303,14631461010),(304,2150183035919168982243682177048642),(311,1540279456911376403),(314,112163609419908),(315,125358017388676),(317,344403143938610926174733611610882965708822),(318,257522057164172478927826354196),(322,2150190460839210870385628521054212),(324,2150187984958800258232302042628102),(326,28413003779731519931858964),(327,113263121064070),(329,126458804101254),(334,76473302878739515617616004),(335,3800443658183540678676),(343,12618036865563303157782),(344,170430141087763),(345,5838798871),(346,15053020595190753755202),(348,5152358512554121880115829651734681),(349,981897982156013608),(352,8191075032088662097983),(355,15385052988466640126029),(356,1261055727976579097),(357,1144046262788145329),(367,23112782568322283103797387263075780641514159521816),(368,2576145825548291014478687577382980),(382,15053020599040051101762),(384,2596428236361126799441400929918993),(388,9408965512753745240223),(391,9335178522163039903765),(392,1013429776952729733),(396,14093889002892771942487),(397,887308094182588581),(406,8523404687681248616600),(409,71335183677961894706446504),(414,37887460549781589250162963966414012573),(415,9335137994716076212392),(422,626470203840285489743847989396),(426,4685936921012739579924),(429,229256362475573),(431,139100905971740),(432,1842008535035191302),(442,1582206233911355840873894992986116),(450,119688342092277903713206338),(454,42039411487762596033659537396888444950),(457,11601851323299925242322570302016482109335728758806),(463,51180409906350137672021305364853211156),(466,1144037465621381275),(467,77078356160942575187378334),(470,631425888172699280393027919894),(475,262473514721009790436354990105),(486,105562915258500),(492,1787965337157812228),(494,12706276241160207033753611175816786656419080240746737422221332),(506,1842030525603495980),(510,391851652635893780),(511,89464679944432381115809817),(514,1071984270166769830),(516,1612349146651205673),(517,1860038329056813081),(531,51510160965148391581751650419803832326),(538,463919145969664007),(540,279805884528870629689344032776),(543,1783483730447679532),(544,3992255357787822697985852923646059699039682564),(547,1112516666678870180),(548,1328620168083259436),(550,9335119980315284979874),(553,1139540463332106397),(560,12147949592),(561,31133566493744191441780758),(562,76171182117838041390874820),(565,257522661627172376928000983065),(566,1139540463197888669),(567,1787965337627713540),(568,8302007725051375820960),(574,421967749342159459622477478531062644752388),(578,77078245480477032680243375),(579,1144046262788341934),(580,1080995317645164718),(583,1026913079789002789),(585,170980232855572),(586,1148557009711120574),(587,30528623901018272754376724),(590,7748766872353378643851472991404070),(592,76473782476094126723580058),(594,3468384250455507804180),(595,14647106643978392584196),(601,235303676428338),(607,3468384250455507836953),(608,631421963775849894883164938390),(609,3468384250457521274902),(614,257518127749452888005872369671),(619,172881056735826856114380116824564571643924),(621,139102919237789),(626,1148555905367113890),(631,1139548159779242141),(635,1139548159779283101),(637,14093889002892771704891),(643,238048294379545),(644,1148557008704356559),(645,31435318328790635742560263),(647,9335047910074916995096),(648,1396185706023608345),(651,15384809751750262292499),(653,3514711),(655,170437120409622),(656,31133308239327159508082710),(657,17046904958),(658,3547445),(660,11363649242107862130708),(661,1387164214124281876),(662,116010960257179),(666,3514649),(667,3547417),(668,84628054184646193696636945),(673,8276064949556856490546620172714050),(674,2576121065840478896243848287297553),(676,812122821762973238486863740936),(677,3481897),(680,13208364209916567142441),(681,170435509895190),(682,1950106471568416799),(683,1842008533156143110),(684,1396163717401845785),(686,2531609),(690,119860593524822),(694,3547447),(697,810734804546076693),(698,15680227915793647288358),(699,1396172513494868009),(700,71335183677961895713243333),(701,27716837426),(702,1085497268072390852),(703,262472608211071987804453117958),(704,9076870068535266394151),(708,1337598229742911508),(709,3468384250456715870230),(710,229256362475570),(711,11437445230549153341465),(712,231455385731122),(713,9076870068535266394247),(716,3579064683011458121748),(718,3514709),(724,9335065929974206242976),(726,170430141284371),(727,1139516821281816738),(728,1139532215585603741),(731,63475281916226073618670934151888879668),(734,9335178533160573698252),(735,77078356160941473930887326),(736,8855473082259450224692),(738,1148557009174192318),(739,3481957),(740,10330573027183293546504),(745,1616843949178806294),(749,12654862765077332918280),(750,27808540784355812424450056),(752,1148557009375518910),(753,9335043396581027332258),(755,1139548160853319868),(757,869296994543485073),(758,229254080528404),(759,5132046386947922168615372374401169),(760,1148557009710989502),(761,5132058769069541985837987443212450),(762,140204511707326),(763,9408924972108614082722),(765,12544222871519058206740),(767,3383679),(768,8302039248048468779060),(770,15495841552495503327326),(777,626473221210512583879293083670),(782,98966516727829),(795,7748454942596971105992134221373534),(804,169337474687001),(809,1139540462862180517),(815,9335183037310225391812),(817,68010305529033449633153048),(822,1071984270166999137),(824,3394597243924032725012),(825,1148555358832697503),(831,1126026915805282482),(832,1139543212245352635),(839,5152341178370962201361576002699430),(844,13208440776058035019846),(845,140204712763580),(852,74357830281905344559308966),(857,1062977070778040357),(864,1873545829336793113),(868,71335183677961894102401192),(870,1013429226996031622),(872,3247018807526005350420),(873,6308091860250390511638029155876884),(874,9408979020254293754028),(880,140204712886460),(902,31435871735624142835335175),(905,316941969902780279292264914966),(907,631424985020523768239476105268),(908,9335178532610280775842),(912,9408979023552426246306),(913,169328817643545),(914,3383639),(916,3383607),(918,1261055726567235604),(919,9335065933273478979741),(921,9335065932723052249140),(922,170428463489046),(924,140204713017564),(925,1531274456679915540),(927,38690312124049605140135958),(929,98966247776308),(930,1253416),(931,1067452075250319412),(934,316941969976585270539126571030),(937,15503917257),(941,3416405),(944,1049422282772512792),(946,327704),(947,140204713017532),(949,16576921686),(954,1139548159443640477),(956,3416373),(957,2793781),(959,3246933230887956152340),(960,3481959),(961,31435797993684394429415444),(962,17114661080),(963,3383655),(965,9408852906269245431961),(967,1139548159779184797),(970,15571149016),(971,135255501316297),(976,1148557009711120606),(977,115457138711704186299146334),(978,1130533264211607716),(979,12618144956902229598278),(981,9335097462319832735940),(983,170428463489062),(984,127008962560166),(986,1531277205525930013),(987,10200973336),(992,1531279404549349396),(993,1531279404817907785),(994,98966515687445),(995,2810153),(996,869298093920936096),(999,1026930678283411508),(1000,169328347742233),(1003,1387137825643986969),(1004,4685869340628640587801),(1005,12138353934861957496840),(1006,9335097462319832473764),(1007,3468402265407464062996),(1012,1531277205526126660),(1013,2064565),(1014,1531277205525733396),(1016,3247018808626725044246),(1018,3394597243923630047252),(1019,12544812900801583972372),(1020,186930197921880),(1021,272378244514519284621179666454),(1022,9335043396581295685780),(1023,102767107193236857987432468),(1026,1148553160883462334),(1030,11437206528223762104329),(1033,1080969466973855761),(1036,15680200863405396246536),(1037,10920940922624901677064),(1044,4624854909797813294788254985568404),(1045,74357498236005667501834374),(1046,1148557008569901229),(1049,1482838),(1050,1144046262788169902),(1057,1139548160853319900),(1060,1062977070912282788),(1061,129757876101316),(1062,130857387728993),(1065,1540279456911376409),(1067,186931808337940),(1083,1396185707030241305),(1086,16175128792),(1087,15504023768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c21c855705f9 0x1f3c02980bf05c2 0x73433d86ab0d3a 0x79c212842900a2) (w 0x6c40ca835309a6 0xe241d580010146 0x6562f58250817f 0x194430b86770446)) (q (w 0x3cc1c684e1045a 0x184c39f859901d2 0x26408a84a500a2 0x42208ac0850712) (w 0x14e2084c0850712 0xc5c25541db81e6 0x452109c4d306a6 0x40a10ac001017e))) (q (q (w 0x183c1fb81bd062e 0x12c434e8137086e 0x5642c585210a5e 0x19ec081c0990286) (w 0x26419785a70f02 0x169a0acc1e70d4a 0x162c19784b10aea 0x1a942e081430132)) (q (w 0xe240ac81e7043b 0x8de0f3867a8453 0xa1434c42298452 0x1ec30385d50632) (w 0xa062868389011e 0x6c405f82150451 0x5fc0e640bf8002 0x12c43c142158396)))) (q (q (q (w 0xdec0134229892e 0x115419f884b07ce 0x73414bc3cf0523 0x72c051821506a6) (w 0x9ac19142158852 0x15843bc859d005a 0x264096802d8fa2 0xa541a5817f0dfe)) (q (w 0x1441f780850396 0x1de409687d08537 0x1564150c5670da6 0xb2152c0850132) (w 0x264042812d092e 0xfd4018402d8382 0x1f4405781270a5e 0x1b8c369815d00a6))) (q (q (w 0xa941178231005a 0xe3c04280990382 0xd4c14b82a780a2 0x28c10a838f0536) (w 0x85621483ef0396 0x8c40a381310891 0x15640f087d1045e 0x13342cf856d0a4a)) (q (w 0x26404282670646 0x1acc3e841318382 0x1a240ae83cf08aa 0xd2c04c86830262) (w 0x10a426982150d0e 0x51e02883ef010a 0x1f4429b814f015d 0xcbc0ae858b0b56))))) (q (q (q (q (w 0x85604280990382 0x85214dc5db065d 0xaae02881cd07a6 0xa9c1a5802d0dfd) (w 0x14ba15fc38f00a2 0x53c1fa80af0062 0x8c40f087d1024e 0xa94369815d045e)) (q (w 0xc604280990382 0x1ec420081a11069 0xcc41b482790786 0x14bc3ad87250e76) (w 0x21427980af0a62 0xf4c01842c5879e 0xfbc26982ab057e 0xa9c0e642ab80a2))) (q (q (w 0xfbc155842b084a 0x8c408d84b2854f 0xf4c26a851b0056 0xcbc14d858b0986) (w 0x26404281cd0c26 0x10ac3cb402b8382 0x8c40be81328237 0x15643e8804b045e)) (q (w 0x1b4c0ae8425058a 0x1a0c07a81310d12 0xe5432c81070236 0x1a1c04c802b0702) (w 0x1441f78085054e 0x99c114404b828e 0xc410a4131825a 0x21438083550267)))) (q (q (q (w 0x10cc0e6414780a2 0xa9e1aa802c8453 0xa9c01842ab810a 0xd2c2698229071e) (w 0x12c0a38051010a 0x4c41aa86e48063 0x12c04280310266 0xddc15d403180a2)) (q (w 0x66410583c1028f 0xe4c32c820d020e 0x1a241c083950796 0xd2c2698433039a) (w 0x652105c099052a 0x156430684e1045a 0x1b4c02784ed01d2 0x6dc1b483fd041a))) (q (q (w 0xa7c13f80f50406 0x1a1c04c820b0d06 0x144018868b0cce 0xa6a018c04b010a) (w 0x1a82025c093072a 0x3d608d804f83ce 0xb1c158812f0509 0x175c2e7856d047a)) (q (w 0x10243fd838f0796 0x87435181430132 0x10dc21986a50b82 0x13c1a584d303ce) (w 0x4be028803101ea 0x6340b987c90d51 0x11b425e84e1069a 0x88c277837d0222)))))) (q (q (q (q (q (w 0x79c268866b0f8a 0x4441a6418d80f2 0x10a43e2822306fa 0x1e40c684d303ce) (w 0x66c0d18250831b 0x11740b987c90806 0x13bc088846d09c2 0x79c33587c50446)) (q (w 0x6360c68425079e 0x26402980630ffd 0x6560f383d30d3a 0xf401c82c103c5) (w 0x9e43d8882b027a 0x41c39487250662 0x2bc32d83810a5e 0x10941e7804b0536))) (q (q (w 0x1a74351809900a6 0xe60c6819503ce 0x1a740a1809908c5 0x12e0f3803d8d4a) (w 0x1f140b8874708d9 0x79c0c6c6a50d3a 0x89c34e404b8096 0x12c0f3820b8d4a)) (q (w 0xc4097804f0072 0x6c405f8031046e 0x88418d40318002 0x12e2f383e507ce) (w 0x45400040bf88aa 0x40a097c0310992 0x1a9410e80990ba6 0x426481e70712)))) (q (q (q (w 0x4bc11b812f0062 0xe3c15541038362 0x144097c133039a 0xe54075828c843b) (w 0xf4c09942278126 0x6c40008051043a 0x6640a384ec843b 0x1a0c106834b0b52)) (q (w 0x19641e582030726 0x51e04c8613072a 0xddc26781990575 0xe7c276868306f6) (w 0x51c1db815d041a 0x184c1ca8659020e 0x1a1c34580990382 0x40d88085043a))) (q (q (w 0xc402884c9096a 0x3a41e241478206 0x8943fa83030702 0x13bc1b487330f8a) (w 0x80e1a5809909da 0x18040cc87330781 0x196c083834b0b52 0x88c3e28645044e)) (q (w 0x1a8c01e82038406 0x132425a81e70d42 0x80e0f38202807b 0x80c0f3818d0415) (w 0x12d401e83d3009e 0x40c01880010992 0x6c40a38237028e 0x16742fd82c88063))))) (q (q (q (q (w 0x4b43e885610a6a 0x2640e683ad0e16 0xe2c0bc403d810a 0x4018803c809f) (w 0x49c11a41038362 0x77c1db87d1027e 0x13c369815d03c2 0x21404c81c100a2)) (q (w 0xc4081804f87a6 0x2641d641038002 0x40c0bcc695028f 0x40e01880010362) (w 0x13740c6c1e70d5d 0x123411f81d48407 0x75633581dd0cb6 0x8e402182f900d9))) (q (q (w 0xe9c05883b30496 0x183c0ea80d701da 0x1c9429b85b3026e 0x43419783790b56) (w 0x1abc38b866b0f8a 0x13ac04c83ab03ce 0x1b610184ed06d2 0x15b428f40b187de)) (q (w 0xcbc36a85ab0306 0x1c5c0a1810d02b2 0x6c40f3806d0d5e 0x2c410184eb0132) (w 0x1b600080310206 0x35e111821f0f89 0x1f7a036c00100da 0xda40f381598e2e)))) (q (q (q (w 0x5620c1c4dd0dc2 0x88c10f864506e2 0x1b40c684dd0306 0x404c81030062) (w 0xde4089801080db 0x1abc33587c50472 0x13ac16a845d03ce 0x35e06b820309da)) (q (w 0x17c408983570021 0x1a6c370882d0472 0x460f386af0cd6 0x80c07887170949) (w 0x88c10f86450d5e 0x403680d70022 0x40c11b81030062 0x13c01e40118362))) (q (q (w 0x131c34a818d007b 0xc400081b10022 0x1ca40cb87108023 0x1f44376855b0236) (w 0x1c14385812d0262 0x2140e683810be2 0xff2027c1c10132 0x8d43d880d904f2)) (q (w 0x4f40a1813f0e22 0x1f440f085f1024e 0x8540ae86d30702 0x8b402783d3076e) (w 0x2640e08051054a 0x404280110062 0xa1c220404f8362 0x9b435287290f0e))))))) (q (q (q (q (q (q (w 0x14bc16e839104d6 0xff425286d101ea 0x1f1407581950e5a 0xc2432d84f70c8a) (w 0x137402886a10d46 0x12fa036c18d03ce 0x19142f880eb0702 0xc2427b82390cb6)) (q (w 0x36626e86a10cd6 0x1b40c6882d03ce 0x13c00880310002 0x70415081e0809f) (w 0x2040c680f58132 0x1c140a184f70cae 0x12d426380d30dba 0x440188001009e))) (q (q (w 0xda432486e0809f 0x14c43ad87790642 0x190c04080eb015a 0xc2432c809309ee) (w 0x24e34384dd098e 0x440278695046e 0x4600081b10062 0x4cc3ef836b0555)) (q (w 0xf404c80850712 0x400886b10cfa 0x86c06640318362 0xf3c426847f0902) (w 0xf4c097404f8cde 0x6c400086b10cfa 0xd2c1e341038022 0x3a430886b5062a)))) (q (q (q (w 0xa341b4804d00a6 0x1ad2093c7df0536 0xc2c02983c50696 0x3bc29b8611015e) (w 0x1fd412d859f01d2 0xdec0c383770642 0x1e5a097c6b906d2 0x1ac409941318866)) (q (w 0x40d8867d0206 0x6741ed41038022 0x113c35e83cb065e 0x4b406f81930236) (w 0x4042867d07a6 0x137401886b90362 0x37e00881030d8e 0x4c435a80530535))) (q (q (w 0x21433e80df0d76 0xc435c81b10002 0x4bc38c40df8022 0x37c1c085f10f42) (w 0x4042866f0cfa 0x1b1c26e80310362 0x404c80110206 0x71c05e882881bf)) (q (w 0xab402d8057079a 0x98c17c842b0516 0xec435a865d01d2 0x2dc389874d063a) (w 0x191c03c83690b62 0x1b0c286808106be 0x16cc2d1875b003a 0xf4c1c4832f0e4a))))) (q (q (q (q (w 0x62407c833c80af 0x1ff4278834d09c2 0x16e26d835f0eea 0x1af413584690501) (w 0x16c1b48057063a 0x7436186b107a6 0x204323808300f2 0xe2419785a30eb6)) (q (w 0xbb420340578c22 0x162c187813d0b62 0x119c27c84af09aa 0x191c21283cf109a) (w 0x74361850d0102 0x50c24e405b8712 0x15c35d805b0d7a 0x17542d58537026e))) (q (q (w 0xe24047832f0c0e 0x6c433e80010a1a 0x37c34b801d0d86 0x3f401240578022) (w 0x13c40c4834d0276 0x56c3e38852804b 0x100c200813d04f2 0x14c0b886bd0906)) (q (w 0xf8c22d86b504b6 0x6240b980250262 0x13c425e84e1024a 0x1ae40c3878f0ffa) (w 0x1b0c33781b10cfa 0x136c1af8079003a 0x1a5c00080810c8e 0x9602b801101be)))) (q (q (q (w 0x12f435e842b0cd9 0x1dd435a846708d2 0xd7c1b480530352 0x16643ef829b0c8e) (w 0x74361850d0712 0x1fdc029806280af 0x204c2a240638d6a 0x1af41e081050c22)) (q (w 0x1aec031811b0696 0x7f413081c4811f 0x1c94191833104ca 0x2bc298852f0eb6) (w 0x4c436986b500a6 0x4bc32e808f07a6 0x49c1c08395071e 0x7435880570d72))) (q (q (w 0x6c433e8001004a 0x26400880df0d2e 0xb1c06340258002 0x15ac1c186bd0a36) (w 0x77c261847f0ace 0x7641d181bf0f42 0x5a40b58189048a 0x7435886bb0daa)) (q (w 0x8b400880df0d2e 0x184418382ac811f 0x4dc21982630086 0x14d435a831d026a) (w 0x9e413f875b0a96 0x15042b385690ad6 0x50c00181e303ca 0xf4c02786bd0e1a)))))) (q (q (q (q (q (w 0x1ac40d8867d011e 0xda403d808300f2 0x37c34b835f0ece 0x191c2d88113045a) (w 0x426e830f0102 0xe00880250d8e 0x16b40f1837510a5 0x25c05780530092)) (q (w 0x8b42b685370e4a 0xb64089859f0b2e 0x1dd41b485b10642 0x137435885990c8e) (w 0x6c433e80010006 0x9436380df0d2e 0xe043ef40038022 0xa32027c369025e))) (q (q (w 0x70c2d4838101d2 0x18c1a5804f0b7a 0x191c040801d0cfa 0x13e26e86b90f1e) (w 0xda424082190dc1 0xf3c212832100d2 0x6dc29886bd0eb6 0x4c435a8053015e)) (q (w 0x204337867d009e 0x137435c878f0c8e 0x1a5c0d880010006 0x4401286c701be) (w 0x1e8a001c0010132 0x12bc28d850d0c0e 0x742c5832f0d86 0x1b1c01886970712)))) (q (q (q (w 0x132435e8143098e 0xc04c81b10cfa 0x3d2012c0010022 0x204c40c4031810a) (w 0x2b43088533009a 0x1282026c0e9020a 0x16a412d83990186 0x19741a5804d0332)) (q (w 0x5c404082270d6a 0x743c786c30c8e 0x9435c80310d2e 0x1b1c35e81430132) (w 0x12d425c84c70992 0x4433e86b10006 0x18d2000c1b10002 0x1f42001c1ef0132))) (q (q (w 0x156c2b380af101a 0x7042bd858d0a5e 0x110c22281ed0d1a 0x1a9c0f78635010a) (w 0xe35f800303ce 0x11d420240018002 0x106c2878639065a 0x46206863101a2)) (q (w 0x21340bf832d0595 0x3ec12880110f62 0x8b411986330c36 0x162c261813d0286) (w 0x13cc1d584d306a6 0x1e40f686210712 0x79c0f7861d0446 0x9dc1564025881a))))) (q (q (q (q (w 0x47c1828005006a 0xdfc03387c90c72 0x344008841b0a1e 0x188426983ab0c62) (w 0x88c20681ef03da 0x14342c886048023 0x1084129846709aa 0xf4c1e7884d05be)) (q (w 0xa540f386330022 0x7bc1d584d306a6 0x462ec80fb081a 0xf940da82a90955) (w 0x18e422a868108a6 0x4420984170c62 0x27404f861b06c2 0x187411180250116))) (q (q (w 0x134c1a981e700f2 0x18841c480510756 0x7bc0e0861f03da 0xda42f94011881a) (w 0x1e9c190822304f2 0x18e4392859d0c32 0x106c2ad85610066 0x7b4310852b025a)) (q (w 0x10340f781c10c3e 0xb7a012c0010022 0x180c30c84f909aa 0x26c0c880190f6a) (w 0xe24028808b013e 0x18cc31883cf0382 0xce07f861b08ce 0x6a41b882230c31)))) (q (q (q (w 0x18e428680330fbe 0x18c4426817f08ce 0xa540f38633004a 0xe241d584d306a6) (w 0x10340f781ed0c42 0x74a012c0010022 0x167c1178525084e 0xda42b383210aee)) (q (w 0x18e404d833f0032 0x105c21a86310b16 0x4401284130286 0x7b40f386210382) (w 0x134c1a9829500a2 0x420681ef0756 0x7b40e640118712 0x4cc01540198712))) (q (q (w 0x7b400c83d3004b 0x66008838900a2 0x4400c83ef0229 0x1a940a986aa8023) (w 0xe2408684130836 0xda43fc80208033 0x16dc2b984d509da 0x5fc35581bb01fe)) (q (w 0xeac2698353079e 0x1d6c0f6867b021a 0xcbc28d86070b46 0x88c03c83890132) (w 0x79c0f786230f8a 0x1aac2f785728043 0x1a940a184170a22 0x19ac3e282230042)))))))) (q (q (q (q (q (q (q (w 0x14dc09b860f0ada 0x2641c4832f0b56 0x7b433d80190d46 0xeac26983530c46) (w 0x8620681e703de 0x55402482b10359 0x64010829b012e 0x168c2b685370eb6)) (q (w 0x19ec04c832f0b56 0x79c1c480110c46 0xd4c14a805103da 0x10340f783ab09a6) (w 0x17dc08740118002 0x106c28786330c72 0x88c02a86e10826 0x187c31e80b50c3a))) (q (q (w 0x420686210f6e 0x116411c4019852a 0x6401e81788043 0xeac26983530022) (w 0x10340f381ed03de 0x2e4058402b8002 0x7b433d808101ae 0xce0f386a50d5e)) (q (w 0x129407880b90305 0x137438b80990066 0x84a019c1e70d5e 0x105c3558747037a) (w 0x4dc30780330826 0x1c5c19785ab0a6e 0x19ec35784dd0132 0xd4c00880190056)))) (q (q (q (w 0x79c26981ed03de 0x461d58001081a 0x21c23a85b10c8d 0x1af426b884d067e) (w 0x107c20c86bb0d86 0x1d941a886b5083a 0x420684d303e2 0x72c00886250d62)) (q (w 0x1af408c86ba8033 0x107c20c841d0d86 0x134c3b283510d6a 0x7ac34b80190d8e) (w 0x44000840d0c4a 0xae25e84ec8033 0x640e580a303e5 0x4240b240338022))) (q (q (w 0x1034019814d0566 0x4435e80190002 0x1f441eb8322806b 0x16ac2d185250eb6) (w 0xf60428099065e 0xcc0a682b30719 0xd400c80110d62 0x181c02d80568067)) (q (w 0x106c19786bb0a36 0x40f4867d0132 0x1af400e86c30712 0x4400c80330d2e) (w 0x105c0f4867c806b 0x1a5c00e86c3006a 0xce00880010066 0x7a4361841b0cf9))))) (q (q (q (q (w 0x40a38697003a 0x1360a38696806b 0x11fc24080cd0432 0xd435d83cf109a) (w 0x7a402640358cde 0x1b0c00e81f2809b 0x13433e804f882e 0xcc36380350d7a)) (q (w 0x400880190146 0x18c414b86388023 0x18cc14a841d083e 0x103411d862f0eca) (w 0xf41c7802c8033 0x214a019c051005b 0x14dc39280af0532 0xc8c01ac59f0b2e))) (q (q (w 0xd2c04c868304ce 0xce04280330d0e 0x19ec352834b0071 0x14409940398d42) (w 0x1154104404d8066 0x9443d883e70336 0x8b409e8125020e 0x15640f087d10cb2)) (q (w 0x5740fc8395041a 0x941db83cf0da6 0x1a2c34481c10132 0x214019804d0d0e) (w 0x79c26980190072 0x4402881ef03da 0x962798001081a 0xce11d84190ec9)))) (q (q (q (w 0x1044343834b0d05 0xd2c34e40398826 0x14420c81330d42 0x13541f8835a809b) (w 0xabc1cf81e10b46 0x26434186d302ba 0x19ec1a580850382 0xcc01c804d0d0e)) (q (w 0x7b40f384d3004a 0x4206801100a2 0x1f442ae80ae804b 0x214018812d02aa) (w 0x44028809900da 0x1361e980250002 0x15634a80930cf5 0xc40ae81510fa1))) (q (q (w 0x144018c0850132 0x640128055009a 0x134c0f381ed03de 0x15e0008011081a) (w 0x1abc351882d01b1 0x6402a804d00ae 0x7bc0f681e709a6 0x94000840d0022)) (q (w 0x105c018815e8033 0x64019803900aa 0x79c0f68051004a 0x4206801109a6) (w 0x21401a87f68033 0x19f40f486970566 0x9635a83d3083a 0x107c361801d0521)))))) (q (q (q (q (q (w 0xf3c35a840d029a 0x70404283dc803b 0x19f40f486970566 0x9435d86b1003a) (w 0x1ae41a5834f0c4a 0x4008840d09a6 0x17414f401d8032 0x7a434b8085076e)) (q (w 0x106420a867d0d86 0x9435d801d0d7a 0xd3c1a586250d6a 0x134c00c86b10d72) (w 0x46000840d0022 0x6626481ef0c65 0x6400ec4130ec9 0x18e2012c0110002))) (q (q (w 0x1d943188417017e 0x10340f381ed03de 0xc6a019c4b7096a 0xf941f38221043e) (w 0x18c431c84550bce 0x6201ac4b7096a 0x9400880010066 0x1a94016868a8033)) (q (w 0x406981e703da 0x6400880510992 0x9040838658804b 0x4541c083950d0e) (w 0x19ec3418691007a 0x131c0f381ed0d2a 0x1044209840f0992 0x640088001004a)))) (q (q (q (w 0x1a94099868a804b 0x132406981e703da 0x1d1c025402d80a2 0x105c01886a30d56) (w 0x14425b84b5081a 0xc60f681e7005a 0xfcc1f8835b0d81 0x1b4c2ac81e109ea)) (q (w 0x26404281c10c26 0x7b401886950cf6 0x14426384b503ce 0x400c8025005a) (w 0x61409c40198022 0xf941f38273004b 0x1b0c35a84550bce 0x7c40f584170832))) (q (q (w 0x12dc25a840d0eca 0x1af400e86bb0c4a 0x64000801d8992 0xe3435c402d8022) (w 0x19f40f4869704f6 0x420884130d6a 0x1af426386c700a2 0x6401680990992)) (q (w 0x53402740318022 0xe7c13d86b48073 0x7041c6815d0d72 0x19f40f48697010a) (w 0x12d400080310072 0x1af426386c700a2 0xb404c80a30992 0x600180110032))))) (q (q (q (q (w 0x1784001c0210ecd 0xf9414e83e88023 0x47418284aa8033 0xf9426f81b504e2) (w 0x179c34084bd07ce 0x12042e2402188aa 0x152c3c08012805b 0xc60e0812d0ad2)) (q (w 0xb201cc68f080d 0xb62d782210472 0x39a010c4310041 0x9c43d5403d8116) (w 0x11e20980468097 0x12aa026c0310aed 0x1b241f382a90302 0x12dc19985e6809f))) (q (q (w 0x1562178455096a 0x13e217804f07c9 0xf941f38129004d 0x10bc22a85e7097a) (w 0x15e2118848804f 0x16e25e84d50c6d 0x46a02ec4890929 0xe6415d40638992)) (q (w 0x3f439785a902ee 0x40405d406786fa 0x151c2d1802880db 0x1ee270844c8053) (w 0xc0c1cd878b0b7d 0x1b54370816b0e66 0x20626381310696 0x16f2036c34b00d9)))) (q (q (q (w 0x42c1e34083859a 0x1ec278408f869e 0x17203dc21b09da 0x9d400c405d8226) (w 0x194c3ee4093800a 0xd8c12f409788ba 0x27c0a0407580ea 0x1be12a806e813b)) (q (w 0xa22058c33b0949 0x4b400940b584ae 0x18f43b087848027 0x13b41318856816f) (w 0x49426984b5088e 0x1d6c0e881d3041a 0x16a433140b98ef2 0xdf407e872f02ee))) (q (q (w 0x137c1bb82b88177 0x2fe0f786b8817b 0x152c00940c38c5e 0x157c0e080138f0e) (w 0x1884319852b0ab6 0x31e000833b0f6e 0x157a066c1ef0d79 0x4b40e9855b0026)) (q (w 0x7bc33e40138382 0x344009816281a3 0x148a063c0c7019a 0x7bc35d40cd8f0a) (w 0x2dc06680d18866 0xcdc0618063018e 0x419a83390676 0x1ad40f7862a816f))))))) (q (q (q (q (q (q (w 0x419d8339016e 0x7841938550816f 0x2e40a185670b9e 0xcc01a80b988d2) (w 0xd5431887610262 0x189403186330382 0x30c3a186210c56 0xcd419c833b066e)) (q (w 0x1af2019c0b70002 0x2dc0f7874506aa 0xcdc06180630066 0xcc0b180010676) (w 0x31e0f786b4806b 0x419c8033006a 0x70405c86c2806b 0x1aec35e869700aa))) (q (q (w 0x134c0f78745003a 0x18c06883350676 0x31c19d83370186 0xce405b8033006a) (w 0xcec23040338002 0xcc0f580330002 0x419d87648067 0xce0198035829a)) (q (w 0x26423584b10fe1 0xcec19b862e816f 0xcdc05f40b98002 0x121205cc0b90002) (w 0x1a205fc3a30486 0x1a61e7842508fe 0x2de0a1827f016d 0x18cc2b982330099)))) (q (q (q (w 0x188c30e80630176 0x18f4310862b0c62 0x2ee03180c6809b 0xf32061c0bd0751) (w 0x24006800f0446 0x45c2d480bd069a 0xdf419a810b02ee 0x5c04f81e08013)) (q (w 0x2240e080310286 0x1a74372841300fa 0x2437686e70dc6 0x2619c833b00f2) (w 0x1a0c08b80670185 0xf040bb80bb0012 0xce4026837d0216 0x1a72004c3350676))) (q (q (w 0x1942006c64b010e 0x193a007c6a5010e 0x191a00bc6a3010e 0x19e0f78697010e) (w 0x2e4019804d0012 0x419c833b066a 0x137427b81f28013 0x23c2518082809b)) (q (w 0x13741be84e9009a 0x7fc122404d8f0a 0x190a03ec18b00ba 0x1d9c043844f008e) (w 0x3c036807d0102 0x5c0f78071086e 0x1e14026861d001a 0x2e400484dd098e))))) (q (q (q (q (w 0xcc0008339066a 0x72c0f587b68013 0x419d8009001b 0x4c425a84f68013) (w 0x1552007c62b03e6 0x126c32e85e90466 0x184423483991026 0x7434b86c304b6)) (q (w 0x5dc43f86bd019a 0xc5421983c105f2 0x42c2d481ef011e 0x4c425a84e9089e) (w 0xdf419f874506fa 0x3e00780c7001e 0xcec00780670c39 0x2e400480330672))) (q (q (w 0xcec0068001066a 0x13a000c0350002 0x261e7887d08aa 0x178a006c02d0dc1) (w 0x1aa007c2510366 0x5e03080e505ce 0x76118813f0f5d 0x392008c02d0021)) (q (w 0x17c00b80dd074a 0x88411c80a8802f 0xe26380030067 0x142201ac553080d) (w 0xd0405b404d8736 0x26c253404f8832 0x9e4194803480bf 0x136411784fc806b)))) (q (q (q (w 0x1ae08883c080cf 0x1b61a280850159 0x1f609582690efd 0x1592040c0010d3d) (w 0x109420040838002 0xfa2047c4c9079e 0x96438e409b884a 0x19d40008678813f)) (q (w 0x176263805c8153 0xfea02bc45500ad 0x13ea056c1450506 0x2143e040b7845e) (w 0x1dec3e840b9868e 0xa3a05cc12d0172 0x68412e40bb81aa 0x172205ec4070802))) (q (q (w 0x14c40d40c380a6 0x4b41e5827c818f 0x26e1e7809a819b 0x8aa040c0810d59) (w 0x2014336405f80be 0x1d40cf40d1898e 0x100c02080ba81a7 0x4c421283cf011e)) (q (w 0x9943f440418992 0x2ee0d1825c811f 0x8e01182d304e9 0x1fe316807f0c99) (w 0xc8c19082c300dd 0x356000862c80df 0x15a06bc0010d09 0x36622a857d01b6)))))) (q (q (q (q (q (w 0x30a06dc17b0645 0xd0c04740c3868e 0x37e05484c0811f 0x332063c419018d) (w 0x22403e40cd8826 0x22619d86d280fb 0x3d631d80850d59 0x3e60e0808903c1)) (q (w 0x179a07ec0010de1 0x1baa07fc4550f4a 0x40e36f81018002 0x1c94205803510a5) (w 0x42604c86fa820b 0x1a4c085c1ed0d89 0x43e0f786c4821b 0x202088c0b90e11))) (q (q (w 0x7840e0811583ce 0x45e08681430d8a 0x1ab401880f50111 0x1c5437d811703ce) (w 0x43c31d810d0db2 0x43c31d81090d8a 0x424031870e8213 0x21fc0888114822f)) (q (w 0x1bac084870f0d8a 0x43c31d810d022e 0x10941e781048223 0x30c38480890a5e) (w 0x1c540e080b9010a 0x22604c84c90db2 0x44419a86fb022a 0x42438781170dd6)))) (q (q (q (w 0x43c31d810d0d8a 0x41633986c48187 0x7ec22f82711095 0x1a433c84e509c6) (w 0x102c2ad87d08213 0x49436281e70d5a 0x1c4138863b0136 0x4141c083a103f6)) (q (w 0x1bac0848069066e 0x30c381884d0902 0x79c07a80b0820b 0x18ec076863b0d8a) (w 0x1c406187030716 0x107c37581050cca 0x1c0c42684730e36 0x202038c6930186))) (q (q (w 0x16ac2b685590fd6 0x18ec1168099065e 0x11cc1a8838101a2 0x1c6c375887d04b2) (w 0x1c4384841b083a 0x1a4c0618703066e 0x50c07c4071881a 0x34607a80b18132)) (q (w 0xd4431d87eb0d5a 0x104c20c86eb0f0a 0x1b6438a80710e1e 0x3d2038c40d0d26) (w 0x55405740ed821e 0x264205858b0a5e 0x1c0c19b863b01ea 0x7bc35681c10186))))) (q (q (q (q (w 0x1c741c486c503ce 0x1a4c061870300e2 0x2bc0a787d080e3 0x162c2d585370a4a) (w 0x3d404c80af865e 0xcdc1c4810f0c76 0x70434980c30e06 0x21405740f58d5a)) (q (w 0x18ea057c1c10132 0x2be05780f9821e 0x30c38183370d26 0x30401180ce8213) (w 0xaf407b81fb08ca 0xd8404382b50caa 0x73c0e9820d00f2 0xcc2011c6d90e2a))) (q (q (w 0x167401a808f00be 0x156c2b087290e4a 0xa3c4154035866e 0xf9c1688275000a) (w 0xd401181250136 0x22404e807d0c76 0x10941e78105052a 0xcdc36c871500d2)) (q (w 0xe1c26481c10d26 0x1c0c1c586650706 0x1f4407c40238186 0x8c384812d006b) (w 0x1234387871d0212 0x15fc3e0405f8d26 0x2d413740798f86 0x1dfc136826b048e)))) (q (q (q (w 0x1e42a181c106c2 0x1de4392859d0052 0x4b402f855b0ac2 0xe1c1c180230e12) (w 0x1c3c07a871d0212 0x1c0c19b86d90e2a 0x1ab403886930186 0x26407c4023891a)) (q (w 0x50c018802983c2 0x1ba02fc1c10d26 0x1674158815b002a 0x157c2b087290a96) (w 0x50c3bf81d30ab6 0x17c07681c1086a 0x1ab4011869300e2 0x560618703066e))) (q (q (w 0x1a4c00a804f01f1 0x34431d40158046 0x8c00a812d021e 0x1ab434986d90e2a) (w 0x1b6405880f8802b 0x1a4c076812d0e2a 0x1de401a40238d5a 0xa401186ad0ace)) (q (w 0x1ab40e086930286 0xe041c4809e8047 0x1c3c05780c30e06 0x1ab400a871b0046) (w 0x30c38183370d26 0xe8428240158fd6 0x42c00a402389c6 0x1a7a014c6fb002b))))))))) (q (q (q (q (q (q (q (w 0x1cc26240359066 0x163c330404f80ea 0x159202fc22d047e 0x1592037c37706f6) (w 0x52038c3970736 0x1d637c80158002 0x134a03cc0010e35 0x81c3b3407d8866)) (q (w 0x1dac0018033092a 0x1852001c6750dfa 0x21dc0ed86610bde 0x156c2b087290a6a) (w 0x214010848f0fa2 0x1852019c0010cea 0x22c3308043002e 0x1b43ec80b303b6))) (q (q (w 0x19342b080f10a6a 0x9242d7822303a2 0x13cc019820d049a 0x35c0e086750006) (w 0xeac04280290002 0x45403a81ed086e 0xa2001c3450206 0x7bc001801781aa)) (q (w 0xa4c01b81208007 0x30a01bc31308e2 0x15400f40438b52 0x30c03184d3006e) (w 0xd2c0f684370396 0xd2c02182410626 0x1bbc0008702803f 0x45403a8003003e)))) (q (q (q (w 0xc36f81010007 0x1bf401986ee8007 0x440318335049e 0x1bc400986f310fa) (w 0x21400080d70cea 0x93c0104011886e 0x40c01480110152 0x3ec33040038006)) (q (w 0x46074864d0fb2 0x7bc00b81ed0005 0x1be403c8003822a 0xbcc06e40038006) (w 0x2c366401381c2 0x1adc00086c48017 0xce05c86de803f 0x35201bc0010c99))) (q (q (w 0xce07e80d70066 0x1b2021c0810002 0x1bf202ac08b01d2 0xadc0494063802a) (w 0xf3c104825d1056 0xac02c84ea80eb 0x1ada03cc4e102d6 0x7bc00f40818002)) (q (w 0x1a42418074803f 0x5a034c4250992 0x20c0fd4017803e 0xa40008034803f) (w 0x171c0528766806b 0x157c0f982490792 0x10ac294841b0cda 0x70402186f1091e))))) (q (q (q (q (w 0x28c01a81cb0002 0x132424a884d002e 0x43428063010a 0x1982021c017006a) (w 0xdc33980f10ce2 0x1a6c00f837906ae 0x7cc006802d06d2 0x21419a804308fe)) (q (w 0x5c05181cb0002 0x18c26e80a9006a 0x13b41ab801e801b 0x202016c4dd0d36) (w 0x1ada006c00d03da 0x36000800d0006 0x4081834b0ddd 0x1ada006c00d0087))) (q (q (w 0x1c00c807583da 0x974151816f0392 0x3427984c9017a 0x15941ae84df0cfe) (w 0x4021884d05e2 0x40c21583cf0096 0xd5c42180350396 0x4178856509be)) (q (w 0xf3c0258043109a 0x1ec200cc1030856 0x15c42581610546 0xd40e5800908aa) (w 0x39c02a80e28013 0x1ca429a88770cc2 0x4943e8855b0ac2 0x2ec15181a50136)))) (q (q (q (w 0x137c02780bd04ba 0x13cc00084c90aca 0x12c021884d001a 0x2400c842b079e) (w 0xd40e580170206 0x3943f680108013 0x198435b822d0116 0x167443b87af03c2)) (q (w 0x7042ad85610e52 0x8b401e4011810a 0x21dc3d781e10cc2 0x17b42b3403d8382) (w 0x98c0b980d3007a 0x1f5c092809b0fba 0x120c3d8813d0022 0x64004828b05ea))) (q (q (w 0x70426483cf109a 0x19d40068085066a 0x40c21580430002 0x123a004c035002e) (w 0x1de4008c7d700ea 0xd400081c10ace 0x7040084019802e 0x4600b80350002)) (q (w 0x13b4275817500b1 0xe14033805b087e 0x88c136826b08de 0x1fb400e80370646) (w 0x7b4246850d0d0a 0x21402886b70006 0x17fc37881030856 0x442b0859d0ab6)))))) (q (q (q (q (q (w 0x3402180090032 0x5c01a80010dea 0x1e401c404b866a 0x17bc12881b30bd6) (w 0x4f401b86150446 0x3c4079822d0d6e 0x1b439a81e101d2 0x442b085350096)) (q (w 0x2400c88770cc2 0x40c33a80430856 0x704264800d09e6 0x2600b80350002) (w 0x2414a80750065 0xd400b80a30002 0x1c8422d8070801b 0x722008c6750e72))) (q (q (w 0x19fc05e82010016 0x137c1ae884309da 0xeec02082f10106 0xd4c0088425079e) (w 0x40068009052a 0x5c05180350396 0x21dc330400b8992 0x156c05d80e70e52)) (q (w 0x1c8c01f85930076 0x13b405e820d0d9a 0x20c26f8843009e 0x440318425079e) (w 0x34004829506a6 0x28c01a81cb0002 0x6600584c9002e 0xbbc17685810079)))) (q (q (q (w 0x4f417a803c806f 0x1ca401b87b10802 0x13b410687230ab6 0x10941e784c9009e) (w 0x5c01a81cb0002 0x1f6408386608073 0x1040a480e903e6 0x13840b984830806)) (q (w 0xcd400580190072 0x10941e780970cea 0xa541a9801100c6 0x72c000800d0012) (w 0x132400b80a3006a 0x116c03a86c88017 0x10941e780970016 0x3401a81cb0002))) (q (q (w 0xf3c2bc884a8017 0x5840344011884a 0x1ca401b87b10802 0x132409287d10ab6) (w 0x72c0008425079e 0x198200cc017006a 0x21dc0e482050026 0x97c050856d0cfe)) (q (w 0xc7c00380050b3e 0x6404d826304ea 0x18c00884e7009e 0x36403783b9009a) (w 0xda41bb837b077a 0x13241a980850016 0x28c01a81cb0002 0x2414a8335002e))))) (q (q (q (q (w 0x7ca004c00d079e 0x5c0518795085a 0x2e00480350396 0x40f687530065) (w 0x2400b80a3006a 0xa4005800910fe 0x121c05080de8003 0xbdc00d819b0372)) (q (w 0x26002800700c2 0xcfa005c1cb00e5 0x72c012400d8396 0x4e04a80448023) (w 0x1bea00bc7230229 0x175a00cc67500ee 0x83423383f70a0e 0x1e9412883c90bea))) (q (q (w 0xffc09281a707d6 0x45400c8417018e 0x1bf40f686850286 0x1d9a00cc0010de6) (w 0x11a400c401b8c92 0xf2437c86df07ee 0xfac206842f0866 0x7b4342814307da)) (q (w 0x156c3c380010de6 0x45200cc55f0a96 0x1f6c2a440258c92 0x22014c0f10692) (w 0x198430a839d0622 0x3a407580ef0296 0x9d41a385dd000a 0xa4377806f06ee)))) (q (q (q (w 0x106402980270df2 0x437980a3052a 0x98c1b481ed0d0a 0x63c02e40058252) (w 0x234213847d0dfa 0x1ebc0f08013045a 0xc7c2cf856d0a6e 0x50c0e086cb0dea)) (q (w 0x2609580010de6 0x7040f0801d02d9 0x159c3ad83248027 0xcd403e876b0026) (w 0x1f44107812b0012 0x1436f8021002e 0x1b2c33a86f504c6 0xda400086f30286))) (q (q (w 0x14a4378864d005e 0x4540e080a300fe 0x1601281ed0d0a 0xf6405580cb0a2d) (w 0xffc05681ab08de 0xfa421986df00a6 0x105c23483f70792 0x49409580ff0df2)) (q (w 0x50c0e086cb0dea 0x437981ed0d0a 0x152c2b38115041e 0x15ac29a85690f02) (w 0x70429486f103a6 0x260f68685022a 0x1dc089802d0a09 0x19d437e876b09ba))))))) (q (q (q (q (q (w 0x70409581d2803b 0x860f68685022a 0x9e217865f0bcd 0x1bd410780090025) (w 0x437981430d96 0x14a4378801d005e 0x7b434281150382 0x1439180098042)) (q (w 0x28c326807f004a 0x7dc0094005822a 0x123c00e8493004b 0x2143e8817d0042) (w 0xdf43778345002e 0x45436586f506d2 0x1bcc0f686850286 0x1aa00bc2230002))) (q (q (w 0x143427f86ef0702 0xfa405b81f509a2 0x7440e9812502ce 0x70437a856d0c12) (w 0x13b426a802b0192 0x11a433a807b031e 0x11c37880270df2 0x1a1408a84f1089e)) (q (w 0x1bf400086f303da 0xc02010c2230dc2 0x19430a86ef0a1a 0x25407d8427001e) (w 0x8bc330808b011a 0x1ebc04881e1045a 0x70436586750dea 0x13c422786e10dfa)))) (q (q (q (w 0x214010400f8446 0x1be42b28417001e 0x1bc4013807b08b6 0x13b422784df008e) (w 0x45433a801709e2 0x1bcc0f686850286 0x45200bc2230002 0xcd41914021810a)) (q (w 0x13b41f084b509a6 0x159c3ad826309e2 0x1bbc1a2831e804f 0x88c013836906fa) (w 0x159c3ad802104c6 0xa400280268053 0x70401080cd0de2 0x98c0f68685022a))) (q (q (w 0x159c3bc80010de6 0x9e10681d0800b 0x842b38779000a 0x7a002c1150382) (w 0x137405f802305a2 0x7e37e876b0e72 0x56c0d780490025 0x157c2a5801382ae)) (q (w 0x7c117842703ae 0x19d437a820d0b5e 0x19843d7822d0d96 0x78404a808d0122) (w 0x1be420b8143000a 0x8406686f1001a 0x1bcc13181150382 0x7e0f686850002))))) (q (q (q (q (w 0x56a014c33501b5 0x84401280490b12 0x1594007864d0052 0x137c270817309a6) (w 0x109c22e83e1096a 0x7427884ed045e 0x1be420b801f0252 0x1b2c33a86f5001a)) (q (w 0x98c01080cd0de2 0x78404a808d0f5e 0x50c08a81c1000a 0x437981ed0d0a) (w 0x3e3e88114801b 0x105c0ad80a7063d 0x152c2ce80c70006 0x84007855f0ac2))) (q (q (w 0x70400281e104c6 0x7b43428143022a 0x341b480010de6 0x7e1178426801f) (w 0x1dac01181130ac9 0xb3c007801f0dfa 0x19840468095001a 0x1ebc04881e1045a)) (q (w 0x70436586f5000a 0x7b43428143022a 0x6a002c0010de6 0x48c008845b0032) (w 0x14b406284c5000e 0x85c0d280dd0016 0x1a6c12782230b5e 0x44c24a80230aca)))) (q (q (q (w 0x78402f86610116 0x4540e086750122 0x1bcc0f686850286 0x13743b580050002) (w 0x1fc01340078dfa 0x1de43788017003a 0x28c00385670062 0x7b434281150382)) (q (w 0x1e00280010de6 0x744004c20d0011 0x1de400b864d00fe 0x4540e080a30ace) (w 0x240eb400b800a 0x28c00b864d00fe 0x1ebc1178427000a 0x1b2c37a808d000e))) (q (q (w 0x70400581e1012a 0x7b43428143022a 0x4a002c0010de6 0x152c0638003082e) (w 0x25421380050abe 0x1ebc0f0822f011a 0x1b2c37a80070016 0x1a140a181150382)) (w 0x1bec00086f303da 0x40f7862c8003 0x150d6e 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h41 h42 h58 h59 h62 h92 h107 h122 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1478 85),Z2641,Z3881⟩,⟨(R u42 Z472 42),Z1774,Z2850,Z4021⟩,⟨Z810,Z2031,(R Z3258 u128 128),Z4134⟩,⟨(R u85 Z1103 85),Z2382,Z3651,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1541,(R Z2668 u60 60),Z3922⟩,⟨(R (R Z562 u91 91) u107 107),Z1844,Z2889,Z4041⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3335,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1168 85),Z2424,Z3716,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1595,(R u37 (R u21 Z2716 21) 37),Z3942⟩,⟨Z648,(R u37 Z1907 37),(R u121 Z2942 121),(R Z4074 u32 32)⟩,⟨(R u27 Z944 27),Z2232,Z3495,(R u27 Z944 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2484 u128 128),Z3774,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z335,(R u101 (R u65 Z1704 65) 101),Z2799,(R Z3971 u107 107)⟩,⟨Z773,(R u37 Z1971 37),(R u121 Z3138 121),Z4105⟩,⟨(R u92 Z1017 92),(R u101 Z2317 101),Z3569,(R u92 Z1017 92)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2579,Z3826,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1490 85),Z2645,Z3886⟩,⟨(R u42 Z479 42),Z1788,Z2855,Z4026⟩,⟨Z815,Z2045,(R Z3262 u128 128),(R Z4146 u62 62)⟩,⟨(R u85 Z1109 85),Z2388,Z3658,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1546,(R u124 Z2678 124),Z3927⟩,⟨Z576,Z1855,(R Z2910 u128 128),Z4045⟩,⟨Z896,Z2188,Z3351,Z896⟩,⟨Z1188,(R Z2434 u107 107),Z3722,Z1188⟩⟩,⟨⟨Z155,(R u92 Z1633 92),(R u101 (R u85 Z2742 85) 101),Z3947⟩,⟨Z671,(R u101 Z1932 101),(R u124 (R u121 Z3027 121) 124),Z4079⟩,⟨Z969,Z2241,Z3510,Z969⟩,⟨(R Z1282 u91 91),Z2488,Z3782,(R Z1282 u91 91)⟩⟩,⟨⟨Z403,(R u42 Z1727 42),Z2811,Z3983⟩,⟨Z777,(R u101 Z1987 101),(R (R Z3205 u122 122) u128 128),Z4109⟩,⟨(R u85 Z1060 85),Z2329,Z3577,(R u85 Z1060 85)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R Z2591 u122 122),Z3832,(R u124 (R u92 Z1435 92) 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1517,Z2650,(R Z3903 u32 32)⟩,⟨(R u27 Z518 27),(R Z1815 u107 107),Z2863,Z4030⟩,⟨Z819,Z2052,Z3318,Z4153⟩,⟨(R u21 Z1130 21),Z2395,Z3668,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u27 Z1571 27),Z2685,Z3932⟩,⟨(R Z590 u28 28),Z1869,(R u57 Z2927 57),(R Z4065 u32 32)⟩,⟨Z901,(R (R Z2194 u41 41) u59 59),Z3433,Z901⟩,⟨Z1201,Z2456,Z3756,Z1201⟩⟩,⟨⟨Z160,(R Z1656 u128 128),Z2766,Z3954⟩,⟨Z720,(R u101 Z1937 101),(R u124 (R u92 Z3098 92) 124),Z4087⟩,⟨Z993,(R u124 Z2269 124),Z3519,Z993⟩,⟨(R (R Z1311 u28 28) u58 58),Z2537,Z3787,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R Z429 u41 41),Z1750,Z2829,Z3991⟩,⟨Z790,(R u101 Z1998 101),(R (R Z3210 u122 122) u128 128),(R Z4125 u107 107)⟩,⟨(R u85 Z1068 85),(R u42 Z2342 42),Z3602,(R u85 Z1068 85)⟩,⟨(R u124 (R u92 Z1440 92) 124),Z2598,Z3840,(R u124 (R u92 Z1440 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1533,Z2657,Z3918⟩,⟨(R u27 Z522 27),Z1828,Z2881,Z4036⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2112 u106 106) u107 107),Z3327,Z4161⟩,⟨(R u85 Z1156 85),Z2412,Z3708,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1583,(R u124 Z2691 124),Z3936⟩,⟨Z613,(R u101 Z1891 101),(R u121 Z2937 121),(R Z4070 u32 32)⟩,⟨Z930,(R u42 Z2225 42),Z3467,Z930⟩,⟨Z1222,Z2462,Z3763,Z1222⟩⟩,⟨⟨Z176,(R u37 (R u1 Z1678 1) 37),Z2794,Z3963⟩,⟨Z734,Z1958,(R u57 Z3118 57),(R Z4099 u62 62)⟩,⟨Z1012,(R u101 Z2307 101),Z3525,Z1012⟩,⟨(R Z1339 u122 122),(R Z2562 u58 58),Z3800,(R Z1339 u122 122)⟩⟩,⟨⟨Z459,Z1765,Z2840,(R Z4014 u62 62)⟩,⟨Z805,Z2011,(R Z3232 u59 59),(R Z4129 u107 107)⟩,⟨(R u21 Z1078 21),Z2365,Z3632,(R u21 Z1078 21)⟩,⟨(R u21 Z1455 21),(R Z2618 u59 59),Z3866,(R u21 Z1455 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1481 85),Z2642,Z3882⟩,⟨(R u42 Z474 42),Z1775,Z2851,Z4022⟩,⟨Z811,Z2042,(R Z3259 u128 128),(R Z4139 u62 62)⟩,⟨(R u85 Z1106 85),Z2383,Z3652,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1542,Z2674,Z3923⟩,⟨Z565,Z1846,Z2897,Z4042⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3337,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1170 85),Z2428,Z3718,(R u85 Z1170 85)⟩⟩,⟨⟨Z141,Z1599,(R u37 (R u21 Z2719 21) 37),Z3943⟩,⟨(R Z666 u69 69),(R u37 Z1910 37),(R u121 Z2943 121),(R Z4075 u32 32)⟩,⟨(R u27 Z945 27),(R u42 Z2234 42),Z3500,(R u27 Z945 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2485 u128 128),Z3775,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z344,Z1712,Z2802,Z3972⟩,⟨Z774,Z1983,(R u121 Z3143 121),Z4106⟩,⟨(R u92 Z1020 92),(R u101 Z2320 101),Z3570,(R u92 Z1020 92)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2580,Z3828,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1493 85),Z2646,Z3896⟩,⟨Z512,Z1797,Z2856,Z4027⟩,⟨Z816,Z2046,Z3263,Z4147⟩,⟨(R u85 Z1111 85),Z2389,Z3660,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1547,(R u124 Z2681 124),Z3928⟩,⟨(R Z586 u28 28),Z1865,(R Z2911 u128 128),Z4046⟩,⟨Z897,(R (R Z2191 u41 41) u59 59),Z3403,Z897⟩,⟨Z1189,Z2435,Z3724,Z1189⟩⟩,⟨⟨Z156,(R u92 Z1637 92),(R u101 (R u85 Z2745 85) 101),Z3949⟩,⟨Z674,(R u101 Z1933 101),(R u121 Z3036 121),(R Z4083 u107 107)⟩,⟨(R Z983 u91 91),(R u124 Z2266 124),Z3512,(R Z983 u91 91)⟩,⟨Z1288,(R u57 Z2490 57),Z3783,Z1288⟩⟩,⟨⟨Z404,(R u42 Z1729 42),Z2814,Z3984⟩,⟨Z778,(R u101 Z1995 101),(R (R Z3206 u122 122) u128 128),(R Z4112 u62 62)⟩,⟨(R u85 Z1062 85),(R u42 Z2330 42),Z3578,(R u85 Z1062 85)⟩,⟨(R u124 (R u92 Z1436 92) 124),(R Z2592 u122 122),Z3833,(R u124 (R u92 Z1436 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1524 u32 32) u62 62),Z2651,Z3904⟩,⟨Z519,(R Z1817 u107 107),Z2865,(R Z4032 u62 62)⟩,⟨Z822,Z2054,Z3321,Z4155⟩,⟨(R u21 Z1131 21),Z2399,Z3670,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u27 Z1572 27),(R u124 Z2687 124),Z3933⟩,⟨(R Z591 u28 28),Z1870,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z4066 u32 32)⟩,⟨Z906,(R (R Z2196 u41 41) u59 59),Z3436,Z906⟩,⟨Z1216,Z2457,Z3758,Z1216⟩⟩,⟨⟨Z161,Z1659,(R Z2777 u62 62),Z3956⟩,⟨Z722,(R u101 Z1938 101),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4089⟩,⟨Z995,(R (R Z2271 u106 106) u107 107),Z3521,Z995⟩,⟨(R (R Z1312 u28 28) u58 58),Z2541,Z3789,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z449 65),Z1754,Z2837,(R Z3997 u107 107)⟩,⟨Z795,(R u101 Z1999 101),Z3211,(R Z4126 u107 107)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u42 Z2347 42),Z3610,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 (R Z1441 u91 91) 92),Z2604,Z3841,(R u92 (R Z1441 u91 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1536,Z2660,Z3919⟩,⟨(R u27 Z528 27),Z1839,Z2882,Z4037⟩,⟨(R u21 (R u1 Z849 1) 21),(R u42 Z2135 42),Z3328,(R Z4163 u62 62)⟩,⟨(R u85 Z1159 85),Z2416,Z3712,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1587,(R u124 Z2693 124),(R Z3938 u62 62)⟩,⟨Z618,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),(R Z4071 u32 32)⟩,⟨Z932,(R u42 Z2227 42),Z3475,Z932⟩,⟨Z1223,Z2468,Z3764,Z1223⟩⟩,⟨⟨Z180,(R u101 (R u65 Z1692 65) 101),Z2796,Z3964⟩,⟨Z747,(R u37 Z1959 37),(R u57 Z3124 57),(R Z4100 u62 62)⟩,⟨(R Z1013 u28 28),(R u101 Z2311 101),Z3563,(R Z1013 u28 28)⟩,⟨(R u27 Z1358 27),(R Z2563 u58 58),Z3810,(R u27 Z1358 27)⟩⟩,⟨⟨(R u42 Z463 42),Z1770,Z2841,Z4017⟩,⟨Z806,Z2016,(R Z3233 u59 59),(R (R Z4131 u62 62) u107 107)⟩,⟨(R u21 Z1080 21),Z2369,Z3635,(R u21 Z1080 21)⟩,⟨(R u21 Z1456 21),(R Z2619 u59 59),Z3868,(R u21 Z1456 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1484 85),Z2643,Z3883⟩,⟨(R u42 Z475 42),Z1782,Z2852,(R Z4024 u107 107)⟩,⟨Z812,Z2043,(R Z3260 u128 128),Z4140⟩,⟨(R u85 Z1107 85),Z2385,Z3653,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1544,(R u124 Z2675 124),(R Z3925 u32 32)⟩,⟨Z566,Z1849,(R Z2906 u128 128),Z4043⟩,⟨Z883,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3339,Z883⟩,⟨(R u85 Z1171 85),(R Z2429 u107 107),Z3719,(R u85 Z1171 85)⟩⟩,⟨⟨Z149,(R Z1600 u91 91),(R u37 (R u21 Z2720 21) 37),Z3944⟩,⟨(R Z669 u69 69),(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122),(R (R Z4077 u32 32) u62 62)⟩,⟨(R u27 Z956 27),(R u42 Z2236 42),Z3508,(R u27 Z956 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2486 u128 128),Z3776,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z346,(R u42 Z1723 42),Z2803,(R Z3979 u62 62)⟩,⟨Z775,(R u101 Z1985 101),(R u121 Z3144 121),Z4107⟩,⟨(R u21 Z1050 21),(R u101 Z2322 101),Z3572,(R u21 Z1050 21)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z2588 u122 122),Z3829,(R (R u27 Z1367 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1500,Z2647,Z3900⟩,⟨(R u27 Z515 27),Z1810,Z2859,Z4028⟩,⟨Z817,Z2048,Z3272,Z4149⟩,⟨(R u85 Z1112 85),Z2390,Z3661,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1553,(R u124 Z2682 124),(R Z3930 u107 107)⟩,⟨(R Z588 u28 28),Z1867,(R u57 Z2923 57),(R Z4048 u62 62)⟩,⟨Z898,(R Z2192 u41 41),Z3410,Z898⟩,⟨Z1194,Z2439,Z3742,Z1194⟩⟩,⟨⟨Z158,(R u92 Z1643 92),(R u101 (R u85 Z2746 85) 101),(R Z3951 u107 107)⟩,⟨Z681,(R u101 Z1934 101),(R u124 (R u92 Z3087 92) 124),(R Z4084 u107 107)⟩,⟨Z989,Z2267,Z3515,Z989⟩,⟨Z1296,Z2511,Z3784,Z1296⟩⟩,⟨⟨Z405,(R u42 Z1732 42),Z2823,(R Z3987 u32 32)⟩,⟨Z784,(R u101 Z1996 101),(R (R Z3207 u122 122) u128 128),Z4113⟩,⟨(R u85 Z1064 85),(R u42 Z2336 42),Z3579,(R u85 Z1064 85)⟩,⟨(R u124 (R u92 Z1438 92) 124),(R Z2593 u122 122),Z3835,(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1527,Z2653,(R Z3908 u107 107)⟩,⟨(R u27 Z520 27),Z1818,Z2869,Z4033⟩,⟨(R u21 (R u1 Z836 1) 21),Z2055,Z3322,(R Z4158 u62 62)⟩,⟨(R u21 Z1133 21),Z2401,Z3680,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1577 u32 32),(R u124 Z2688 124),Z3934⟩,⟨(R u92 Z601 92),(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),(R Z4067 u32 32)⟩,⟨Z908,Z2223,Z3437,Z908⟩,⟨Z1217,Z2458,Z3759,Z1217⟩⟩,⟨⟨Z163,(R u37 (R u1 Z1666 1) 37),Z2790,(R Z3959 u62 62)⟩,⟨Z723,(R u101 Z1939 101),Z3105,Z4092⟩,⟨Z999,(R u37 Z2278 37),Z3522,Z999⟩,⟨(R Z1313 u58 58),Z2551,Z3791,(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1760 u106 106),Z2838,(R Z3998 u107 107)⟩,⟨(R Z798 u32 32),(R u101 Z2000 101),Z3227,(R Z4127 u107 107)⟩,⟨Z1076,(R Z2353 u62 62),Z3613,Z1076⟩,⟨(R u21 Z1449 21),(R Z2615 u59 59),Z3854,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1537,Z2663,Z3920⟩,⟨(R u27 Z531 27),Z1841,Z2885,Z4038⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3331,(R Z4167 u62 62)⟩,⟨(R u85 Z1166 85),Z2417,Z3713,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1588,Z2696,Z3939⟩,⟨Z645,Z1905,(R u121 Z2939 121),(R Z4072 u32 32)⟩,⟨Z936,Z2228,Z3488,Z936⟩,⟨Z1228,Z2474,Z3767,Z1228⟩⟩,⟨⟨Z182,(R u101 (R u65 Z1698 65) 101),Z2797,(R Z3966 u32 32)⟩,⟨Z771,(R u37 Z1969 37),(R u121 Z3132 121),Z4101⟩,⟨(R Z1014 u28 28),(R u101 Z2313 101),Z3564,(R Z1014 u28 28)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2565 u58 58),Z3823,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u42 Z469 42),Z1771,Z2842,(R Z4019 u32 32)⟩,⟨Z807,Z2017,(R Z3234 u59 59),(R Z4132 u107 107)⟩,⟨(R u21 Z1081 21),Z2371,Z3637,(R u21 Z1081 21)⟩,⟨(R u21 Z1462 21),Z2630,Z3875,(R u21 Z1462 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1487 85),Z2644,Z3885⟩,⟨(R u42 Z478 42),Z1785,Z2854,Z4025⟩,⟨Z813,Z2044,(R Z3261 u128 128),Z4143⟩,⟨(R u85 Z1108 85),Z2387,Z3656,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1545,Z2677,Z3926⟩,⟨Z574,Z1853,(R Z2907 u128 128),Z4044⟩,⟨Z894,Z2179,Z3341,Z894⟩,⟨Z1182,(R Z2430 u107 107),Z3721,Z1182⟩⟩,⟨⟨Z154,(R Z1601 u91 91),(R u101 (R u85 Z2736 85) 101),(R Z3946 u32 32)⟩,⟨(R Z670 u69 69),(R u37 Z1913 37),(R u124 (R u121 Z3026 121) 124),(R Z4078 u32 32)⟩,⟨Z959,(R u42 Z2238 42),Z3509,Z959⟩,⟨(R u121 Z1271 121),(R Z2487 u128 128),Z3780,(R u121 Z1271 121)⟩⟩,⟨⟨Z402,(R u42 Z1726 42),Z2806,Z3982⟩,⟨Z776,(R u101 Z1986 101),Z3192,Z4108⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2325,Z3574,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R Z2589 u122 122),Z3830,(R u124 (R u92 Z1433 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1506,Z2648,Z3901⟩,⟨Z516,(R Z1813 u107 107),Z2861,Z4029⟩,⟨Z818,Z2051,Z3317,(R Z4152 u62 62)⟩,⟨Z1129,Z2394,Z3665,Z1129⟩⟩,⟨⟨(R u1 Z102 1),(R u27 Z1566 27),(R u124 Z2684 124),Z3931⟩,⟨(R Z589 u28 28),Z1868,(R u57 Z2925 57),Z4049⟩,⟨Z899,(R (R Z2193 u41 41) u59 59),Z3432,Z899⟩,⟨Z1195,Z2451,Z3746,Z1195⟩⟩,⟨⟨Z159,(R u92 Z1644 92),Z2753,Z3953⟩,⟨Z718,(R u101 Z1936 101),(R u124 (R u92 Z3088 92) 124),Z4085⟩,⟨Z992,(R u124 Z2268 124),Z3517,Z992⟩,⟨(R (R Z1310 u28 28) u58 58),(R u121 Z2516 121),Z3786,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z408 1),Z1735,Z2824,(R Z3988 u32 32)⟩,⟨Z788,(R u101 Z1997 101),(R Z3209 u122 122),(R Z4124 u107 107)⟩,⟨(R u85 Z1066 85),(R u42 Z2340 42),Z3598,(R u85 Z1066 85)⟩,⟨(R u124 (R u92 Z1439 92) 124),Z2594,Z3837,(R u124 (R u92 Z1439 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1530,Z2654,Z3911⟩,⟨Z521,Z1822,Z2880,(R Z4035 u32 32)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2056,Z3325,(R Z4159 u62 62)⟩,⟨(R u21 Z1144 21),Z2411,Z3707,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1582,(R u124 Z2690 124),Z3935⟩,⟨(R u92 Z610 92),(R u101 Z1889 101),(R u121 Z2936 121),(R (R Z4069 u32 32) u107 107)⟩,⟨Z927,(R u42 Z2224 42),Z3439,Z927⟩,⟨Z1218,Z2460,Z3762,Z1218⟩⟩,⟨⟨Z174,(R u37 (R u1 Z1672 1) 37),Z2793,Z3960⟩,⟨Z724,(R u101 Z1941 101),(R u57 Z3117 57),Z4095⟩,⟨(R Z1011 u28 28),(R u101 Z2304 101),Z3524,(R Z1011 u28 28)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2557,Z3792,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z455,(R Z1763 u106 106),Z2839,Z4004⟩,⟨Z804,Z2009,Z3231,(R Z4128 u107 107)⟩,⟨(R u21 Z1077 21),Z2358,Z3620,(R u21 Z1077 21)⟩,⟨(R u21 Z1452 21),(R Z2616 u59 59),Z3861,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1539,Z2666,Z3921⟩,⟨(R u27 Z532 27),Z1842,Z2886,(R Z4040 u107 107)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u42 (R Z2139 u41 41) 42),Z3333,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1167 85),Z2418,Z3715,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1589,(R u37 (R u21 Z2710 21) 37),Z3940⟩,⟨Z647,(R u37 Z1906 37),(R u121 Z2941 121),(R Z4073 u32 32)⟩,⟨(R u27 Z941 27),Z2230,Z3491,(R u27 Z941 27)⟩,⟨Z1235,(R Z2482 u128 128),Z3773,Z1235⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1703 65) 101),Z2798,Z3967⟩,⟨Z772,(R u37 Z1970 37),(R u121 Z3137 121),(R Z4104 u107 107)⟩,⟨(R Z1015 u28 28),(R u101 Z2316 101),Z3568,(R Z1015 u28 28)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2567 u58 58),Z3825,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨Z471,Z1773,Z2849,Z4020⟩,⟨Z809,Z2028,(R Z3237 u59 59),Z4133⟩,⟨(R u21 Z1085 21),Z2375,Z3645,(R u21 Z1085 21)⟩,⟨(R u85 Z1475 85),Z2639,Z3880,(R u85 Z1475 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
