import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201251864) (lf 155653) (lf 155653)) (lf 319523) (lf 811075) (lf 62129856716849)) (node (node (lf 15944059559941) (lf 11274838056) (lf 15944059559941) (lf 15944059559941)) (lf 1925293) (lf 13893165199) (lf 1148555359906676926)) (node (node (lf 47830433718291) (lf 125359358771296) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607889) (lf 12839366271999406604316) (lf 3457327)) (node (lf 14832345229) (lf 12953493677) (lf 7449944135) (lf 3424613))) (node (node (node (lf 2483200005) (lf 10469687324) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 12027664488512300269574) (lf 1007667)) (node (node (lf 927837190414786694) (lf 125356405981236) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719399) (lf 15101206733) (lf 3449251)) (node (node (lf 100615582834823) (lf 17047576702) (lf 100615582834823) (lf 100615582834823)) (lf 29140480991253) (lf 69825498701855) (lf 3309887)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 16175145189) (lf 3342703))) (node (node (node (lf 4764852231) (lf 125354929586206) (lf 4764852231) (lf 4764852231)) (lf 3691372583) (lf 12175328519692063703106) (lf 2023607)) (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 12819226767) (lf 52232775721031) (lf 3408153)) (node (lf 720660063086346376) (lf 11437233557518980268054) (lf 1144036915530023070) (lf 3244363)) (node (lf 35736342732817) (lf 140200686117051) (lf 2056427) (lf 3359103))) (node (node (node (lf 22541666164743) (lf 704547) (lf 22541666164743) (lf 22541666164743)) (lf 57727649128457) (lf 14832738501) (lf 17114816699)) (node (node (lf 3557007381) (lf 15302418532) (lf 3557007381) (lf 3557007381)) (lf 62125695639569) (lf 1777817) (lf 3178789)) (node (lf 981886983818403986) (lf 35737953542169) (lf 1013431976446263456) (lf 3490135)) (node (lf 123708011454623) (lf 9371810785588751548574) (lf 7584210991) (lf 123154966773776)))) (node (node (node (node (lf 1597573) (lf 15771828248) (lf 1597573) (lf 1597573)) (lf 1368227) (lf 1859779) (lf 111225344864161882050265136)) (node (node (lf 9887797121270329483268) (lf 125355600674856) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430754) (lf 1712209) (lf 70927023611969)) (node (node (lf 30238247673863) (lf 16913268832) (lf 30238247673863) (lf 30238247673863)) (lf 3691421747) (lf 123709890863261) (lf 3424565)) (node (lf 86441664369572614550798350) (lf 16980123821) (lf 1612349146718289990) (lf 3359079))) (node (node (node (lf 11074084997) (lf 15771861020) (lf 11074084997) (lf 11074084997)) (lf 125906229469349) (lf 14564237449) (lf 2023651)) (node (node (lf 7674566190327676371080) (lf 16912908340) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3154436111) (lf 16175079633) (lf 3178761)) (node (lf 819738705199775878) (lf 11363716797751741530132) (lf 52232641437727) (lf 3440961)) (node (lf 1318945) (lf 69823350956079) (lf 15638241449) (lf 3457393))) (node (node (node (lf 9597689991) (lf 16912728094) (lf 9597689991) (lf 9597689991)) (lf 100616656707719) (lf 1925325) (lf 2015464)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 12617996333166656798742) (lf 3522841)) (node (lf 972865490711134344) (lf 1107989974220161190) (lf 53332555735073) (lf 3211601)) (node (lf 53328528744465) (lf 106115691307167) (lf 13429734148749316948012) (lf 3473791))) (node (node (node (lf 9739988966106397196292) (lf 15302156388) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 89464347826477860678565896) (lf 1695823) (lf 2089087)) (node (node (lf 99516071190675) (lf 16107724912) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 14967087323) (lf 3326247)) (node (lf 10478164982626875818004) (lf 11585104751532957909018) (lf 1053967672365564066) (lf 3342685)) (node (lf 106113677893777) (lf 1581121) (lf 8523735087) (lf 16912613392)))) (node (node (node (node (lf 1335443) (lf 86871887822876) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 11953940561512599404548) (lf 1085498367919587536)) (node (node (lf 918828892453707908) (lf 16912810024) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686309) (lf 62128917192721) (lf 3195139)) (node (node (lf 47832447049751) (lf 131956697071716) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 1135028616763637916) (lf 3359031)) (node (lf 122606352326811) (lf 16979959965) (lf 1612349146315407398) (lf 3506535))) (node (node (node (lf 11074183301) (lf 10603487262) (lf 11074183301) (lf 11074183301)) (lf 8412490009117514285188) (lf 1044953874766020804) (lf 2056371)) (node (node (lf 7674638256168252833928) (lf 13087719478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91277957943850287122137102) (lf 5973254165) (lf 3244301)) (node (lf 18143619768329) (lf 12148056213) (lf 123710025195679) (lf 3547567)) (node (lf 53328528793629) (lf 69823216672815) (lf 1908905) (lf 3391859))) (node (node (node (lf 10134610055) (lf 12080021539) (lf 10134610055) (lf 10134610055)) (lf 819750800901554310) (lf 1053962173398220994) (lf 2056315)) (node (node (lf 3556941843) (lf 131954281152576) (lf 3556941843) (lf 3556941843)) (lf 62126769446959) (lf 1777753) (lf 3326235)) (node (lf 32437673631771) (lf 9076653868811560468630) (lf 106390194929471084095537184) (lf 3424597)) (node (lf 88521357631633) (lf 140200551866551) (lf 139104127590605) (lf 85771570872336))) (node (node (node (lf 11342520455) (lf 16107462768) (lf 11342520455) (lf 11342520455)) (lf 1044928033423917192) (lf 6375989319) (lf 14093889002893577404478)) (node (node (lf 99516071190661) (lf 17047249022) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766697) (lf 9224371956933029675162) (lf 3457321)) (node (lf 10537361557) (lf 12819325083) (lf 107598678076773038304280644) (lf 3408225)) (node (lf 123705863905425) (lf 11806492703664705503264) (lf 132507191861423) (lf 10200834072)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 1026932878448541828) (lf 1007733)) (node (node (lf 87420906365063) (lf 12080144436) (lf 87420906365063) (lf 87420906365063)) (lf 15906218149) (lf 14027448465) (lf 3293443)) (node (node (lf 87421443301523) (lf 16108052592) (lf 87421443301523) (lf 87421443301523)) (lf 12550856883) (lf 53332690001999) (lf 3506487)) (node (lf 105014032031887) (lf 1564735) (lf 7584161833) (lf 3244397))) (node (node (node (lf 2617319431) (lf 105563719991326) (lf 2617319431) (lf 2617319431)) (lf 3154452519) (lf 1044953874766020744) (lf 958565)) (node (node (lf 10109040946669330530323) (lf 12214689846) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 16040468655) (lf 1531274456746983444) (lf 3178773)) (node (lf 84628054252200188107210760) (lf 31339772698647) (lf 140202699612319) (lf 3293509)) (node (lf 53330676293663) (lf 96114251527134608856825886) (lf 1007723) (lf 3449251))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 31339370061863) (lf 7315497029) (lf 17114833147)) (node (node (lf 1677893637) (lf 1597526) (lf 1677893637) (lf 1677893637)) (lf 35737416605713) (lf 6510288921) (lf 3490077)) (node (lf 87421711769747) (lf 35737953558569) (lf 123710025212113) (lf 3359063)) (node (lf 106113677910169) (lf 140200551833759) (lf 9298226494919463764140) (lf 100065222246416))) (node (node (node (lf 11342520453) (lf 17046986878) (lf 11342520453) (lf 11342520453)) (lf 876603) (lf 14966989007) (lf 140203773386943)) (node (node (lf 810733704834072708) (lf 1925206) (lf 810733704834072708) (lf 810733704834072708)) (lf 132504104607917) (lf 6510321741) (lf 3244331)) (node (lf 10805813397) (lf 12953542813) (lf 1062977070778040516) (lf 3514795)) (node (lf 8265006124671624773776) (lf 106115624206496) (lf 1974385) (lf 100065759117336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123155503644696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 417827) (lf 1614019) (lf 62129454063665)) (node (node (lf 24740957921293) (lf 13087604776) (lf 24740957921293) (lf 24740957921293)) (lf 1532079) (lf 16040845519) (lf 1148553160883421374)) (node (node (lf 17044108140551) (lf 15033262176) (lf 17044108140551) (lf 17044108140551)) (lf 8855301943827497320616) (lf 139103322218715) (lf 3277107)) (node (lf 8117288054694580748428) (lf 12953493661) (lf 7449944103) (lf 3457381))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 13893165191) (lf 811059)) (node (node (lf 927837191354310790) (lf 12080472116) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228259887) (lf 16174948557) (lf 3514795)) (node (node (lf 100615985488019) (lf 16913399920) (lf 100615985488019) (lf 100615985488019)) (lf 31339638464533) (lf 69825364451415) (lf 3350935)) (node (lf 8191210140627843104910) (lf 35738356211743) (lf 132506789388457) (lf 3375473))) (node (node (node (lf 2617434119) (lf 10604077086) (lf 2617434119) (lf 2617434119)) (lf 3691307015) (lf 1695949) (lf 17114783927)) (node (node (lf 14161207443) (lf 12885450816) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 52232775720983) (lf 3424537)) (node (lf 7969714099905612644488) (lf 11437260579666835849238) (lf 1843297) (lf 3260747)) (node (lf 53328528777233) (lf 106115691372719) (lf 1941613) (lf 3383707))) (node (node (node (lf 22541129293829) (lf 1335382) (lf 22541129293829) (lf 22541129293829)) (lf 89464347826477860678582308) (lf 15906480325) (lf 16980599005)) (node (node (lf 3556941829) (lf 1925187) (lf 3556941829) (lf 3556941829)) (lf 62126769446929) (lf 1794139) (lf 3227941)) (node (lf 981886983952621714) (lf 31339638497305) (lf 1013430876934635680) (lf 3539287)) (node (lf 88521223381137) (lf 9371810785588751483038) (lf 69826572574799) (lf 125353990062096)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 1466531) (lf 1613893) (lf 111225898279995991998988336)) (node (node (lf 86321394720901) (lf 11275165736) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 62128917192783) (lf 70926084087873)) (node (node (lf 47830433718279) (lf 139653010145376) (lf 47830433718279) (lf 47830433718279)) (lf 3959857203) (lf 139103322218653) (lf 3473717)) (node (lf 86441664369572614550765582) (lf 16980123805) (lf 1612349146718289958) (lf 3408231))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 15638143185) (lf 2023635)) (node (node (lf 7674638247921714299016) (lf 139650057355316) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468967) (lf 15101206673) (lf 3211529)) (node (lf 819742003734659206) (lf 93091568007182266614972436) (lf 69825364418591) (lf 3473729)) (node (lf 18144022470681) (lf 69823350956063) (lf 1974505) (lf 3482023))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (lf 100617059360903) (lf 1794255) (lf 2015448)) (node (node (lf 1677893651) (lf 125357211287616) (lf 1677893651) (lf 1677893651)) (lf 35737416622121) (lf 1540282755513507862) (lf 3244315)) (node (lf 972865490711117960) (lf 1107989974220161174) (lf 70925010313249) (lf 3342673)) (node (lf 53330676293657) (lf 140200686117039) (lf 139104396091621) (lf 3506559))) (node (node (node (lf 9740061023700435124228) (lf 1925155) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318121824421) (lf 5436465223) (lf 70927023825007)) (node (node (lf 99516339626131) (lf 2064451) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 14832853147) (lf 3375401)) (node (lf 10478164980977407000588) (lf 1564859) (lf 1876069) (lf 3211615)) (node (lf 123705863938193) (lf 11806208975238511067168) (lf 110621361578709332567638062) (lf 139647641436176)))) (node (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 15369609413) (lf 1085498367919587504)) (node (node (lf 17043571204103) (lf 139649252048936) (lf 17043571204103) (lf 17043571204103)) (lf 1450157) (lf 12396716465226540220432) (lf 3227907)) (node (node (lf 47832446984199) (lf 16913301604) (lf 47832446984199) (lf 47832446984199)) (lf 92484965266054652776169490) (lf 1826911) (lf 3408183)) (node (lf 122606352326807) (lf 864793395117523100) (lf 1908841) (lf 3539303))) (node (node (node (lf 13221666949) (lf 92369580261406) (lf 13221666949) (lf 13221666949)) (lf 8412526040113556504708) (lf 972891882010476680) (lf 1859795)) (node (node (lf 1204243) (lf 12214517814) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 7852466197) (lf 3244303)) (node (lf 84628054144109948558278664) (lf 99517749035156) (lf 140202833862863) (lf 3178821)) (node (lf 35736342749209) (lf 69823216672799) (lf 893035) (lf 3424627))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 6241787981) (lf 8523833435)) (node (node (lf 29139004497941) (lf 16913006656) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605737) (lf 6510288983) (lf 3375389)) (node (lf 50029859676187) (lf 35737953558581) (lf 106390194929471084095471648) (lf 3473749)) (node (lf 106113677910173) (lf 140200551866527) (lf 139104127590573) (lf 86871082516496))) (node (node (node (lf 84122371432581) (lf 2064419) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957384) (lf 7449731143) (lf 14093889002893577273406)) (node (node (lf 99516339626117) (lf 15033172054) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 1810525) (lf 3506473)) (node (lf 10537361549) (lf 12550824091) (lf 107598678076773038304280612) (lf 3440993)) (node (lf 123708011454617) (lf 96718788228421268019740704) (lf 140203773255855) (lf 10939990040)))) (node (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 1630279) (lf 958563)) (node (node (lf 96217938927759) (lf 13087703092) (lf 96217938927759) (lf 96217938927759)) (lf 1417357) (lf 132506252353743) (lf 3326211)) (node (node (lf 100615582834835) (lf 2064491) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 69825498701911) (lf 3522871)) (node (lf 122608365592731) (lf 35738356244535) (lf 62129454227497) (lf 3342701))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (lf 30239321546759) (lf 1044953874766004360) (lf 7852564533)) (node (node (lf 10134659219) (lf 15772074038) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 1531287651155116052) (lf 3293461)) (node (lf 84628054252200188107194376) (lf 34638307581975) (lf 140202699514015) (lf 3342663)) (node (lf 18143888220177) (lf 96114251522628260181950494) (lf 1941739) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786663433) (lf 7315628109) (lf 16980599003)) (node (node (lf 3556974613) (lf 15033172035) (lf 3556974613) (lf 3556974613)) (lf 62126769446957) (lf 1843417) (lf 3522845)) (node (lf 120407194837147) (lf 35737953558553) (lf 123710025179297) (lf 3408215)) (node (lf 123705863954585) (lf 140200551768223) (lf 1957999) (lf 105562780467216))) (node (node (node (lf 10268844169) (lf 98967321215016) (lf 10268844169) (lf 10268844169)) (lf 10994736881380318609442) (lf 16040730831) (lf 1148555360443678942)) (node (node (lf 1237015) (lf 16107044950) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 6510321693) (lf 3260715)) (node (lf 14832378013) (lf 16980123835) (lf 1062977070778040484) (lf 3539297)) (node (lf 8265006124671490523280) (lf 1597507) (lf 70926084202605) (lf 105563317338136))))) (node (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 811043) (lf 1630403) (lf 111225898279995991999184976)) (node (node (lf 42333143965709) (lf 11274993704) (lf 42333143965709) (lf 42333143965709)) (lf 1925295) (lf 14966972559) (lf 70927023743073)) (node (node (lf 30238650343447) (lf 15772418144) (lf 30238650343447) (lf 30238650343447)) (lf 8855234388183685070992) (lf 139103053766813) (lf 3375413)) (node (lf 1302559) (lf 16980123829) (lf 7047012391) (lf 3506533))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 113263053914246) (lf 1666398940121808946)) (node (node (lf 26939175837705) (lf 15772057652) (lf 26939175837705) (lf 26939175837705)) (lf 7449485359) (lf 14027432081) (lf 3547567)) (node (node (lf 100615985488007) (lf 139654083887216) (lf 100615985488007) (lf 100615985488007)) (lf 11363446580124630417428) (lf 52232909938719) (lf 3375425)) (node (lf 8191210140627843072142) (lf 69823350956087) (lf 1908965) (lf 3408241))) (node (node (node (lf 4764917767) (lf 15771877406) (lf 4764917767) (lf 4764917767)) (lf 88858040197222780681601030) (lf 1679555) (lf 16577798361)) (node (node (lf 12013756563) (lf 13087801408) (lf 12013756563) (lf 12013756563)) (lf 16040452239) (lf 48934106488855) (lf 3473689)) (node (lf 972865490711134356) (lf 11437260579116744491030) (lf 53332690051153) (lf 3293515)) (node (lf 53330676293661) (lf 106115691372703) (lf 62129722662989) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 15033172003) (lf 22541666164741) (lf 22541666164741)) (lf 89464347826474012186542088) (lf 14832738445) (lf 16980484317)) (node (node (lf 83417800140907063963435012) (lf 1925315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783081) (lf 6376104027) (lf 3309861)) (node (lf 1286173) (lf 35737953443865) (lf 1859683) (lf 3359067)) (node (lf 106113677893785) (lf 9371810785588483047582) (lf 69826572574767) (lf 9664552976)))) (node (node (node (node (lf 1335431) (lf 16912678936) (lf 1335431) (lf 1335431)) (lf 1859747) (lf 6778626117) (lf 111225898279995991730552880)) (node (node (lf 95118293082253) (lf 15771959336) (lf 95118293082253) (lf 95118293082253)) (lf 3288703013) (lf 53331750412305) (lf 3162371)) (node (node (lf 47832447000599) (lf 15301697636) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 139103053652125) (lf 3506485)) (node (lf 88521357615255) (lf 16980025517) (lf 1612345847780524070) (lf 3424615))) (node (node (node (lf 10000375941) (lf 16912711708) (lf 10000375941) (lf 10000375941)) (lf 125906229436549) (lf 14564335753) (lf 2023603)) (node (node (lf 7674638256168252850316) (lf 105565330604086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243471) (lf 16174948497) (lf 3326217)) (node (lf 1253401) (lf 11363716796102272647188) (lf 105785658228184424664121374) (lf 3506497)) (node (lf 18144022470673) (lf 69823216705591) (lf 16175145129) (lf 3539313))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 819750800968704162) (lf 1925327) (lf 16510681304)) (node (node (lf 29139004465171) (lf 12885778496) (lf 29139004465171) (lf 29139004465171)) (lf 26941189333009) (lf 1540279456911376406) (lf 3277083)) (node (lf 1269787) (lf 1107986125593821334) (lf 106390194929471084095537232) (lf 3375445)) (node (lf 53330676293649) (lf 140200686117023) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 1335403) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289447) (lf 6376005711) (lf 69827243532351)) (node (node (lf 86321931657349) (lf 2064579) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607919) (lf 14967070875) (lf 3408169)) (node (lf 10478164982626875768844) (lf 1532083) (lf 55531981545509) (lf 3318163)) (node (lf 123708011454621) (lf 11806492703664705568816) (lf 140203907735759) (lf 85772107743256)))) (node (node (node (node (lf 873787397950718084) (lf 10940022812) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902597) (lf 13758931077) (lf 1085498367650955440)) (node (node (lf 25840603766799) (lf 100067638165556) (lf 25840603766799) (lf 25840603766799)) (lf 11879686285) (lf 15101206735) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 139653278580836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282405043) (lf 53332690034775) (lf 3424567)) (node (lf 122608365609119) (lf 1135012671697289372) (lf 7584161893) (lf 3260777))) (node (node (node (lf 13221798021) (lf 98966650126366) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 1044949476048404616) (lf 1859763)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 6241689621) (lf 3358995)) (node (lf 84628054252200188107210772) (lf 1499191) (lf 123710025097375) (lf 3227973)) (node (lf 53328528793625) (lf 69823216607263) (lf 909419) (lf 3539315))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 22542605918217) (lf 5436448781) (lf 8523833403)) (node (node (lf 1946361877) (lf 139650862661696) (lf 1946361877) (lf 1946361877)) (lf 26941055115281) (lf 5973401625) (lf 3391773)) (node (lf 10404368998033204142098) (lf 31339772813353) (lf 106390194929471083827036192) (lf 3490133)) (node (lf 123705863954589) (lf 105015642808479) (lf 8855504637150434525356) (lf 92368640737296))) (node (node (node (lf 9731907717) (lf 2064547) (lf 9731907717) (lf 9731907717)) (lf 1044931881915941000) (lf 7449862223) (lf 14093889002892771967038)) (node (node (lf 702645114753925252) (lf 15301640278) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030833321) (lf 6510321755) (lf 3522857)) (node (lf 14832345243) (lf 16845856923) (lf 107598678058756990325784612) (lf 3473761)) (node (lf 123708011454609) (lf 11806492703664302850080) (lf 1080995317913600174) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 55528357404677) (lf 5839118407) (lf 958515)) (node (node (lf 113810124972175) (lf 12080300084) (lf 113810124972175) (lf 113810124972175)) (lf 1941677) (lf 123709085573265) (lf 3350935)) (node (node (lf 87421443301511) (lf 2064619) (lf 87421443301511) (lf 87421443301511)) (lf 6863008549520194945170) (lf 53332690001951) (lf 3391803)) (node (lf 7010483411371519295630) (lf 35738356244511) (lf 1621357445551783976) (lf 3244399))) (node (node (node (lf 1543626759) (lf 10603905054) (lf 1543626759) (lf 1543626759)) (lf 3691323431) (lf 745549) (lf 958517)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 11745419407) (lf 1531287650886516756) (lf 3211543)) (node (lf 119307280507029) (lf 11437260579666835947558) (lf 1144037465621479630) (lf 3162443)) (node (lf 35736342732825) (lf 106115691405495) (lf 1958123) (lf 3219847))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 14027432133) (lf 16980598971)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 35737416572945) (lf 15101272217) (lf 3359007)) (node (lf 981871590655615122) (lf 31339772715033) (lf 1013431976714764496) (lf 3424599)) (node (lf 106113677910161) (lf 7084410014100092207262) (lf 8523751535) (lf 9664225296))) (node (node (node (lf 11342585993) (lf 100066832859176) (lf 11342585993) (lf 11342585993)) (lf 1433773) (lf 14966972615) (lf 1148555360443678910)) (node (node (lf 17044108140563) (lf 2064470) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607913) (lf 53332555702301) (lf 3309867)) (node (lf 121506572181645) (lf 16980074677) (lf 1044961022799544484) (lf 3375461)) (node (lf 1335331) (lf 565315) (lf 62129856946225) (lf 10201096216))))) (node (node (node (node (node (lf 1204357) (lf 10201423896) (lf 1204357) (lf 1204357)) (lf 1351843) (lf 1728707) (lf 111225898279995991999184944)) (node (node (lf 42334217805837) (lf 123156577386536) (lf 42334217805837) (lf 42334217805837)) (lf 1925307) (lf 16040714383) (lf 70927023743041)) (node (node (lf 47830836387863) (lf 131956428636256) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 139103322218701) (lf 3391797)) (node (lf 86441664369572614550798358) (lf 12953428125) (lf 7449665575) (lf 3539301))) (node (node (node (lf 10000343173) (lf 10469859356) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 14564335813) (lf 2056439)) (node (node (lf 6493974569610265067656) (lf 131953475846196) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 132506252353741) (lf 3383707)) (node (node (lf 711652314142883974) (lf 17047715966) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363716797751741530148) (lf 69825364418639) (lf 3408193)) (node (lf 8191210140077751713934) (lf 35738356146207) (lf 15638241449) (lf 3441009))) (node (node (node (lf 4765048839) (lf 131951999451166) (lf 4765048839) (lf 4765048839)) (lf 100617059377319) (lf 1794253) (lf 16510681304)) (node (node (lf 7748434236364146507923) (lf 12885606464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715618958) (lf 1540282755513507910) (lf 3490073)) (node (lf 972861642219094152) (lf 855784546461073558) (lf 53332690051105) (lf 3342667)) (node (lf 35736342700049) (lf 140200686117047) (lf 62129722662957) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 15033720928) (lf 22541666230281) (lf 22541666230281)) (lf 89464347826477860678582280) (lf 15906480269) (lf 139105000063196)) (node (node (lf 86321931657363) (lf 16107044931) (lf 86321931657363) (lf 86321931657363)) (lf 97318524493969) (lf 12765696389844770185242) (lf 3309863)) (node (lf 51129237069845) (lf 8254906427) (lf 827491) (lf 3277149)) (node (lf 123705863938201) (lf 9371806279240076607646) (lf 8523735119) (lf 131951059927056)))) (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (lf 1351717) (lf 6778560517) (lf 111225898279994892218925104)) (node (node (lf 112710479126669) (lf 131952670539816) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 62128917192781) (lf 3187075)) (node (node (lf 47832446984211) (lf 15772450916) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 1008927827197264028) (lf 3522869)) (node (lf 105014166282395) (lf 16980025501) (lf 1612349146718060582) (lf 3457383))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (lf 6641602578041397330052) (lf 15638077577) (lf 2056419)) (node (node (lf 7674638256168252850312) (lf 12214362166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 119860928987282) (lf 3178765)) (node (lf 18143619768341) (lf 11363716797751741415444) (lf 140202833862875) (lf 3522881)) (node (lf 35736342749213) (lf 69823216705567) (lf 16175145129) (lf 3359091))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (lf 783718705347707014) (lf 1925339) (lf 1900760)) (node (node (lf 1946329107) (lf 15772155968) (lf 1946329107) (lf 1946329107)) (lf 62125695688745) (lf 1540282755446259734) (lf 3293467)) (node (lf 17044376608787) (lf 1107989974220062870) (lf 106389051217826615441096736) (lf 3391829)) (node (lf 88521357631641) (lf 105015911309471) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 10268778631) (lf 16107044899) (lf 10268778631) (lf 10268778631)) (lf 1044931881915957412) (lf 7449747535) (lf 14093889002893577404510)) (node (node (lf 99516339658901) (lf 17046683715) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849681) (lf 16846119067) (lf 3424553)) (node (lf 10805813403) (lf 1532059) (lf 57731139018789) (lf 3375457)) (node (lf 106113677861009) (lf 11806492703664705568800) (lf 140203907735727) (lf 86871619387416)))) (node (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 55528894308389) (lf 15369543813) (lf 1085497268139327664)) (node (node (lf 9961593105863934074886) (lf 105565196386356) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1417381) (lf 16174948559) (lf 3260675)) (node (node (lf 84023517546404981246148614) (lf 16107044971) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12148170899) (lf 69825498701915) (lf 3473719)) (node (lf 122606218076311) (lf 1135009372759752860) (lf 7047258153) (lf 3178861))) (node (node (node (lf 1543577607) (lf 100066161770526) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 1044953874094915720) (lf 1126035161941164210)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (lf 11879702671) (lf 1531287651155116100) (lf 3424531)) (node (lf 84628054252196339615170568) (lf 34638441930775) (lf 140202833862815) (lf 3260741)) (node (lf 53328528793617) (lf 96111964126363120197550110) (lf 876643) (lf 3252619))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 57727112241189) (lf 6241755205) (lf 8255135803)) (node (node (lf 29138736029701) (lf 704579) (lf 29138736029701) (lf 29138736029701)) (lf 62125695672361) (lf 53332287348761) (lf 3440925)) (node (lf 10404369013426366930962) (lf 31339772813337) (lf 106390194929469984315408416) (lf 3539285)) (node (lf 88521357598865) (lf 140200551833775) (lf 9298240007368015970476) (lf 98965710602256))) (node (node (node (lf 10268778629) (lf 17046683683) (lf 10268778629) (lf 10268778629)) (lf 385069) (lf 14027448519) (lf 14093884496544365527102)) (node (node (lf 810731505810817156) (lf 876630) (lf 810731505810817156) (lf 810731505810817156)) (lf 106114751766673) (lf 6241869853) (lf 3162411)) (node (lf 88521223348365) (lf 12953542837) (lf 107598678076773038304034852) (lf 3490145)) (node (lf 8264866511433774596240) (lf 12953575601) (lf 1144045712696787118) (lf 98966247473176)))) (node (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (lf 55528894275589) (lf 5839052807) (lf 1007715)) (node (node (lf 113811198828687) (lf 123157382692916) (lf 113811198828687) (lf 113811198828687)) (lf 1433647) (lf 132505178595473) (lf 3416479)) (node (node (lf 100615985504407) (lf 17046683755) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 69825498701903) (lf 3211583)) (node (lf 8191075032088930599054) (lf 69823350956091) (lf 16175145189) (lf 3285391))) (node (node (node (lf 2617368583) (lf 123155906297886) (lf 2617368583) (lf 2617368583)) (lf 2751782919) (lf 745551) (lf 2089207)) (node (node (lf 14161191059) (lf 16912924726) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 1531287651154952212) (lf 3375385)) (node (lf 119307817394327) (lf 11437260579666835947542) (lf 1008928926708908190) (lf 3195211)) (node (lf 53328528777241) (lf 106115691405471) (lf 1925347) (lf 3416479))) (node (node (node (lf 22541129293831) (lf 1335363) (lf 22541129293831) (lf 22541129293831)) (lf 57727112224777) (lf 15906513101) (lf 17114816731)) (node (node (lf 1946329093) (lf 15301640259) (lf 1946329093) (lf 1946329093)) (lf 62126769446953) (lf 15101272217) (lf 3522847)) (node (lf 981886983952629915) (lf 35737953542185) (lf 1013431976714764448) (lf 3473751)) (node (lf 123705863954577) (lf 9371810785588751548590) (lf 7584211023) (lf 9664380944))) (node (node (node (lf 11342651529) (lf 105564391079976) (lf 11342651529) (lf 11342651529)) (lf 1532077) (lf 16040714439) (lf 1148555360443547838)) (node (node (lf 30238247673875) (lf 17046683734) (lf 30238247673875) (lf 30238247673875)) (lf 132503030800529) (lf 6241755165) (lf 3326251)) (node (lf 14832345237) (lf 16980074653) (lf 1062977070777794724) (lf 3391845)) (node (lf 303139) (lf 581699) (lf 62129856913457) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a60d783a307dd 0x24ae20e8519098d 0x24b603680730029 0xd1e1a3862d069d) (w 0x1b0c1a7c7b90ee5 0x24be18a834a8ee7 0xf061e083cb0511 0x24c603780770029)) (q (w 0x1e94499c7bf0efd 0x1a9c3ac84c8926b 0xca249bc1390d7e 0x24e6184863d01b6) (w 0x1c4249dc7c30eb1 0xcfc35f893d8f86 0x24fe06d8309026a 0x9ec1d882370679))) (q (q (w 0x1a5437086f90442 0xc34686930d1e 0x43426a81348dc3 0x1a1c2ee86709283) (w 0x251649d86be9287 0x188419f49478996 0x1f1c38c86731293 0x1d743b086a10d46)) (q (w 0x14d429884508d43 0x444184833e9297 0x3a40788014929b 0x25463e187c0929f) (w 0x254e08c811d0029 0x132a4aac1110999 0x44429589578d42 0x256e33388a892b3)))) (q (q (q (w 0x192c4aec6270ccd 0x234c0f0884892bf 0x76c0a449619212 0x25961c288d492c7) (w 0xefe1df83c90511 0x16221e4c1d90291 0x136c40149678ace 0x1efc36a496989c2)) (q (w 0x25ae2d8864e8dab 0x1f0c3a6496d90f6 0x1b5a4b8c75912df 0xc940b687090f72) (w 0x25d63df872692e7 0x193c31f85ab1249 0x76441f49778c96 0x1f0c3b7497983e6))) (q (q (w 0x15544bec7c112f7 0x26064b884bc92ff 0x1ebe35387af0c49 0x221a384c7b90e11) (w 0x1eac3af498392d6 0x1c124c3c78f130b 0xf641a34989927a 0x26364b588329317)) (q (w 0x263e32183d90695 0x1dc44c8c7bf0e9d 0x26562d288049327 0x131c4bdc97b0eb1) (w 0x26663538704932f 0x1cb43bbc7790eed 0x1c1a4cec5551337 0xc941f5897592ea))))) (q (q (q (q (w 0x23544c788ac933f 0x1b5c3dc87509343 0xa223a8c16d097e 0x81c1118229121e) (w 0x26961d286729347 0x20424d3c7c30e49 0x1af408a49a983ca 0x26ae49e8724822b)) (q (w 0xcba4d6c1cf0339 0xfac30e87290e12 0x16ac3274709933e 0x26be1788288933f) (w 0xcf24d8c63f0c91 0xcf2154c2ad0552 0x12a42b142ad8e22 0xc2c33783ba8e23))) (q (q (w 0x187419243bb8c42 0x18fc47f4325865e 0x26ce3e187a2865f 0x16c44dac6410c99) (w 0x1b6635186d8936f 0x110437e876d0e89 0x190432549b984f6 0x26f62d8864c9377)) (q (w 0x26fe0ec83cd07f1 0x1bfe13d869d0dfd 0x15d24e0c6430695 0x73c41949c38c46) (w 0x10dc22e8438938b 0x271e3df870688bb 0x27263aa87790e19 0x273625e89cb8656)))) (q (q (q (w 0x273e31e830906a6 0x27463c187ab0ea5 0x155a4e9c575097a 0x91c1a349d59326) (w 0xf461e8828893af 0xfd24ecc9a70f81 0x18fc32349db92ea 0x1d563bc875493bb)) (q (w 0x225a4e6c63d1399 0x9d24efc89f03e6 0x79446449e185fa 0x82413849e383ce) (w 0x1f0c3c449e5840e 0x27a6329867293cf 0x9ea4f5c6430699 0x18fc32549ed8dfa))) (q (q (w 0x26ce4d987c093df 0x17da4f8c4eb0abd 0x1184228447f88fe 0x15842b1847d09d2) (w 0xbc4111827493e7 0x173c17a86168447 0x23644a9883c85e3 0xbf413949f590c6)) (q (w 0x26ac1f749f78b5e 0xb7c4ed832493f3 0x1ec0a149db842e 0x27f604580a693f7) (w 0xcf24ffc07b0291 0x27e419e4a01874a 0x1efc37649f9874a 0x98c502c7071407)))))) (q (q (q (q (q (w 0x85c16f859b064e 0x2826076814a940f 0x282e37787b90e51 0x131a506c4ed0a79) (w 0xcf438c86a30ec2 0x1d72351c3a50a36 0x283e3e3875d8f72 0x18844d28a11898e)) (q (w 0x19ea351c51b0d46 0x1ee438a4a138cb2 0x19cc19e87158f8e 0xebc1da827a942b) (w 0xed63db8692875f 0xa2250bc0030df2 0x1ee43774a19871a 0x28661be8a189437))) (q (q (w 0x110400183b50e81 0x28761848326876b 0xcca50fc7b70e81 0x146c2634a21862a) (w 0x2896184833c9447 0xe441444a2786a6 0x85c2ba4a2986fe 0x1a6e34e869a9457)) (q (w 0xccc1e782970511 0x153234ec315125e 0x1de43b04a2d8eee 0x98a518c719145f) (w 0x28d62cd8a33842e 0x289a51bc3190511 0x38425d4a39874a 0x1a8a51dc63d09f6)))) (q (q (q (w 0x83c19546a38d12 0x15444cd83ee947b 0x265e4cb8550947f 0xfba4c9c9930aa1) (w 0x290e1948a4192ea 0x2532522c97b0aa1 0x19841444a4786ae 0x292651883408cc3)) (q (w 0xefa364c6a50d91 0x292e0e983f9070e 0x2062526c4910aa9 0x1a4c0014a4f81aa) (w 0x1a9c15646958d2a 0x1a9e4b88a22855b 0x280c3a74a518976 0x1d3e3a784ba9407))) (q (q (w 0x184c30a845f0bb1 0x294e03381388bb3 0xd3e2ab834f0ddd 0x1c6a377c6a50de9) (w 0x1c6e19e86f58d4a 0xcaa52ac35b1401 0x295e06d83570612 0x9ea387c6a50e1d)) (q (w 0x1be413d4a17942e 0x2966311833c8df3 0xa2252dc7410881 0x1eac3d44a5d86ee) (w 0x183c52fc7750f53 0x1efc3604a618aae 0x298e09d87078e0e 0x20aa532c2df1469))))) (q (q (q (q (w 0xd6c44a4a6781aa 0xd5c44b4a6986c2 0xcaa535ca69115a 0x24fa536c63d01b6) (w 0x293a537c1050766 0x31418e4a4f81b6 0xc762e9857a818b 0x2072538c1050685)) (q (w 0x19ca539c1cb037e 0x26443604a758c42 0x29e627c84b694ef 0x1a36347868d0005) (w 0x12ea347c69f0e9d 0x1d3e416869f89f6 0x1bc253dc93b0e09 0x29f636286f18f56))) (q (q (w 0x4344a089450999 0x29fe52484cc928b 0x1982540c70f14d9 0x29dc09a46618b82) (w 0x29dc25d4a838976 0x2a1e06a8a82950b 0x21f2544c1090271 0x21fa545c8ad06ca)) (q (w 0x2a2e545835b06ba 0x1b0a546c68f0e25 0x4d439486c38f72 0x2a461d18342951f) (w 0x291628d8a451445 0x1cbc25d86a50ead 0x2a4e32c867c8d4b 0x206a54ac3990685)))) (q (q (q (w 0x269c3ac4a9789f6 0x2a6606b813a934f 0x2a6e264897b0aa9 0x2a76442851b1125) (w 0x155a063c159018d 0xd644194a9f9336 0x13ec5284aa1906e 0x13ec4164aa38c7a)) (q (w 0x2a8e0708aa2954b 0x1baa553c4e10c99 0x275451d4aa98f86 0x138432749d589f6) (w 0x289e1d18a269557 0xfd2520ca41064d 0x28c42664aad85ba 0x582558c345155f))) (q (q (w 0x2ace0d281a30232 0x12ba52ec38114b9 0x135444e40c38186 0x26241944ab58fee) (w 0xfcc4d58342956f 0x2aee26d86469573 0x2af606a81bd1289 0xfd255fc6ef04c5)) (q (w 0x135455e4a8f951e 0x2b063e1877c957b 0x15ca561c11f0695 0x2512562c32b0c46) (w 0xe1445f494589aa 0x94c44a8a8b158f 0x192a564c35d06c6 0x2b363208acb89b6))))))) (q (q (q (q (q (q (w 0x187c33b4ac99592 0x30c31b4acf8b12 0x170422785bf11ca 0x4400681268187) (w 0xfe41758a5c801b 0x239606a881a8023 0x26e2568c5dd0cdd 0x1832569c15102a6)) (q (w 0x1ee43e349b39366 0x1c002812695ab 0xae4149830495af 0x2aa43ac4ad987f2) (w 0x132c4b884ba95b7 0xe1448e8a5c92e3 0xde41c3828895bb 0x2b7e29b867e870f))) (q (q (w 0x20e2542ca850265 0x169446549a19342 0x2b8e2d2864c95c3 0x1922572c9870999) (w 0x2ba63208ae78b56 0x268607d81071341 0x2bae2f385e91371 0x1e3430387b90f4d)) (q (w 0x137c32547a78b16 0x2bbe56487fb15db 0x3c40a580290665 0x254e0ed895315e3) (w 0xd12579c75f099d 0x1f1c38b86770c42 0x1e343c787b90f56 0x162c2b38ae0868b)))) (q (q (q (w 0x16ac46885dd068a 0x20e41d98ae18a56 0x216c46280fb12a6 0x2b8257ac59309be) (w 0x2b862c983b30222 0x258c0a2806f129d 0x2bd4570883903b6 0x22b411e8355112e)) (q (w 0x18fc32088d5118e 0x216c4628aef0c5a 0x2bbe56487fb09be 0x253a49ac9350c0d) (w 0x2bbc32740498092 0x2bbe56487fb09be 0xfe257bc3851019 0x29741df8af985da))) (q (q (w 0x163257dc1e10702 0x1d8431187790f22 0x2bf657b87f68ec3 0x2bfe32087f906aa) (w 0x2c06327864909be 0x2c0e1fc83c3070d 0x2c16325854312d1 0x1d8626687611561)) (q (w 0x2bca558c381077d 0x2c12579c1110a56 0x14ac1a24aff95fe 0x254c42483b3160f) (w 0x162c037814901f6 0x244c1998567129e 0x164c47685a50462 0x253e26f862d15e2))))) (q (q (q (q (w 0xe0443a85dd03e6 0x12842b14b09870a 0x252c5594b0b8a0e 0x7cc1df83f9056e) (w 0x4445834ab38512 0x2acc41a8b078766 0x2c2c2ea895b0a06 0x22a41c4838b06f6)) (q (w 0x169445085670b16 0x2c24429889b114a 0x189c0f984df0b26 0x162a4adc5dd0bf2) (w 0x54c2734345868a 0x7c0d6808889cf 0x1d340b58169097e 0x16ac491401f8da6))) (q (q (w 0x1b4e2d5891882d7 0x229a0b5c38502d5 0x256c0b5c16b0b56 0x23f2584c23d04a6) (w 0x2c3e44e8b0d870a 0x27442b84b099612 0x22ac1c2892693a3 0x2c041aa8b091623)) (q (w 0x2c2631f8ac915fe 0x1d04220815302d1 0xc0d686930f6e 0x24c403d80b30fb2) (w 0x102c206840f0866 0x20dc40d80e1097e 0x158c4a584f30a16 0x182444a84890ac2)))) (q (q (q (w 0x1e9436b8ac70ea6 0x1e0c3df87b90f56 0x215c458877f0f02 0x22dc45c88551176) (w 0x2c2c46088bd0bba 0x85c2b3857303e6 0x1a4e45b8385112a 0x19dc19689990f81)) (q (w 0x9ec1d786550616 0x1d943e1801e875f 0x1104329815309ce 0x1eec3b686af0e8a) (w 0x14ac1d786f70dfa 0x140c55980e1106e 0xa244af829f09e6 0xe2c1bd85d51036))) (q (q (w 0x18fc46084df0712 0x22ec42b88b11166 0x7e32088b910aa 0x177434985c50b8e) (w 0x7cc58588c1117a 0xe1444a821709be 0x18ec32088b70c7e 0x22dc45f8385112a)) (q (w 0x107420f85a50b56 0xffc20d8b091166 0x2b2457f8b010b26 0xe1444a43af8c82) (w 0x18ec349c8bf09cf 0x1bf656a878c8d5f 0x7c281846908a1 0x170c2e285c712be)))))) (q (q (q (q (q (w 0x1e243e1877d0ae6 0x22f42ee8b0b0b12 0x1a4c10b88bf0b56 0x164c2b585670d5e) (w 0x2bfc0f984df1602 0x230457783af1592 0x22bc45d88b10c7e 0x25bc3e0401f8c82)) (q (w 0x1abe2d288b68d27 0x19045648b01003e 0x256c47e401f95de 0x1d9626f895f0e83) (w 0xf240a280490349 0x2bcc42489531562 0x22a443a891d11da 0x2272024c1f311fa))) (q (q (w 0x1564024838512b6 0x1eac31684df0eca 0x122430485c30f1e 0x163c3c487c30f46) (w 0x20d2024c5930bba 0xe1444d88a51296 0x163c3c787ab15e6 0x22722acc5930bba)) (q (w 0x1d042838559070a 0x137c02485610ac6 0x2be4144404983e6 0x20d41c4837b077e) (w 0x16343c787ab15e6 0x229c2cf88a10ace 0xe1442988a5113a 0x1eac3c745598b26)))) (q (q (q (w 0x159c579858d0c13 0x167c57d89131092 0x22a44918875123a 0x2c44024855911fa) (w 0xd5431f81f30b26 0x94c1d7801f047a 0x2bbc5648aff1602 0x1265548788803f)) (q (w 0x105400284250865 0x144407c8443088a 0x52c27480bb02fe 0x1ec2b085630292) (w 0x1dc50443af8956 0x23041aa88aa882b 0x24c04a8a16888b 0x61c0c58151029e))) (q (q (w 0x7c3254093835a 0x2bbc5648aff09be 0x2563d58782803f 0x9e0a480270289) (w 0x5240a280e91259 0xacc1fc415183e2 0xe0452e83bf0a23 0xbac04d82c68ab3)) (q (w 0xe0452e8559077e 0x156650784ca858f 0x1d0632183c70691 0xcca3accac10eb1) (w 0x1a6c00146358c6a 0x5b40418ad28d37 0xd223b2c1ad02d2 0x7a3bfc3c30a22))))) (q (q (q (q (w 0x137c4dd478187d2 0x22f408888468f07 0xc7c2fc816a8f13 0x248c2ee894e82d7) (w 0xf0447e892702d6 0x22fc48e864f0c96 0x94c1fc83850702 0x1e0412c82c903e6)) (q (w 0xf8a0b5c4df0f06 0xf5c1e843e386d6 0x8b6116833287a3 0x19f43c0c2bf0691) (w 0x190c32c83d70f83 0x24bc15d834c925b 0x276433a494b862a 0x1a1c2ee83f1129f))) (q (q (w 0x25be2b3858a92b7 0xf8e497894b07c5 0x2bd24ccc2970665 0x231c46a88ad04b2) (w 0x140954259803e 0x16941184007800e 0x256a095c3331332 0x16ac45e8a0985be)) (q (w 0x4ac077881b035e 0x2a8429583ab000e 0x22c445988c112a6 0x5ac129825906b2) (w 0x190431f862d0c9e 0x16ac468412b8c96 0x7c0a887db05c2 0x4ac327816b118a)))) (q (q (q (w 0xeac4ad88bc82d7 0x8c4550859f0a56 0x26640d481db0052 0x9660a281470666) (w 0x254e29583ab12b5 0x254c550893112c5 0x206c0e085ab117a 0xb7412c80ef01d2)) (q (w 0x22cc46081510fb2 0x4ac0b583591162 0x192c316863f0c82 0xd1a095c2530c9e) (w 0x19d40a8c2350732 0xb7c16e87e682d7 0x1cbe398872e84b3 0xf8e4a5869d07c5))) (q (q (w 0x202a095c4df0255 0x24ba34ec7cf05c2 0x2862498c3c70c86 0x132a507c315125a) (w 0x248a3c7c78f130a 0x29a4c2c7e905c2 0x1fea026c04d00a6 0xefc1fc4aa19516)) (q (w 0xd745634aa983c2 0x94c5668aa115ee 0x1541a44ab18256 0x2b060d789529567) (w 0xd643fc86411609 0x4ae55883650256 0x1e32558c6fd0ce9 0xe1443a478d8f72)))))))) (q (q (q (q (q (q (q (w 0x2b4e0958ac790b6 0x2b563f9878310ad 0x4ac569836506b2 0x2b4e289855e8257) (w 0x2bbe1c4837b0511 0xe5e13e8283072d 0x2bd657782b91525 0x1b7a57bc2e111a1)) (q (w 0xb0457746df8e62 0x1ec25583af015e 0x22941d7c4df07f2 0xb843eb88970592) (w 0x150c4ef899f114e 0x22541ac801f09be 0x267a57dc12b0f06 0x22ec1d74aff89be))) (q (q (w 0x1f6445681f30592 0x7c57f88bd05c2 0xd543c1812b06be 0x136c4cf43af95f6) (w 0x1fda57fc8a715f7 0x2b2609583af1592 0x7c0fa8afb0d39 0x2b241b1835f0ff6)) (q (w 0x2bbc40641f5875e 0x20240fa83f90786 0xd543fc801f0592 0xebc1b1835f0ff6) (w 0xd5456a401f9592 0x4ac00f885306c6 0x4ae20d8432803f 0x10442208a1f0e69)))) (q (q (q (w 0xc5408f898e83eb 0x212408888be875f 0xa241e9867e8d3b 0x189c34143d38cc2) (w 0x82412646818d02 0x17de2de85f6849b 0x17d2202c4050849 0x10242b444258b7a)) (q (w 0x101e20384ae8813 0x94220cc4030831 0x82412742518412 0x12be2dd85d4849f) (w 0x8c22b4c5bb0bad 0x81c1174231840e 0x8ce1038232845f 0x24ba23fc5bd08fd))) (q (q (w 0xdcc06245d58c82 0x175e3208648818b 0x9122e4c5b30b91 0x80c18942458402) (w 0x10461fe84108627 0x17aa210c3ff0841 0x7fc11045eb8b6a 0x17d61ab89388443)) (q (w 0x288a341c63d14ad 0x1904561473589a6 0x24e61af8a64925f 0x25b250fc1111521) (w 0x100c4f9496d89c2 0x29462698a5093e7 0x268252bc35714dd 0x134c4ea49a1821a))))) (q (q (q (q (w 0x24fe1ab893e93ab 0x281a4edc35f13b5 0x16d45754a0786be 0xb1e0ee82c694cb) (w 0x1b821ddc3090775 0x1a6400146e183fe 0x1a4634880028d33 0x2e2001c6970005)) (q (w 0x1adc05c46978d6a 0x1ad637b827a8173 0xac213dc6fb04f5 0x1c0c18942b18e02) (w 0xda638e83688627 0x110235bc73d0881 0x1d0c22046f78e7e 0x1c063a284408df7))) (q (q (w 0x1892220c7470881 0x1ecc31247038f62 0x18963da86248e3b 0x1a5a36ec7c30db9) (w 0x1efc1b446978f86 0x1c0e3df870286d3 0x2e2158c7ab0561 0x1ee438e40b98f72)) (q (w 0x1b1e3bc86c68e3b 0x1ad236dc7310db5 0x1eec35b46b58f76 0x1a463de86908d6f) (w 0x1b8a37bc7bd0ded 0x1e7c3ca46e38f6e 0x1cde3cf87368e63 0x9ea001c79f0005)))) (q (q (q (w 0x1e7c37d427b8f3e 0x1aee3b686ba8df7 0x1ce2367c76d0d9d 0x1db434c47398eda) (w 0x1c063b687008d33 0x1ba2368c7230da1 0x1c8c35646e98e46 0x100e20180148d5b)) (q (w 0x52391c85d0029 0x220c00a43fb87f6 0x1cfe47080148e7b 0x523a1c8c50029) (w 0x23c400a474591da 0x1db647480148e8f 0x523bcc8d90029 0x1ffc00a47959162))) (q (q (w 0x1eae46e80148f3f 0x114200ac89b0029 0x2422840138026 0x3e00784508013) (w 0x312204c20d0811 0x7f439140c58416 0xfee42f83fa88a3 0x1cfa391c84f0e79)) (q (w 0x216c3a1473d90d2 0x1d0e43a87448e7f 0x1db23a2c8790e8d 0x218c3bc474790e2) (w 0x1de642b87948edb 0x1eaa3cac7f30f3d 0x214c00a479f90ce 0x1eae2698aa2802b)))))) (q (q (q (q (q (w 0x2bd23d8c63b140d 0x85c56247b387ee 0x1ede4d583ea8f6b 0xc9a3dcc3a3129a) (w 0x285a3ddc2171386 0x8543dec30d0616 0x8c23dfc3250652 0x1f0e19989990052)) (q (w 0x18ec4e389330f75 0xe8c088833e8f77 0x217637a833e8fff 0x5ae2ee816b12dd) (w 0xcca441c29d095d 0x270244dc229062e 0xb0c1ee48b187a2 0xf7632c8a130cfe))) (q (q (w 0x2302462c5dd114d 0x199a46cc3ab0746 0x2043a848839106 0x1a5a3a8c639081e) (w 0x1ee234bc30d029e 0x2adc4a647b986a6 0xe8c1a9830911bb 0x23a61e583f891c3)) (q (w 0x29a476caef0f66 0x12e2478c2b50582 0xfd24d5c13b14ee 0x13ec06a89c18d4a) (w 0x29cc410868b05be 0x18e41c2838f118e 0x264425e49c391fa 0x8e411f8a16940f)))) (q (q (q (w 0x2a4632c867e94df 0xa22551c5db0c0d 0x1a52561c2f705d6 0x8f42c54ac581fe) (w 0x27a2564c5670bba 0x123c22049e98a2e 0x8f44b74ad58916 0x16cc2da860695d7)) (q (w 0x8040ff826295eb 0x2c1636487ac9603 0x1a6a584c5470975 0x1542588c06500c2) (w 0x13d428b89e912fa 0x17142f184409627 0xcfa58ac60f0c1a 0x1bfc34d830f01fe))) (q (q (w 0x864109823b046e 0xcfa58bc26904ce 0x2c6e07f8b198622 0x2c4658d8b11162d) (w 0x12da58bc3c50695 0x145c2a84b1d89ea 0xf3441b4b1f89ea 0xf1c4254b219182)) (q (w 0x4d2590cb21078a 0x1dc207ec0cb01fa 0x2c962a88b238d1e 0x2c52593c1051505) (w 0x2c5658889e915aa 0x2ca63ed81d11039 0x19d2595c23d0b19 0x1cfa596c3b30a42))))) (q (q (q (q (w 0x2cbe004800f0026 0xd02598c6210679 0x3c3a24b338476 0x2c259ac9210012) (w 0x12ea03ac08b00ea 0x17742c4408b89e6 0x123c2ab4b378ace 0x18408181389673)) (q (w 0x4260848ac48207 0x19c2562c6df030d 0x12da59dc2a3054a 0x1e5c2e44b3d87fa) (w 0xcf235bc5b30d6e 0xa3c2e44b3f875a 0x2cfe1878b3e9683 0x15ca5a1c3d91521))) (q (q (w 0x1142c64b458b6e 0xa94150896e968f 0x19406c813a9693 0x2d3623a85889697) (w 0xe0c4164b4f88e2 0x10c5a34b51870a 0x10fc21e8492968f 0x5b422a8088887b)) (q (w 0x115c22d85768113 0x296c0658694887f 0x2d0437f879a88ab 0x16d433745778b66) (w 0xe144664b538b72 0x116c2b84b559236 0x2d661c2885896af 0x19ba5adc5c30ccd)))) (q (q (q (w 0x2d7628f855508de 0x100a5a2c5b31689 0x1845444b5f806a 0x2d8601082649513) (w 0x1cf25b1c0cb0975 0x1cf60048013001e 0x2d9610c806504d1 0x9a25b3c6f104cd)) (q (w 0x2dae09d8b6994fa 0x2db61c2887515b9 0x2cba5afc20716bd 0xc043ec4b2f919e) (w 0x19543384b6f917a 0x17b62f68a1296e3 0x127e04e849f0159 0x2dce16582d313d9))) (q (q (w 0x23f45bac38f1041 0x3c3b64b7789f6 0x2de647c80130012 0x282e1f98a0b04cd) (w 0x19ca5bdc6f50685 0x2df64dc839f0caa 0x2dfe361872907dd 0xfca5c0c9510ce9)) (q (w 0x1cbc1f7494f929e 0x18e425d8b838eae 0x2ac45754b8581aa 0xcfc31089a4970f) (w 0x99a5c4c93d12a2 0x11cc2c64b8b8092 0x8f42b3859715d6 0x2e3e39d8420971b))))))) (q (q (q (q (q (q (w 0x40c07e8b4b0d29 0x40e0078b5e81fb 0x1c025afc6f50f25 0x296a5c8c51f0a2e) (w 0x1baa28bc51f0a2e 0x4c59a42ad855a 0x2e043b74b359242 0x2e4e3e686749703)) (q (w 0xfcc4cdc99b0aa1 0x99c53e8138972b 0x2e5e39783f494fb 0xb1c00882c314b9) (w 0xbb414442c783ba 0x19ec49042ed85f2 0x153a17cc5bd0b82 0xb1c3f14b998ee2))) (q (q (w 0x3c3a34b9b921e 0xcfa3a3c9190026 0x10da5cec725127a 0x2e2222ec45d0832) (w 0x16fc2044b89874a 0x10e40158430973f 0x2e8620c84308057 0xe945c4872507e5)) (q (w 0x2bde16e8af69713 0x282a5d1c93d0685 0x3543474ba5847a 0x2ea63458922974f) (w 0xb0c2124bab91a6 0x2ebe3bb8550975b 0x206a5d8c5db12dd 0x2ed627d8bb3871e)))) (q (q (q (w 0x29e25dbcb5f0685 0x25f43374a799322 0xf6c33e497d8aa2 0x20f450c8bb98bde) (w 0x14841d5894e9777 0x2efe3c68728977b 0x23d42d589c311f5 0x2f0626c88b30bae)) (q (w 0x28625bac4fb16e9 0x12b430a8bc38bde 0x23e416482dd0fbe 0x144c5ca4bc590c6) (w 0x2f0c5498a130732 0x218c47c863f178a 0xe3c5c28820972b 0x2e5447f83a511ea))) (q (q (w 0x72c5e088fd16ea 0x2eea5bac4d9118e 0xe3c41080d5164e 0x1964268863916ee) (w 0x1a2419788ff0c8e 0x23d443188f916ea 0x23f45e088c70396 0x191c26889c2964f)) (q (w 0x2c9c47d88f50c7e 0x286c3d48b149387 0x1ca4395893d12a2 0x23fc1d283f30e4a) (w 0x166c16f868b1386 0x235c4308b2711f6 0x231c0e588f511ee 0x2e5c3c949c39782))))) (q (q (q (q (w 0x2e3a58ac2df15d6 0x279c50d858d1622 0x1c943948061127a 0x2a4c1cc83f31416) (w 0x18fc58a85db0bbe 0x2c4611e856705be 0xe945648bbf07e5 0xb7c3458b1111fe)) (q (w 0x270c2c985ab11f6 0x231c0e58bc111fa 0x23d447b88d710c2 0x2d3c2aa49c3961a) (w 0x1e143aa84b6961b 0xe84120833c9623 0x4241218340962b 0x2c9e4f686f90d32))) (q (q (w 0x2c34237846b0b11 0x2d3e0b980ac961b 0x162a5bac2470691 0x14744424b778bb6) (w 0x2e3e08884ca970b 0xd1a5cac64110fa 0x2bec4474bbb81f6 0x1ec04880b0977f)) (q (w 0x7c457884ab1616 0x256c16482e30faa 0x18b426f8bbf071a 0xe3c320887d074a) (w 0x14d424a856092b7 0x157c2818890977f 0x10cc25080090a62 0x52c0198bbf080a)))) (q (q (q (w 0x46408e872300ee 0x2825e0c4df111a 0x14c40d0819f0582 0x2efc00940a18896) (w 0x2f0e38187c4833f 0x2840cf8b0b1121 0x1bc03d8723017a 0x2f0401381450292)) (q (w 0x5b2050c4dd111a 0x1b6c0498765010e 0x2e2043c1ad0dbe 0x1d9434d86d7029e) (w 0x12fc329840d0882 0x90c04387570c4a 0xecc07083450ea2 0x4442ee84690612))) (q (q (w 0x140c449854110fa 0x18fc320888509e6 0x2c2c257864b12be 0x213440b8397035a) (w 0x2bec447888b1102 0x159c2c9831f1066 0x193c2d288890c76 0x2242043c29f0a26)) (q (w 0xc1404380938716 0xfe41498afb0faa 0x18fc212867c8173 0xbac5778890833f) (w 0xfe4427888d0172 0x140c00480f88173 0x5240bf80bb072e 0x128421783050296)))))) (q (q (q (q (q (w 0x15842af84ab092a 0x193c1fc82930172 0xc7c57d84dd111a 0x5fe4dd887c8173) (w 0x137405c887f06a6 0x6bc4ad40b98142 0xe3c1c2881710fe 0x2214449852b1122)) (q (w 0x20cc26e864b0c7e 0x2e605c887b0142 0x27bc1f0828307c9 0x2e40bf83e9066a) (w 0x22420bfc4dd0142 0x14405141ad870a 0x242051c4850582 0xa54016846502fa))) (q (q (w 0x52405180a9015e 0x1ec2b085630296 0x1012016c4dd0956 0x26ec1f340a388fa) (w 0x5f626e836b13de 0x52c0a4800701f1 0x158421784950026 0x21ec4af80870a06)) (q (w 0x2c2c1c2838b095e 0x5f413e83c31122 0x193c2d2802d0faa 0x28405c817f10fe) (w 0xb626e888d15f6 0x21e03b80f10295 0x2212050c6431525 0xb8c4f7889312a6)))) (q (q (q (w 0x1f5443f8afb111e 0x76c0f881f31066 0xb626e802d0352 0x199a05cc4070c6d) (w 0x190c47640f98b96 0x5fe3e5867482fb 0x132a0f8c4df13dd 0xe5e2a8829592f6)) (q (w 0x16943c6896f1111 0x17742c986750f8e 0x2a4c2f78aee87c3 0xf9e4f78a9c87cb) (w 0x254426583370ce5 0x1a141f044659276 0xce419b85ab111e 0x205c07084fb12e2))) (q (q (w 0x224c448864f0716 0x21fc31e83e713de 0xb444384d306a6 0xf864dd887d110a) (w 0x183a049c093102d 0x134c44243e78922 0x21ec1c78890890b 0x192c31f88928daf)) (q (w 0x1b5a4adc68911db 0x134c1cb46d787c2 0x257e31f8885153a 0x46408e80730e45) (w 0x25ee0eb81450296 0x1b40eb811d0291 0x2f062ee867480db 0x192a5e2c3ab0a42))))) (q (q (q (q (w 0x15443b7893b172a 0x13ec44284d30a3a 0x221c36b8817038a 0x4643914b95805a) (w 0x3c40748722978f 0x2e54419806d12f6 0x25ee1f0887b0faa 0x22245cac5a50c9d)) (q (w 0x297c2ab4bc98c72 0x146c4bb4bcb8c1a 0x1dc42ab85510922 0x221426984bb1322) (w 0x2f360e284fb0192 0x257c3e180fb028d 0x193c325859f0c5a 0x224a5e7c1c509f6))) (q (q (w 0x1834325863f0bba 0x1dd43d482e30b26 0x2f023bac4910aae 0x21f44498a9d066e) (w 0x1934320863f12be 0x155c3b789510eea 0x2f3c4478491090a 0x221c0e284fb179a)) (q (w 0x21ec36b8817005a 0x256c5e4897b07c2 0x21fa016c02d110e 0x21ec0168485835a) (w 0x12c0a5402d87c2 0x18d42be43e1828a 0x1a3439984108c6b 0xccc4cc82308daf)))) (q (q (q (w 0x1dd61c588168e67 0x11cc2f286551371 0x254426386750ce6 0x138401645e59276) (w 0x256e1c2887a805b 0x21ea4afc6190ce5 0x1864232497b835a 0x28bc0bf44658ede)) (q (w 0x6e428e855482ff 0x2f361ea892e9793 0x19225e7c6891489 0xb0c3c04bd18b3e) (w 0x24ec26588848f03 0x72c26c85510ede 0x223450c894b01f6 0x2a2c320884f1122))) (q (q (w 0x1fd41b0887b07d2 0xe3c40b84fb005a 0xb43fa836110f6 0x2acc2ea4bd39122) (w 0x1552559c3150c82 0x283c4484295852a 0x21ec5e986891126 0x22341f483611516)) (q (w 0x2f4e01687f5109e 0x2a4449684830849 0x190c1e38a9307ca 0x24405581f697ab) (w 0x10ac1c4838b0f66 0x14fc028804b088e 0x12e0c9812715ae 0xd1c028c2bf0849))))))))) (q (q (q (q (q (q (q (q (w 0xf945ea831b0096 0x192c54884830c92 0x190c4488a9302fa 0xb4427888d078e) (w 0x12e5e9887f0a86 0x12c43e835712f5 0x2f4c43f802d0fea 0x24602a824e8097)) (q (w 0x7de1bc8ac31495 0x6fc41987d5102e 0x1fd21bcc1b50392 0x132a215c02d09b2) (w 0x221443e87b3821a 0x1694324497b8c82 0xb43fa897b17ab 0xb44bd87f497af))) (q (q (w 0x5ac447497b9276 0x3ec086887d0b56 0x164c01687f50996 0x2224442804b1126) (w 0x25444bd864917ae 0x15443b7893b13ce 0x21fc27d809282d7 0x1622049c16b17a6)) (q (w 0x2f420b5c4c9130e 0x21ea264c5cb12ba 0x190443e838506ae 0x25ee4c3858c92bb) (w 0x224c3428ae7111d 0x22444ae80930096 0x2f4c43f802d0fea 0xb43fa842b06f2)))) (q (q (q (w 0x2f4c43f888d109e 0x1a0415c83868097 0x12a049ca4b079a 0x18fc5484379970a) (w 0x19fc3c086608857 0xd22330c3d10d02 0x20cc1ec8ab3049e 0x2234330827d06f2)) (q (w 0xc540258513109e 0x21fc320836110f6 0x2a7401687f51516 0x2a7402543798096) (w 0xf3454888908cc3 0x144c442851d1066 0x198431f83790096 0xde649d84cc8097))) (q (q (w 0x12f2330c6fd0ce1 0x2b3443e478193a2 0x1fd40d6887b06ae 0x6b60258887005a) (w 0x2a2c0258acd110d 0xb601687f5035a 0x12e2b385950ae5 0x65e0c981970305)) (q (w 0x12ea0d6c4a90ac1 0x434266495d89ca 0x2e160f9855e93a3 0x4d25e9c5f51131) (w 0x72c09a4bd781a6 0x164c3244bd986b6 0x36c31e84bc97b7 0x136c0d4855e97bb))))) (q (q (q (q (w 0x13ac26d855e97bf 0xe3c4754be189da 0x20ec1d1893f1132 0x251406a881f02b6) (w 0x2f7c08683ff09aa 0x2f8e1ad84ed09d6 0xd745f2c96b1101 0x207c06a894517cf)) (q (w 0x2f845f188c303da 0x13b41ff84db17be 0x16c43244bdf89d6 0x35427d84b897c3) (w 0x207c1c78bd297c7 0x1c3c4c88be311d6 0x2f4e4e887630eb6 0xffc5ef88db09ae))) (q (q (w 0x220a5efc8d707fa 0x138432385ab0b4a 0x23ac27584ef088e 0x2f7e4578bdf0ffa) (w 0x27425f4c1db0abd 0x2fa25f5c3ff09aa 0x2fac3fe8be989be 0x2fb61ff873511b6)) (q (w 0x1a2427d81c50aa1 0x25025f7c4d30a36 0x1ff41ad81bd01aa 0x1dbc5f788db17d2) (w 0x2fb43b1893b0d92 0x13ac276815b103e 0x1ff426f855e97db 0x6a40dc81b311b6)))) (q (q (q (w 0x133c3b186df030e 0x2fb441d81110a56 0x13ac276814d07fe 0xe1444c4bed874a) (w 0x12f4475863d17e3 0x2fce46183fd01aa 0xecc52383831131 0x2fcc40f815b1076)) (q (w 0x1d8c3ad86f51322 0x291e46184d517d6 0x207a5c2c4df1709 0xe141c588990f56) (w 0x1ff45c288db11d6 0x23bc5f688c3148e 0xffc46b8bdf0c7e 0x291e27584ed115e))) (q (q (w 0x288a5c2c9c90651 0x6c41cb4bdf9276 0x2fce0888bed8a3a 0x28a24aac3ff12a9) (w 0x2fd6471885f0136 0xffc2678ac50ec5 0x4c00483fa958b 0x2fe6070832897ef)) (q (w 0x2caa5fdc299045d 0x2e825fec40107fe 0x21743b14ba18056 0x2ffe1b7816090bb) (w 0x12da0c6c18d0295 0xd4c1d283fd1706 0x134c46b4b838c7a 0x24ec39a4b839706)))))) (q (q (q (q (q (w 0x134425b88d70e9a 0x50a600c3fd07fe 0x3b40398c01031a 0x73441d87fd0fba) (w 0x2e0c0d481b90396 0x230c1c788990c7a 0xff451540ed97fe 0x2afc3c3418d8802)) (q (w 0x2afe270864a9457 0xe3c44c4b838c7e 0x36c4a288d69803 0xd6c0e5838f1132) (w 0x3b44778b830ffa 0x3b65ff88c307fe 0x1d5c601c70f0be9 0xff431e84b7180b))) (q (q (w 0x2e0c3fe84d91802 0x230c076868911de 0x301425e40ed97fe 0x18f41fe84d901b6) (w 0x301e39a88d69803 0x18fc604c6591771 0x1a2434588ef11ce 0x1cd44d383ee9817)) (q (w 0x174400449a7874a 0x18dc54985f30812 0x18fc32c83db0cce 0x101c60589a711de) (w 0xd4c47183ff11ae 0x24ec603440989e6 0xffc1d283ed0e4a 0x23bc31f8a92934f)))) (q (q (q (w 0x29c16482b9134e 0x1f740398bf511e2 0x58c20481cd0a96 0xdbc514817302de) (w 0x22641a98c010ffa 0x217c5ff80ed071e 0x291c46183fb11c6 0xf6c56f40a7915e)) (q (w 0x235a076c63f0cb2 0x17d4382893b17d6 0x14d458580088813 0x10243fe84df17d2) (w 0x754285838f1132 0x238c1b7816302c2 0x291c45780a711b6 0xe3c0b040a787f6))) (q (q (w 0x291c05380c506e6 0x29e5238bff0716 0x27721b9c1d713f5 0x3544a243fb8b56) (w 0x1ebc38283288813 0x4141ab833e90bf 0x13840a248f18612 0xdbc1c5815f03b2)) (q (w 0x13ec1ff8bce934f 0x236c21588ef09a6 0x6a40ed8191031e 0x30405e84e1028a) (w 0x6464618159103e 0x144c28e855f11b5 0x28bc4aa84cf09a2 0xc241a987ff0e32))))) (q (q (q (q (w 0xe3c0b781751132 0x64441d815f0222 0x235c461836f07fe 0x57e06080bd134e) (w 0x1c9c4c884d917c5 0xe3c55e881e82df 0x1d8c38785f51132 0x5d61ad83ff17d6)) (q (w 0x18f44c0419191ae 0x34c1fe8beb09aa 0xe1440f889911ae 0x1ff40c888c30716) (w 0x291c45780a702be 0x57e0f28144814f 0x193a0c8c2dd07e5 0x1bf42c4436f89be))) (q (q (w 0x10041ff85dd1286 0xecc2958ac48dfb 0xffc08684ce92ab 0x23c61d988f09303) (w 0x1582053c0a711d5 0x166437e49a783be 0x27ee28588ea8dfb 0x7b456283a31185)) (q (w 0x157a0f6c1110352 0xff45ee4a4783aa 0x2b1626d88da957b 0x13b423c84a7001d) (w 0x67a253c55f0ac6 0x1504141837506e2 0x129c276847902c6 0x58e005855f0ac6)))) (q (q (q (w 0x144c27681ed02b9 0x19fa0cfc83b029a 0x7b631f867b175a 0x13bc0f6895511dd) (w 0x128424a84a9001e 0x58c0d4819f0aba 0x236c005814d11c6 0x235c41d8111158a)) (q (w 0x13ac4fd815c829b 0x53646d800b029a 0x1e4c0aec6f51401 0x177437e85910c42) (w 0xe9411e840107fe 0x67e4cf88e682c7 0x7c1c288c302c6 0x193a1b8c96b1102))) (q (q (w 0x13b44f84375958a 0x2efc585800f094f 0x58c44044eb83c2 0xdd42d585b111ce) (w 0x226427588c306a6 0x53447188eb06e2 0x22bc05388db158a 0xdd65df81ec86e3)) (q (w 0x10ac323818f0b56 0x23ac29b863f0cb2 0x2b140a6837111de 0x53645780a711b6) (w 0x63e1ff84d713a1 0x7b4126842300b5 0x10ac32c83db0332 0x131c511851311de))))))) (q (q (q (q (q (q (w 0x1ff408e806f07fe 0x22bc46b814d031e 0x1e4451784d3014e 0x16ac2d8888117fa) (w 0x235c475864f0b26 0x193a02dc14d115e 0x1d7c3048bfd0b26 0x4441ff851d099e)) (q (w 0x235c02d883b17ca 0x1ff202dc14d115e 0x16c26884e117a6 0x22bc46b83fd07fe) (w 0xbfc30a405b829a 0x53627089bc814f 0xfba0ccc3090e05 0x3c5fb43718366))) (q (q (w 0x140c278442391c6 0x13b60d48b0a89d7 0xfb2277cb850979 0x14c42114591874a) (w 0x141c47546fd8a6a 0x15024aac55d11c7 0x110c2b189bd83b6 0x238c4aa89ef088e)) (q (w 0x2604086885c93e3 0x2b164f788ee93f7 0x2eb60f089ef0a81 0x144c1d289fb11ad) (w 0x20ec1d189fa979f 0x2f3c477853711ae 0x27ee2898bad1186 0x110c4fd88e30ac5)))) (q (q (q (w 0x238e4f887fd088e 0x27ee27984d51679 0x1f744b580671101 0x102449b881f03d6) (w 0x6a408683ff09aa 0x1d6c4c889fb0ac6 0x235c4f887fd1302 0x2f9c28988e30c3a)) (q (w 0x22bc4aa89f10ffa 0x1f7629b89a683d7 0x20ec0f086fd0ac1 0x7c0b188c315e6) (w 0x182446b8be507fe 0xffc56285dd0b12 0x164c0f588af0802 0x2bec47341eb8c9e))) (q (q (w 0xa742b441eb83d6 0x15a624a84228803 0x15a202dc05b09e2 0x189c315805b0a06) (w 0x16e0f588eb0c96 0x1d8c37a823d0685 0x20ec08883b3099e 0x108c297853111de)) (q (w 0x16c289847911ae 0x7ac45783ff003e 0x136c0f584a117ca 0x16c45fe888080b7) (w 0x7ae2c988af0c12 0x58a0c6c63b0319 0x23bc1c288c306b2 0x1ff4270864b0c7e))))) (q (q (q (q (w 0x63444c88d7031e 0x2ff4475878b1266 0x16c42d2888111be 0x164c02d88db115e) (w 0x2fc20b1c1eb0ebe 0x230c0c6c8eb157a 0x26443e58675074a 0x63c26b875b145e)) (q (w 0x236c342851b115e 0x18fc47785dd00b6 0x1ff20f5c1630c92 0x58c0f584239556) (w 0x7ae16f860c82c7 0x6820b1c16311ad 0x279c2c641a18732 0x13c637a8b92899f))) (q (q (w 0x67a2b4c07f0f85 0x1a24350419f82c6 0x1ff2350c51b074a 0x23ac0cf84e102ea) (w 0x6320bac8d7115e 0x63c26b875b1322 0x235c02d88db115e 0x16ac21181751186)) (q (w 0x192202dc16311ce 0x83c2bf41638b5a 0x6362f8861282eb 0x15420c7c1c507dd) (w 0x2fec2bc419f8a3a 0x10ea211c6330afa 0x1bc0a446338952 0x26ec02d46fd8242)))) (q (q (q (w 0x13cc5ad483b89c2 0x190455f48af8ae2 0x13843208ae291c7 0x255603f8148926f) (w 0x17b22b4c569028d 0xf641a845ed8a66 0x1e413849818c86 0xac2318418934f)) (q (w 0x36c4a0402b8862 0xe6c05a8a1688c7 0x27c619e8b150682 0x26ba4fdc41d0e69) (w 0x6c44c949af85ca 0x110250bc4fb1476 0x225a562c45b09ca 0x35406d881d071e))) (q (q (w 0x29363428a4c95e7 0xa5c01ac035045d 0x18bc59ec57b0af2 0x20725c9c5cb0cce) (w 0x2f3e06a8bad871e 0x232c40e86390d3d 0x13441998229071e 0x2f4e31684db1192)) (q (w 0xcc413a82b304e1 0x17409943319432 0x2f4c1c7833114e6 0x1d8c3ad86c91322) (w 0x23545e7851b0996 0x191431f8a6b1542 0x1344467885b0c82 0x231c26d88c9025a)))))) (q (q (q (q (q (w 0x163415582448663 0xd4c3fc42ab8b12 0x38c34d458986c2 0x4c3ca4bcf81a2) (w 0x2f4e4048009001e 0x2f7624a84a1001d 0x1eca050c3d10141 0xdac14447b39276)) (q (w 0x1d1a5f1c667053a 0xca23a3c9190012 0x2ccc11047bd8f7a 0x1be434c86e30226) (w 0x121c21246e393da 0x18c43bf4487858a 0x1bc18b84509667 0x13840a580870f86))) (q (q (w 0xd04086886097cb 0xb7c58086eb127a 0x8042c985ab10de 0x13843f88be78406) (w 0x2fbc1c7881297d3 0x146c265893b0ede 0x1f1c3394beb89b2 0xe34439471d8e3a)) (q (w 0x252c41883cf0512 0x7f407d81070baa 0x21cc5f5864110d6 0xd241238a1897d7) (w 0x190418a886b03fa 0x2fd63208be097e3 0x19045fbc4d10c95 0x1144078822c97f7)))) (q (q (q (w 0x2ff618a81210236 0x1ca450d85991601 0x1fc40d9836507e6 0x21bc34382df17fa) (w 0x270a5ffc64117a2 0x2f925f5c36517d6 0x1f0c01780ab03f2 0xa5407884891442)) (q (w 0x48408d886108a2 0x1a242908beb0fe2 0x204c0d78acb10ca 0x21345fd8bff071e) (w 0x3ec418887717ea 0xb0415a83d710b2 0xc541e1894b07aa 0x7f450c83990c82))) (q (q (w 0x2fdc547402f90d6 0x1a1c16f836503f3 0xe144098859037a 0x213407d80c9071e) (w 0x19045e8886f17e2 0xbc2ea8bfd0fe2 0x21844a98830852b 0x114416f81bd0246)) (q (w 0xe3c11688591026 0xc545598295070a 0x2f444378bf1109a 0x17545fe87f10c82) (w 0x283c43b422d805e 0x8b643581fd045a 0x136c3f88beb10c9 0x283c43b884d09c2))))) (q (q (q (q (w 0x2fc443581fd045a 0x2164320864b005e 0x2dfc09a402f870a 0xa56572858c845b) (w 0x2aa160c3c316e9 0x21ca055c0af02ee 0x17742c5402f805e 0x14840d88b2482ef)) (q (w 0x19c09d445189f6 0x254e16f8b009063 0x21ba559c6090b15 0x162c2ee8ae58b56) (w 0x2dd62c982050402 0xd645bfc5b11099 0x1bd41c288591402 0x193c43b8b750f26))) (q (q (w 0x2154101820113de 0x193a5f2c4df005e 0x2f9c42c4beb89b6 0x1fc41ae8beb070a) (w 0x2f96017885517ca 0x2dfa5f3c10d0681 0xcc25bfcbeb17ca 0x1bd41a08a55070a)) (q (w 0x21dc28d84cb0ec6 0x1344430863f021a 0x8042d8896b0c92 0x219401788550406) (w 0x16c4555433196fe 0xcc619887f117cb 0x434524ca490995 0x146c27087f106ba)))) (q (q (q (w 0x134431f887710c2 0x80c100864f0c92 0x2dfc432802f10aa 0x2b925bfc331109a) (w 0x2c041c2885905be 0xcc442687170de2 0x192a572cb7f0b26 0x280443b863f17d2)) (q (w 0x2d645f4c2030402 0x2dfc198884d15ca 0x2d62572c02f10aa 0xbc42a8ae506b2) (w 0x162a017c331109a 0xd644a943319562 0x814100817692a7 0x29741e08af882ef))) (q (q (w 0xbc4394a5d8702 0x2ac60da819e805f 0x5de31f817710ed 0x80c100835717cd) (w 0x1a0c4c4802f10a2 0x2626017885103fe 0x2ce226ec4dd0e21 0x136c432471189f2)) (q (w 0xcb438687551476 0x80c1c5881301c2 0xbc428863d03fe 0x204e43986410c96) (w 0x80c572c70f064d 0xbc428835503fe 0x2a4c1e58aee95f3 0x162c0bb88770bb6)))))))) (q (q (q (q (q (q (q (w 0x213457c879316ea 0x164c2d5886f0b62 0x81443581fd0402 0x21cc01788510c7a) (w 0x21544c487f11556 0x271c19341fd9026 0x21dc51c8713040b 0x80427086470c7e)) (q (w 0x1fc41a981ff0406 0x18f40fe88591312 0x254a100c02f10a2 0x2fa443787170de2) (w 0xd4c10085930b56 0x7f442c802f10a2 0x8045f2884c8403 0x2152100c9890fe2))) (q (q (w 0x1bb21e5c2010bae 0xb7c5808205840a 0xf2c2c985ab10de 0x21545fa884d06be) (w 0x80c0fe88590402 0xbc428863d03fe 0x5dc57c879283fb 0x25ac2c9886f109a)) (q (w 0x2154325864f15f6 0x135443287f10f06 0x214431e84d109a6 0x1e4a017c1fd005e) (w 0x11e42b141778e1e 0x7fe329870283fb 0x17da100c46b1445 0x80e309861708f6)))) (q (q (q (w 0x21821e5c05d04c9 0x20ec3fe402f805e 0x19fa3f8cabd08f7 0x16cc56247fd8c7e) (w 0x1a5e06686969027 0x2cda41dc5991591 0x6bc3dc484d8b2a 0x21461ae8a888f73)) (q (w 0x118a42ac6871789 0x18f4503446386ae 0x21864348b9a90b3 0x1ed2432c1b91779) (w 0x37c3a847b58c76 0x21ae2cb8b868ea3 0x2baa437c63f17a1 0x1a2443248738b2e))) (q (q (w 0x21de2cf8b9290cb 0xce21b803308b9 0x254e27a84f90881 0x159c10b863b0ae9) (w 0x40e00981029313 0x98a503c30915c9 0x165c5a482af055a 0x1a62156c873047a)) (q (w 0xd040118b47016a 0x24cc49e832b0aea 0x18ec37686eb138e 0x159c19a805b0612) (w 0xbc11e8597042e 0x11642fe8b409513 0x281c3c385750ae6 0x1ad43cb8a8904c6))))) (q (q (q (q (w 0x8f42cb863b13da 0x85c18482ad0ace 0xab601788730b6a 0x189235ac4590d6d) (w 0xa3c15686b50cae 0x1e1c2ba85730bfa 0xcd402d863b140e 0x165c1318873171a)) (q (w 0x17aa156c567047a 0x1e742da86f90b8e 0x87c19545fd805e 0x1b5e01786d68d6b) (w 0x1e5e25d89c90649 0xf4a3cec66709e6 0x20e431f838d1812 0x144c28d851d11aa))) (q (q (w 0xd02503c8cf10b6 0x21fc5508a89847a 0x232c2e5857f0452 0x12e430e86390816) (w 0x26443b186f512e2 0x1fec08684cb0eb6 0x13ec5d64aa1915a 0x136c4648a071542)) (q (w 0x16ac2eb84d109c2 0x142c40e4a07918e 0x2af649d84ca9543 0x3542d58a070c9d) (w 0x2aac3fd838f103a 0x16b42eb4a078b56 0x2b263218b42958b 0x9ba4a3c9470269)))) (q (q (q (w 0x29642c54ae58b4e 0xa8e15282a314b3 0x1cf2575c52b1081 0xebc424473d921e) (w 0x22a440688bf124e 0x40420e83b4875f 0xed601784cb098e 0x14b637b876b0a59)) (q (w 0x6940d381cf02c1 0x43c1888340834f 0x1a3435c80e48ed7 0x147447f46b9805e) (w 0x146c4254af98a42 0x157a57ccaf9107a 0x44c35c41fd83fa 0x2b7a580c10d021e))) (q (q (w 0x24cc3da4b37879a 0x2d0e4bf8ad09673 0xe941848b9d07d9 0x26ce4d986749693) (w 0x15cc22c85c71371 0xd0a5acc02f0aea 0x19ba5bac3b30222 0x132a5bfc6530a46)) (q (w 0x199a5c3c1070a4a 0x15425c9c8830ba6 0x1d925cdc55508a6 0xbc5324765805e) (w 0x1efe01787be94cb 0x1a32537c02f14dd 0xbc001468d805e 0x1a4601786908007)))))) (q (q (q (q (q (w 0x1a5234dc02f0d35 0xbc34c4695805e 0x27b601789ec8d33 0x1be237fc02f0dfd) (w 0xbc13d46f9805e 0x2df60178b7c84f7 0x2dca4dcc02f1371 0xbc07e4b73805e)) (q (w 0x1156017845481fb 0x4222bbc02f0aed 0xbc5934109805e 0x179601785e4964f) (w 0x1ef24f8c02f13e1 0xbc5e747bd805e 0xbe01786e2973b 0xdc2371c4e90a7d))) (q (q (w 0xb6424943718756 0x124e37b89b90e92 0x178c37f89530aa5 0x16d434482db0c02) (w 0x13443274553854a 0x162237bc5b10c03 0x290c32785d709c2 0x1a2453a86730c32)) (q (w 0x290c1af802d0b62 0x19cc30c8a750372 0x1bfe1d586890a42 0xd841b88975064d) (w 0x62401e869a86e3 0x3740b380cd030e 0x61c01e8188819b 0x2e7406ec157007b)))) (q (q (q (w 0x1b4406680d102cf 0x15545cd846f0882 0x1c9436e85b50aa2 0xb2066c72d0eee) (w 0x1a644f6474986be 0x13444b58884977b 0x1a643738244978b 0x1b9e05a8b47048b)) (q (w 0x62c05b803f0489 0xfe2c186e7030e 0x2de05a80b7030d 0x9ea122c2111789) (w 0xf40ab86cd0bd2 0x17a437c427b8b6a 0x1484122827b0d2a 0x1b440b342458b6a))) (q (q (w 0x38412241678882 0x19cc32a802109a6 0x2dc344867513d2 0xeac29081b90dba) (w 0xfbc39280db08f6 0xeac34481b90646 0x45c0c340b78dfe 0x1a4436586bd02ae)) (q (w 0x1d2208bc47b0d2a 0x6e405b8a410dee 0x1484339861914ea 0x59a05bc3ab0d12) (w 0x1dbc2aa8b9b08de 0x16d43b1893b0dbe 0x254a0b3c0d101c2 0x1dbc2a8855508de))))) (q (q (q (q (w 0x16d45ce81170dba 0x38c06880e108f6 0x15545cd8492822f 0x1634020818a830f) (w 0xfc206859d168e 0x1cc437d8953096e 0xf40ab86cd0da2 0x1dbc36f899113ce)) (q (w 0x6e40c3877b0ee2 0x1fe201ec2a50b6a 0x179c01e403f8bae 0x38430f8619022e) (w 0x195423d80e301a2 0x19d40dc89e90ce6 0xf61d586890a42 0x55c16c80970311))) (q (q (w 0x1acc36586f90dbe 0x1140c386950ef6 0xf451184cb08e6 0x34407082a50b6a) (w 0x195423d816701c6 0x6e433a89e90ce6 0xf61d586890a42 0x1b7c36780dd0d31)) (q (w 0x154c16d877b13da 0x38406880e3007a 0x19544f485b50372 0x19d4152847b0ce6) (w 0xfc434485210756 0x11ec1a9835f019a 0x29d40dc83711482 0x195430c89e90cea)))) (q (q (q (w 0xeac34485210ce6 0x1fc201ec0b70dfe 0xfbc39380cd1322 0x1bfc05b803d0646) (w 0x6e44f486730caa 0x1a2429083ab0cea 0xd8406d8a42807b 0x25e06d87f88083)) (q (w 0x2de47a82171109 0x3362d8807f04e9 0x10e420d87351165 0x122427085b100fe) (w 0x22ca06ec5210aaa 0x1d742c480dd09a6 0xd4c3e587770f8e 0x1f3439783ef0e92))) (q (q (w 0x1a240dc83ab007a 0xfbc2d8874881bb 0xeac01e87cd0e5e 0x3742eb86890372) (w 0x15cc22c85c8807b 0x85c31d85671312 0x17742ca833081bb 0x1a3435441178ace)) (q (w 0x85c0b3c06b02af 0x1b920c3c32b0d6a 0x6c0c4c2210d32 0x18f4536818704ba) (w 0x18fc460401b81b6 0x62e2eb81878c92 0x2c92110c63f1425 0x19d2122c51509ea))))))) (q (q (q (q (q (q (w 0x4344a3425d8a36 0x2492152c0d504f7 0x241a191c90b0d16 0xc8e19186870d12) (w 0x4c004800f0f3d 0x128c3084371920a 0x1a6c22043f18b9a 0x2d4022846b0927)) (q (w 0x132c2a68023081a 0x1ddc25d84b7098e 0x1f1c3e589910eba 0x8e28d86390f8a) (w 0x154e286850517a5 0xfbc1fa839b16e5 0x162610b832a8b07 0xa6139802904dd))) (q (q (w 0x132a2cec6310ccd 0x840c445c989aa 0x4520c4c3270652 0x41c4a341158d22) (w 0xa0c1c9468d8366 0x145452d46a984fa 0x91c51b46b38a32 0x1af632083470696)) (q (w 0xcfa366c63d17f1 0x1b3e1848357021a 0x52a368c0ef1011 0x289236ec1490176) (w 0x8f453846df847a 0x1b9e36481368dcb 0x143a37fc5a517d5 0x199c37f844f0892)))) (q (q (q (w 0x24741c585c10b76 0x18fc33e4731921e 0x271c50e4a379242 0xd2a520c2170dda) (w 0x15ca048c3490122 0xa145b64a2b9456 0x2db626d890494e3 0x16745e2c38b0a1d)) (q (w 0x244325891d09b6 0x113c22482850c82 0x98a1fbc3f70b76 0x8f41aa859d9482) (w 0x18ec10b83f71176 0x165c1648a71114a 0xdba1fbc88d0e62 0x136c28747318b62))) (q (q (w 0x25ac538c44f0892 0x170448e86670716 0x23e21fbc3f70b76 0x8141344bcf89a6) (w 0x2f9e31d82170612 0x2fa62bd80350af1 0x2c02a8053034d 0x69e00f802c80a7)) (q (w 0x146c0e5810d1711 0x20a41c7891c9713 0x243c4d1857a97e3 0x16fc2dd8287050a) (w 0x254453a833c9347 0x1b46368882897fb 0xd3202bc0570809 0x2022061c3150186))))) (q (q (q (q (w 0x22ec1ad8bff89c2 0xfdc46786490c82 0x30e32080c29803 0x13844048b8911f1) (w 0x233c48286890592 0xc1c5214b8987ee 0x3ec1a3834d0732 0x229406d863d128e)) (q (w 0x72c47c80c30a36 0xfdc46789050d12 0x136c5c488bb0c82 0x2ffc4d889211802) (w 0x25d64ba83ec8187 0x30e30080c30c9d 0x8f410b863b0b39 0xc34537459d8b2e))) (q (q (w 0x1a6c39d4b898616 0x55c03444218842 0x107c08984cc82af 0xc0c2fc86d28e77) (w 0xa1414082530607 0x1b425ffc0c307ee 0x16c444646d1838a 0xc0a061c0c317fe)) (q (w 0xfdc14282810b62 0x8f41ac86a28503 0x187430c8a148607 0x28562f089b88d47) (w 0x288431b80bf080d 0x17041288641062a 0x9ac2df844f050a 0x144c02940bf8186)))) (q (q (q (w 0x3d42288b25108a 0xe3c49083df1052 0x113c14382851362 0x924002800b07ee) (w 0x268c31c80c9017e 0x2e48e80c304da 0x2e00584fb17e1 0x2482029c1cb0da1)) (q (w 0x1a2405fc6490c7e 0x233c0298bcf0016 0x2e061826d07ee 0x14e061826d17d5) (w 0x2412143c35b04f5 0x1922005c0530016 0x9b400583330c5a 0x2aaa005c0c304d6))) (q (q (w 0x2db2029c0c304da 0x4344908b490d12 0x175c32488bb0c7e 0x14c40483610592) (w 0x2c45283f7119e 0x23e4061826d0c9e 0x2c2eb824c8017 0x2e14080c3050a)) (q (w 0x14e519804912dd 0x28da061c51b11f1 0x16f42e08399074a 0x199c1c58a70849b) (w 0x193c2dd85c1123a 0x28fc061892084d7 0x199c32484f30c7e 0x193c26885bb0b82)))))) (q (q (q (q (w 0x93455588090396 0x2db448e826b119e 0x1a1c05f40c38c9e 0x246413588cf0186) (w 0x16ec2de800b0c26 0x2c2eb88ba8017 0xd6c55588088017 0x233c00586411176)) (q (w 0x132a005c64904d6 0x135c08680bf8d42 0x103c1da40c38a36 0x1884568426b897a) (w 0xa0616d89b884db 0x25f43bd86211501 0x2982142c4d90aa2 0x146c05f43df8b8a))) (q (q (w 0x30e1ad80c2817f 0x16ec3338a710c95 0x1b4a1fbc38b0b82 0xc9c38289e71076) (w 0x2c4b5888d042e 0x2c322863b0612 0x190445d863f1242 0xfde1c288a507ee)) (q (w 0x243a203c5a50015 0xfde48e840707ee 0x170448e8bc50ccd 0x69c2dd844f0892) (w 0x11262d8800a880f 0x22321fbc3f7080e 0x1b4c00544078892 0x2294086893e8893)))) (q (q (q (w 0x20241c788bb0396 0xe642708a7107b2 0x7b433e89ef0a7e 0x113c22685bd0c7e) (w 0x11242fc83f7119e 0x16ec33388f90a86 0x266c1fa444d8b82 0x21aa227c3650396)) (q (w 0x192c32088bb049a 0x146c227880909c2 0x13cc22689210bba 0xb7c2dd85c10cce) (w 0xfdc467868b080e 0x2c2d2890f0892 0x23e4269891d11f2 0x171c2e289b8849b))) (q (q (w 0xe944dd88ba889b 0x248434385dd129e 0x112416f84db13de 0x24140d383f7119e) (w 0x113e2038253049a 0x22ec39289e71075 0xb7c325864107ea 0x69c1fb88cf0892)) (q (w 0x101c129824d120a 0x136c48789ef1242 0xbe2228c24d120a 0x233c34389210c7e) (w 0x114217cc44907ee 0x113c28982f90b4a 0x142c33342f98016 0x113e48e85bb0b82)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(3,100066162565253),(4,1053962173398220933),(5,1925352),(6,89620802109591),(7,1053962173398220935),(8,70729281746451704482889873),(9,1053962173398220947),(10,810728206269186100),(13,3434404604424254153563074486997713356115222534),(15,15099961385),(17,521333856346938778160903031958348875096130),(19,972865490711134341),(20,1044931881915957381),(21,8744801651410700206278),(22,11274756136),(23,231979223440663917566649083371293077455485437705601028),(25,8560316189676816998536),(26,887308094182588581),(30,572010483352510495),(31,127553549811736),(32,316947711304182156519794802713),(36,2941225),(37,13134604260167631282212),(38,6494006103054195196039),(40,131957436039335),(41,272378244440588174445091561510),(43,13826056343),(45,1491011),(54,972864940955279495),(58,7674638256169058181253),(67,972877036053012613),(68,47193029763943741735573544944300851204),(69,1531345377126187028),(72,9076653868811560534184),(73,77077655076564336978944157),(74,3481957),(75,819738698689454101),(80,77078356124919273377595554),(81,14966907014),(83,8892402627796626907281),(85,62870636581021727692275848),(91,1026913079789002789),(92,9224480046622554079378),(95,314466089676631050460212944918),(97,4685909891719199383577),(98,100067639189659),(99,63475173286816934754680979),(102,96768365985945),(110,901327947130241644524191711273),(118,1148557008301318303),(124,1139548160853319900),(126,8052809885670516225224695043317785),(129,8634058124478226407589),(132,14647012062339038109700),(138,163424406791147737239764647940),(139,38690312209625145355517990),(149,972891881875767367),(166,16510165145),(168,100615380787239),(171,19948161548430509430849540),(174,130870905739043096184111142),(175,7969862720892540469396),(177,16510754985),(179,19948751844240868136501252),(181,272378244330078866032745299990),(183,1445708811263516697),(186,1062977070777794597),(187,2941237),(190,77078356106882334879662240),(191,12655042965143426940990),(195,127555563667510),(196,419247151880939453644304388830119281704966),(197,15570288694),(198,8892393620597305114799),(199,96718788372538105765756957),(200,792320313167227027617246085137),(203,67405731727066671241920652),(204,15385134060406556778549),(207,871548476862218111512295505951),(208,8191075032088930598975),(211,15100870713),(214,1085491220154351776),(245,911162558709727164256689332265),(246,1148555360040894670),(248,17114603673),(250,262473514794756239832709087236),(251,8633945510295266107537),(252,4989789694795478801905753528647700),(254,1013430876934627488),(255,15385156578404693925938),(256,103367843486943064869183567),(257,9372031486712591286446),(258,10957888428130131394596),(272,140204713033950),(273,8560158544446727987336),(278,2596366326361660258415667480543252),(279,810742502202318980),(280,1026915284316102788),(281,1026919682631049348),(290,316947712484904400870336364564),(294,1925217),(295,95668787273862),(296,100067236438150),(300,1080943079768596521),(302,115457138711697588155506750),(309,255945840906571224297910693511340175441321321690202118),(310,14093889002892973293619),(317,232759326963668714166191071252),(320,18777495598732707710884520403124232238),(322,174245675589258824015186471433742116454425),(323,232759326963709246562837405716),(330,31435687268183406276821014),(337,886458763716527409739390640166),(338,232759326963668714166191104025),(340,11437233557518980341775),(341,886453928013438110653714071558),(342,7261835529137998185228618292338724),(344,128452426897000134244352014),(352,9076667379610442653865),(355,8633945520740827914385),(374,8892384591956164354210),(376,9335137996364538290345),(380,1925152),(385,314466089676631053209595994153),(393,14757656497436332810258),(398,9335097462319832473764),(401,1144046261780881473),(402,1387139475112755220),(407,16576921686),(408,316951037510582239310199111718),(418,2576138397908092222693037859717142),(419,104465886920854),(423,89767464909768833163198496),(436,15385134030717125541914),(439,15571099801),(440,1008926177124515936),(441,7969709596305985274001),(442,631424986754720441879003136159),(444,1860035030454681622),(451,1053948427355046045),(459,316941969976585270539126571030),(471,9297726496392966553624),(474,465523892125557326703118934011255638245380),(477,63477086921929593147719996805176737822),(479,8633945526239057166495),(480,9408893426020367302818),(484,7969862721992052097160),(485,89465565527763905669283876),(488,9408893424920318804130),(489,631423777607526361175199858847),(494,631425893670432554441829171358),(495,174243349318581647217507659110908426584096),(496,972865490711117959),(497,5152341176556097516216211867877524),(498,631425893670518145924963221666),(499,911162558709718157058575302673),(504,1139543212849692877),(507,1925313),(509,17114734808),(512,138554573168844),(513,887298196832829572),(514,13826056326),(515,1925160),(516,26296719373020321737318425),(520,1459221259950268420),(522,972865490979594373),(524,125358017388676),(528,25994783133581884581265412),(529,70126147096801536703266948),(530,131957436039342),(533,140204712902846),(542,1513271053555212304),(543,107598678058756989990314020),(544,15053020595190753755202),(546,9371765743541136334889),(548,1925232),(550,2292182188181463838263381710028846),(551,15772426397),(554,2150158270771006118223683948429316),(558,8560316189676816892036),(561,10330568524685056933913),(562,7160007541126808451268227535151159),(573,548888),(575,139654017376430),(578,99517077127208),(579,16108085391),(585,262470492037476332790507159556),(591,72845418376549429549342860),(595,1013430327178428571),(599,1080994217999302828),(612,139104396026076),(615,1860043827285901350),(622,1085491220019675289),(627,1139516820811071540),(629,76473782476094126723580058),(630,1139534415280054305),(631,35062095702056783491514388),(632,11474451344426015637566),(648,869299193432563872),(651,119688342092277903713206338),(662,2555846082366163931527589801771038),(681,9335047910074916995096),(684,1724930340235698198),(692,68916741526723104842367124),(699,33853944681723146380099628),(705,8194885800189954724827150770577440),(708,762606126775057607192803090452),(712,96718788507646094184210480),(718,3726494534708589101097),(740,1540282755445891094),(746,104465887043734),(747,1900727),(748,623994626362167588914137006252),(754,37726438434178857427459052325098248361242289225772),(757,13503584177088541343790),(758,9408979023553701355727),(762,169328482099225),(763,139654017433774),(766,980486596373007170792585642030),(768,1900633),(772,3481959),(786,1945622117018779698),(793,8892375602351109079176),(794,8560320682280187363476),(816,13245338775502938030142),(832,140203706269886),(833,1387138925356941337),(838,232759326963709247112526110740),(839,1878064822462644244),(840,1769950938648330244),(841,3137877),(842,1787965337157812228),(843,15237249312708716838931),(844,1823994134176776196),(845,1842008532686258180),(846,1135007172259405847),(847,12544308441011489841172),(849,316951037768791600552099635238),(850,1445719258235076628),(851,12581251468754810495046),(852,105565197295772),(854,3350793),(855,128105319268406),(857,119687567288493311217205314),(858,762606126775057607192802918405),(859,33853944744784538091667500),(860,163423802254450952530827460612),(861,3318037),(862,70729171034457117501440150),(865,3449113),(867,3514649),(868,3547417),(870,1387139475112869917),(871,11437373172956055117849),(874,3416349),(875,30225949706249592599789572),(876,3514653),(877,3547421),(878,972865490711109768),(879,11437260579666835972137),(880,231981141728482844655400983932343267865469223761395716),(881,1008928926910234782),(882,93694038668630719478358041),(883,130869466852455905547681800),(884,3350823),(887,3547433),(888,3481897),(890,3547447),(891,1384537),(892,1783483730447679532),(893,14794766178158820032578),(894,972878135564640391),(895,1876193),(896,14942340130748496445506),(897,1878068122608222258),(899,2531609),(900,160950945523577515915509760020),(903,3547445),(904,106390195001530327132381216),(906,3137847),(909,15975159621799385645094),(910,316951037953358140274756796466),(913,756685010740740136),(919,3547457),(920,15100879001),(921,8412530547011919970436),(922,1540300898059345990),(923,3285317),(924,3318085),(925,1540279456911253511),(926,1026940575633997924),(927,864771401797632064),(928,1148524020133937318),(929,138548264091780),(930,1143994578694602878),(931,1080983771162443888),(932,92363339276341),(935,102767992528881949518528532),(936,3726656651649179852805),(938,3514709),(940,2924887),(942,3449175),(944,257518127749439373908791050262),(946,386578382959305069783817477890380000296977),(949,11437373169657520111635),(950,80273342496854),(953,2892057),(954,1139516819871432732),(955,3514721),(956,819735405523927094),(959,9076667379610442653856),(960,287234733948715503540240941076),(961,15100993689),(964,8855256897381701705751),(966,3449191),(967,1616843949178806294),(970,684627416702812184),(971,35062243366081365715222548),(974,5132068671074418705631883152359444),(975,1008886589873487968),(979,316946806270231605805400326182),(980,3481969),(981,4685909891719534911517),(983,1860053724098740274),(984,34155880939179279707873318),(985,15237433991633413005337),(986,7221300422609028972431230869250068),(987,11474167581911739138080),(988,26296534901074886576562205),(989,126034354072493372568150057),(990,419247152002633911266214393359402937663492),(991,419247152002633911266214393359404347064326),(992,77078245480459438883487919),(993,8412530547011919970441),(1006,9408852906269245431953),(1016,186922882850869),(1022,140204511576254),(1023,93694961046367352297766943),(1033,15053034108739421585474),(1048,693273020434064477219409002513),(1053,13208440776057900425257),(1062,1612358493171130438),(1064,84628054247701536751951879),(1066,14093884491595690549279),(1068,1878049427688955924),(1070,12654745688531666354198),(1071,36876517584254843809579028),(1072,8412584591856111484944),(1074,38387453493345594139607071),(1079,17114734821),(1081,1612349146516611113),(1083,9335137994716076212392),(1089,9335178533160573698252),(1101,1031423831812767891),(1111,7221164292122016912313637610954820),(1112,77077654900915705845399702),(1122,1080962875139153972),(1132,1144014365272825887),(1134,2352974934330845912435841193730068),(1136,35062058795057287434330132),(1137,1499289),(1138,819740897712480277),(1140,1148524019664150688),(1142,118758531121192),(1144,11437553313092724842521),(1172,96718788228417969417609245),(1173,1540284404780949583),(1174,1148557005482770607),(1175,855784546461016217),(1176,1148524020133961878),(1177,3416421),(1178,107901352276055761768742960),(1179,15369429145),(1180,89464680070542517336350758),(1181,3383639),(1182,3383607),(1183,26598655675514100539138070),(1184,84628017358724685541613588),(1185,14093884496544566616126),(1186,26296719373020321737285652),(1187,232759326963668701521337565204),(1188,11437535302542707580950),(1189,1107986125795221654),(1190,93694961032856553415680031),(1191,2596462899286320620911296640319520),(1192,3383679),(1193,15053020599040051101762),(1194,972870438983245974),(1195,2596462894450396080603087229083670),(1196,316951036698848919079554048031),(1197,1139516819871531048),(1198,12544308439912180023316),(1199,14093889002893241729086),(1200,1134995623226376222),(1201,8302007698110253547656),(1202,1144053405720756288),(1203,1612349146718314566),(1204,14563409944),(1205,1769641),(1206,98966314582056),(1207,1612349146718314534),(1208,35062317171089653530542100),(1209,1866120348840465588042324057948172),(1210,11400664334043095433264),(1211,14496546928),(1212,869283249036984350),(1213,1544791853369966630),(1214,2596462902913688519698325548236832),(1215,115759370031484459931009056),(1216,9408663734191356371094),(1217,123159798612008),(1218,1135039057156775977),(1219,2941271),(1220,13134550210372348321833),(1221,1148518521434792086),(1222,118757859328030),(1223,1148518522240098454),(1224,3416405),(1225,103065648925530853865095200),(1226,128103306002456),(1227,316941969976585270539126882336),(1228,99517749108884),(1230,97021019827457707723063328),(1231,1974488),(1232,58035006949893827085934615),(1234,115457138711704185023766583),(1235,1044928033423917189),(1236,7121168378863580069916),(1237,227807566105550905620778090504),(1238,57429843203460139597349006),(1239,8633945523490613698722),(1240,2089192),(1241,2596462900193605457090606491222064),(1242,15571026103),(1243,14497013929),(1244,262470492037476332793191841836),(1245,1769655),(1246,76775091584784699388862617),(1247,1148524019664019609),(1248,2596435659165068793347233986904084),(1249,68915449876284992429301785),(1250,6198831174628346757150),(1251,3416373),(1252,2793781),(1253,103065206019002957306298388),(1254,26598877040946585889177620),(1255,26598877081480082248466452),(1256,12617969311017995788313),(1257,287233524912201908171026235412),(1258,38689205287875584846987293),(1259,855784546259771542),(1260,3137857),(1261,316946805937996529653279621140),(1262,17114661080),(1263,6641553030194527731764),(1264,8892375584755768656008),(1265,725165861937872960),(1266,127554691555464),(1267,3383655),(1268,14093889002891899527230),(1269,1148518522240155798),(1270,1819512527466643500),(1271,2089176),(1272,3456759796463270525362247087982890508338905092),(1273,70730462455180858096132256),(1274,689133764974657566),(1275,1085473624411127944),(1276,316951035850159076251772698656),(1277,1540300898059345999),(1278,53198639728292136364343429),(1279,972865490711134353),(1280,93696436785893249061896230),(1281,2793769),(1282,2531625),(1283,1139543209762267200),(1284,38387564160299237917401120),(1285,21269757464108379263739997547835686920),(1286,1144037465621381275),(1287,9408979016952738914466),(1288,1724930340235698246),(1289,1148557009711120606),(1290,2292187139941215097370564656316460),(1291,38689205319405180285083677),(1292,1139539360733315234),(1293,3449129),(1294,11363716797751875772452),(1295,93694961046367352297668639),(1296,100617461989524),(1297,12618144956902229598278),(1298,11437260579666835972134),(1299,11437274089915827929119),(1300,1139539360263454877),(1301,19275996696640531701629421660118761508),(1302,129662016957052695708631120),(1303,3514711),(1304,2810167),(1306,732894659137843769623208861734),(1308,11437553318590417379366),(1309,1531277205525930013),(1310,93093376058319117262143508),(1311,2596388618048186536244432255516704),(1312,89767022205905669219328041),(1313,2596435651003860239722608381394964),(1314,316951037030912844700194488352),(1315,8302034753247350349981),(1316,232759326963668714167399137302),(1317,8633945517992048844957),(1318,871548175221081539510446325777),(1319,98966515687445),(1320,38387674854289324141756436),(1321,693273020434064477219409018897),(1322,93696436785892698970439705),(1323,38386641647448567889256473),(1324,886458763938104515254779568166),(1325,14610298737421724516418),(1326,77077913385024565716205728),(1327,3023201),(1329,93392766444406249623814152),(1330,38387490355314592152240172),(1331,1080949679992283157),(1332,819754092590473241),(1333,864791196093325337),(1334,11363446580124630417433),(1335,262463237744544753136515039236),(1337,864776896871931929),(1338,14093889002891697963059),(1339,2793753),(1340,15385107028362761183300),(1341,2810165),(1342,17281748935912820717348933904443293704),(1343,217903743633599948705191215126),(1345,287229897654938536393492840468),(1346,287229897654830446153943908360),(1347,287229897654938536393761300502),(1348,11437233557518980292630),(1349,864791195288018969),(1350,1400683261961371668),(1351,2596366326361438861457985946959892),(1352,1148557009710989502),(1353,1148557009711120574),(1354,11437841544018766643222),(1355,819740900598718518),(1356,693273020434118520414937350149),(1357,2596388618048038957796489825615894),(1358,1144006670839177256),(1359,97021019827456608211435552),(1360,9335065932722111774748),(1361,111229993524735999197642800),(1362,138548934877277),(1363,16510681241),(1364,70730462351580472668340383),(1365,1900697),(1366,96718788228417968478093329),(1367,1400667868462891030),(1368,871548476862218111512295497753),(1369,1914090321752113190),(1370,98966247776308),(1371,11474397262193998839828),(1372,2596309380212937400788363063328790),(1373,16510681313),(1374,1860038329056813078),(1375,2015385),(1376,38387564128774039586201629),(1377,8633945523490613641361),(1378,16174735529),(1379,12148039744),(1380,1148557008100057247),(1381,2015457),(1382,1843383),(1383,945894393560854487196217425982),(1384,14093889002893577429086),(1385,1013430876934242399),(1386,123314603042287727034376258),(1387,86871620378757),(1388,72544367589844176610787472),(1389,2810153),(1390,106115020210338),(1391,9408965512753745215647),(1392,576938091432193553381248516127),(1393,16510656728),(1394,1031421083033845924),(1395,2015473),(1396,1974455),(1397,8412426936178380103767),(1398,16510623897),(1399,1139539361538621602),(1400,7969808689242353901701),(1401,1139516263136174101),(1402,13577380161132121882672),(1403,1080969466973855761),(1404,139648580722783),(1405,1974497),(1406,106113073053720),(1407,123707138637876),(1408,215421516141055859897210675204),(1409,70729281714923758312226973),(1410,3023129),(1411,108505778278851482113851423),(1412,102762974748769977029107732),(1413,1139534415280054432),(1414,7261974186584418511328205823664160),(1415,12952715316),(1416,1607848844820414532),(1417,38690312137562053356797984),(1418,11437274090465718059055),(1419,9076667379610442522774),(1420,11437260579666835718163),(1421,11437260579666835742739),(1422,12544308441011691651140),(1423,106390195064580722116984864),(1424,869299739899117598),(1425,1589834446310932500),(1426,316947712484917913868308840468),(1427,3456759796463128548495021526298933375638061060),(1428,7084274891259944075280),(1429,13208337185018053320745),(1430,115457138711697588155244575),(1431,981897982156210240),(1432,11437535302542707580966),(1433,9261373516625682489504),(1434,1144034165945630846),(1435,9408965512753745240223),(1436,8458527408431780868292013197697044),(1437,14093889002893576904751),(1438,8707908163813707776168),(1439,11437553315291949621286),(1440,1639371844329504817),(1441,2596462902913799200162767537045536),(1442,13134604256868827963428),(1443,1612345847780139015),(1444,316951035850159076251974107158),(1445,84628054252205136379322373),(1446,13208337185019731238982),(1447,62870636594536925292011662),(1448,12953493532),(1449,1720445434923409502),(1450,12147580992),(1451,881448370657337264750505599044),(1452,32519705027659348935003224510071125509804759826468),(1453,139104999932013),(1454,7748752017072907259816721550794784),(1455,2941239),(1456,732891937394475107831146151941),(1457,12544308438262710738963),(1458,732891939054749633958316810245),(1459,128452205509049651562856456),(1460,84930876002923001273417736),(1461,17281748935912820717339926705188536328),(1463,7121262964898364047376),(1464,14093889002892771704891),(1465,14905446628855839596585),(1466,93696436884972440863948831),(1467,1612420065218281510),(1468,119860593524822),(1469,15975159621799385546774),(1470,4259616578594857141790073091914923799635935276),(1471,14093889002892771942487),(1472,13023977846617617973310),(1473,2089113),(1474,12581201906616571936788),(1475,12617982822367774367769),(1476,262463237560108839246212947972),(1477,108504929485408270180204552),(1478,1612344197237891113),(1479,12617996333166656675871),(1480,122408425186410819356295234),(1481,9335178533160036696237),(1482,1876184),(1483,15975456864322661515296),(1484,125731864331660682236395552),(1485,106390194929471083827011616),(1486,1842008535035191302),(1487,1868003),(1488,8560316189677488537798),(1489,15237289858851003482134),(1490,21269757464108379263771526593719304200),(1491,15385107025613981720601),(1492,1135039056150536257),(1493,1135039060378656865),(1494,1139516270988230684),(1495,129662016957052695708631072),(1496,1612420065218306086),(1497,1139510773430009884),(1498,9334872255941527183414),(1499,13245041498890371907606),(1500,9408965512754818834591),(1501,104465886920727),(1502,262463237744553761983627837444),(1503,1013428677307007135),(1504,14093889002892973293630),(1505,1724945735277625394),(1507,50780751177563630084325416),(1508,871548476862200096563560718367),(1509,21269940117222110898395189689482346528),(1510,824256600089026713),(1512,16510755045),(1513,981897982155882520),(1514,2015461),(1515,693273020434118520415205924886),(1516,693275741697858329887904022548),(1517,2015337),(1518,1053966022494265479),(1519,15237582615368985927750),(1520,2015401),(1521,76473782516625421978943650),(1522,1384601),(1523,257522055614587429940934025224),(1524,71335183677961894102401192),(1526,316941969902780279292264947734),(1527,12987079838376353341469),(1529,316941969902780279293875576861),(1530,1499305),(1531,2015321),(1532,11363716797751741530141),(1533,1499225),(1534,8377402727822808944895961646686246),(1537,238047958835225),(1538,187470423957529),(1540,9408979023553700946079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a2228ca1115a1 0x233c17c81bd089e 0xbe6126890507ee 0x241417c81f11011) (w 0x1cbc1f6444f849a 0xe942ddc83b0f26 0x112416f86411176 0x24140d383f7119e)) (q (w 0x24842038253049a 0x137c325890f089e 0x93448282f91012 0x2482005c00b0b4a) (w 0x137c005868713de 0x93448282f91012 0x2e1fb88cf0892 0x93610b863b064d))) (q (q (w 0x1be217cc3a51749 0x103c2ba43f78212 0x149c22044078432 0x113e16f83ec8893) (w 0x16f6080810b0d35 0x1a6a2dfc48b1371 0x114c30745c1808e 0xea41cf89ec88a7)) (q (w 0xc9410887be8c6f 0x1a8630f858a8c8b 0x2e3a368c5dd15a2 0x122c4a946d38a3a) (w 0xa9c157858a9013 0x6460e68190854f 0x27b2157c9911475 0x11b430648298426)))) (q (q (q (w 0x14dc564446d88ea 0x1a6c20f84cc88eb 0x2d5c25b48458b7a 0xc4c3d7486b881a) (w 0x2d3213cc5b904f2 0x1aa189c3b5083a 0xc4c52d406b838e 0x24ec001869504f2)) (q (w 0x1d9c280400393ce 0x26420242798df6 0x26621a80af0902 0x21cc3b585b50925) (w 0xe145d64313847a 0x20e423a88d48903 0x254a37dc8c9115a 0x11c132488d8b7a))) (q (q (w 0x22ee16f8266914b 0x3e41c78659105d 0x23e600e86d6919f 0x4dc238801d03e9) (w 0x115c2e4895d099a 0x24e2482c4bb097a 0x11d4455490f94de 0x225441a88a9113e)) (q (w 0x24762c386749233 0x41c2de84491231 0x86c19249199146 0x1ae01d806a9243) (w 0x1fdc3f6838f1019 0x268e03787429337 0x28462e585a10c2d 0x8f436b802504c9))))) (q (q (q (q (w 0x8e44dc4a3391f2 0xe3c4174a37883a 0xede11c83b694c3 0x2f02538c3c70695) (w 0x254a0a8c6d102a2 0x24c445f4a818d36 0x8241444b4d924e 0xd2c1a683bd0786)) (q (w 0x645b04b578016 0x64010826896c3 0x16e42db87ae8033 0x2db616686f88043) (w 0x11025c7c2110649 0x19d433984730ca6 0x2e9610b832488e7 0x85c18482110dc1))) (q (q (w 0x2f161c287f6975b 0x21025e7c46b0aa9 0x22dc480891508ea 0x29c63218a7097d7) (w 0x14043b387370821 0x79c26e473788ae 0x2fc632183508ecf 0x2ffe40d838b1159)) (q (w 0x2a4c05083c710b5 0x1be2050c00b0c86 0x2db2167c2d7059e 0x2a8446442d585aa) (w 0xa840ab82649543 0x11ec34a86f905aa 0xa8623d8a6f04c6 0x195e37c86570f5d)))) (q (q (q (w 0x12ec25e84570dad 0x30062988b3496db 0xd9e19e83670f5d 0xfb25aacb551145) (w 0xe2c40c4c078676 0x303632d8b349817 0x22923b3c50b0ecd 0xdc13248a58076)) (q (w 0xde45284cd0086 0x183a021c6950f31 0x116c229445988b2 0x114e23684e504f2) (w 0x116656a84590881 0x11b632183c71521 0xd22321c8b71196 0x20e23ccc20b0412))) (q (q (w 0xa82452c8ad1592 0x139428042a18616 0x148c224443f887e 0x163e11e858e8a03) (w 0x1d0a607c385113d 0x18bc2bc4c118242 0x19b633687ae9827 0x19b458cc10f1631)) (q (w 0x74132466d8622 0x30563b5869b004a 0xf02117c5d3045d 0x2c14443c18016) (w 0x27ce00589f28513 0x292a1dfc00b077d 0x2c2ec4a4b8016 0x28a60058a288bb3)))))) (q (q (q (q (q (w 0x2c0a1c3c00b070d 0x2c1e84b038016 0x2aa60058aa887a3 0x2862577c00b15dd) (w 0x2c1e94a198016 0xf8e00583e287a7 0x42507c00b141d 0x2c45840118016)) (q (w 0x2600580089163 0x3a561c00b1585 0x2c009400f8016 0xf9600583e48027) (w 0xbb2163c00b058d 0x2c52e42ed8016 0x5f6005817c94bb 0x24a0fbc00b03ed))) (q (q (w 0x2c5f140938016 0x26be00589ae97c7 0x40a5eec00b17b9 0x2c35e41038016) (w 0x96c59f82d48017 0xb5623d869502ae 0x3921b3c30f06cd 0x452072c76b16c2)) (q (w 0x1d0a35ec47b016a 0x7cc4114b3f8232 0x2400a4b6183ca 0x30660928346982f) (w 0x27b2307c2df0c1d 0x2efc5974c1b8742 0x3076281850703b6 0x199c25484a1095d)))) (q (q (q (w 0x12be32c838d0aba 0x212c18a811f0ad1 0x4c3bc4c1f9182 0x2f765ee8c218012) (w 0x20a2611c0130e85 0x74c3e848298d32 0x1852594cb2903ba 0x3c60b4c258bb6)) (q (w 0x3845b04c178026 0x1ea43034b6193be 0x240098722984f 0x26a60ec89a89853) (w 0x15ca1e9cbb907a5 0x25c44a4c2b8ace 0x1fbc06d8834812f 0xee01d84cc985b))) (q (q (w 0x18d611485a90c69 0x287c58c85c10999 0x14b422083a30222 0x240078c22899b) (w 0x62414683ec8a5b 0x36c44f4189864e 0x81c19945c19006 0x159c2ba4c238416)) (q (w 0x30c62558560985f 0x30ce40580db114d 0x293c3f680e10fed 0x228406d8804986b) (w 0x73c0eb87d0986f 0x20440f187d29873 0x271440b47d39872 0xbfc2d78272938b))))) (q (q (q (q (w 0x824006834c85ff 0xba417a8288801b 0x26a40e7883885eb 0x30ee0f088369873) (w 0x224443e84751065 0x21f4236887e88eb 0xf3c1444c3d9122 0xb241f543cf87aa)) (q (w 0x310657e87fa987f 0x1af24d0c9311341 0xc1c4c04c4381c6 0x216c50788969303) (w 0x22a2622c8d3115a 0x14145974b4d969a 0xae615c8a18988f 0x173425183f10c2e))) (q (q (w 0x14e429d8b2e87e3 0x205c1c7887a8947 0x2c41738a289893 0x1fe2047c4a5011e) (w 0xc544d040b191ca 0x27ac42b44a581f6 0x1e52472c20b0412 0x3ce3f680eb01e6)) (q (w 0x2db24d0cc11117d 0x86c19349eb804a 0x30a60078c289823 0x3c6104c4b9616) (w 0xef61de82889843 0x2982626c40f0925 0x11ac2204c4f81aa 0x155458f8b9b0b7a)))) (q (q (q (w 0xffc28d812f01b2 0x2e6e19d86d0825f 0x306261dcc3b1169 0x26bc13a42498492) (w 0x26be11483770b52 0x1a6a1dec3c30779 0x275a60cc0cb01b2 0x159c43549d787aa)) (q (w 0x9e2628c9331322 0x314e20e8ad10ca6 0x31562988535182d 0x304a59dcb3b07d9) (w 0x315e07c85a30b96 0x2f4a62cc23304dd 0x15b436b4c5b8a62 0x12f41958457004a))) (q (q (w 0xb9617283868adb 0x28861038a2110a5 0x2aea62ec5a70bad 0x136c4b54c5f8b62) (w 0x318e2d389b098c3 0x1832632c40b0869 0x3544074c6794be 0x3544014c69905e)) (q (w 0x4bc2634c6b9046 0x4be51787770996 0x1fba636c5b10315 0xf8a637c81101aa) (w 0x31c618a899916ae 0x9e2160c2c115b9 0x13ec5914add88ae 0xc541604b2397de))))))) (q (q (q (q (q (q (w 0x16b417480288583 0x269e2d889a698e7 0x28bc30487cb0da1 0x13844aa4c758ebe) (w 0x31de4b68ab492ab 0x244c4348a0f1229 0x89418e4c7998ba 0xbfe03e82fe844b)) (q (w 0xc7625e8a771281 0x9e253bc97b13a1 0x21ac2394c7b881a 0x187c34d89911266) (w 0x291433980df0ee2 0x2fbc589851b0046 0x71427d83a51646 0x1b1c51789048ce7))) (q (q (w 0x31f638987191322 0x31fe2e585a30af5 0x9c413a82b31431 0x8a403f85a91903) (w 0x6f41d2822c8b53 0x16b445e4c8386b6 0x321e2d6864e990b 0x24ac220873b0d35)) (q (w 0x232c43088409913 0x322e4d8892690c3 0x10ea646c6950d65 0x1641284c8f8832) (w 0x9c419982b30066 0x138403f85b1019a 0x323a02cc14d0c5a 0x33622e844308ee)))) (q (q (q (w 0x117c2b189bd0ab9 0x220c3338443088e 0x18e4588857484e3 0x8a44f28c8088ef) (w 0x1824426882a937b 0x288c522875f09f6 0x1e0631c87809623 0x2742640c713067d)) (q (w 0x28bc09a813700d6 0x1ae1ad810d0d8e 0x2c2373c6e70ec5 0x6f418e4c8f871e) (w 0x1a6a648c0d506b6 0x107c220893d0cda 0x2a0c27285270d7e 0x6f413d8941128a))) (q (q (w 0x1332649c10d06b6 0x107427b893d1276 0x9ec4a28a830d7e 0x4341ad81bd1282) (w 0x107c1218760899b 0x2f0e5e18b70992b 0x254419f86210ce1 0x32665f2880c992f)) (q (w 0x7143398113072d 0x146c31c84fb019e 0x32761c787ec9937 0x2c8c64e4c9b9936) (w 0x327e40286391936 0x327c650c3850ff5 0x328e4d8880e993f 0x1fe44018c99193e))))) (q (q (q (q (w 0x16c45f28bf500b6 0x1c6458d4c9f98c2 0x2c6e1ad869b00d6 0x4341ad80bf1211) (w 0x329e06a8b50994b 0x27dc2ec82351761 0x2ec648985b105fa 0x329c4b884fb16a1)) (q (w 0x146c48988d30c72 0x22fc0868ca51212 0x329664f8c6117ea 0x211420f824312f5) (w 0x32c4a9845512f7 0x32a627a84f901b2 0x1464245841d1535 0x32ae0da83969537))) (q (q (w 0x32962d88ca51915 0x2fa656c38f18d5 0x32b4647810d06b6 0x103422d8780995f) (w 0x32442078c9288b7 0x18e42b3845b04f2 0x161c338445b9202 0xd0c19f89d10c42)) (q (w 0x1d3437a893b12a2 0x148c22d84bb0eae 0xe9431c89570a4e 0x22d4480810d06b6) (w 0x106c155445b80b6 0x12244a984350dd2 0x12f42aa8b0d0816 0x24ec4c886090ede)))) (q (q (q (w 0x1792155c75b0ebe 0x1d3410e86b70c6e 0x103c25e89d30f02 0xaac4fd83b50e02) (w 0x18e4122851b09f2 0x2eca10ec5670396 0xa1c45b86391646 0x32bc22d851b0396)) (q (w 0x16c44d88c4e850f 0x116e27d8a608557 0xd6c0e582ab1506 0x23044858639021a) (w 0x16c44d88287122a 0xaae1c288c8850f 0x22b22f2c0d50901 0x72443046b7870a))) (q (q (w 0x12ec1cb8ab10c72 0x24ec3b7875b1322 0x13ec24046e98b92 0x1adc08686e910c3) (w 0xaac4b2851b0bca 0x327c65289b1050e 0x16c45f28bf518c2 0x15ec2098400850f)) (q (w 0x317c57d86290afa 0x162a200c2290b62 0x1fa22f0c5e10482 0x2fc64546e980fa) (w 0x242445f810d06b6 0x2ac620085b1101a 0x327e27d8b5111a5 0xe5c4d781c90dd1)))))) (q (q (q (q (q (w 0x43428d887511a6 0x242464f88bf1916 0x2fd42008ab1101a 0x100614385b117ca) (w 0x2fbc5918465147d 0x704401851b09f6 0x32407987fb074a 0x1e543e7889b070a)) (q (w 0x2322079c7f9101e 0x3ac1c288231906 0x1e7c086889b0192 0x100a0e0c8b51216) (w 0x119661186351136 0x1ba63bc80eb1035 0x2fc3a280eb105d 0x3ae374810d06b6))) (q (q (w 0x12e404280810dad 0x42c36d899102da 0x2fbc1cb877b0ee2 0x16c46087d90a36) (w 0x682040c4fb0396 0x2fc116884b0a26 0x4341ad8bf3072e 0x2cc05e80bb0102)) (q (w 0x59427d80f503f6 0x3241f481cb01d6 0x2160df84808103 0x2141cb851b12c9) (w 0x20443086b7021a 0x318407981c108ca 0x26c4038807900fa 0xa1c2b58401137a)))) (q (q (q (w 0x2065f28bf50b62 0x134c059cc611005 0x2f9404080f589aa 0x6862b3897a8103) (w 0x7ee41a83cd0ff9 0x22a2200c51d1955 0x2f943fb44b98102 0x22bc25b46e98102)) (q (w 0xe2c44b47798c72 0x12d427d8bd91032 0x225c0fb87d68f2b 0x20d461a81cb0392) (w 0x1e542008971072e 0x58c31385670ef2 0x1b2431c812d10a6 0x1d6c49989910ec6))) (q (q (w 0x1006086851b0b92 0x159c426841d1951 0x12f425b875f0c12 0x17243ad89910c72) (w 0x2fa457c10d0a36 0x2254086889714d6 0x110460c897092f7 0x2dfc20e841f0f2a)) (q (w 0x2314628884d115e 0x18243e58401114e 0x1d6c3af8a2f0d92 0x22ac28d85c90ec6) (w 0x228431c85b11362 0x318444f84b900b6 0x20444a86e9021a 0x6fc1cb440197ea))))) (q (q (q (q (w 0x22be2648c0b09e6 0x28fe25b8ca90979 0x15344b88c1915a9 0x5ac20e8a3f0f2a) (w 0x2dfc30c861f0486 0x229c4628ad10da2 0x18243b787cb115e 0x24ec51786c91322)) (q (w 0x17243b1875b0ebe 0x26c4455851b12f6 0x1ba408684010b4e 0x16c25c8c61113e) (w 0x31dc5fa8081112a 0xd0a040c2530102 0x1ac58d80470e32 0x9e435681bd0812))) (q (q (w 0x103420784b50882 0x12f2023c10d09aa 0xb0c5f1406b803a 0x19642158a130803) (w 0x2b7a374c63f0973 0x142c52348af8cb2 0x2a6c14083f4947f 0x30243b188a70e5e)) (q (w 0x10ac2898a290b92 0x13e427a88a91032 0x18fc0e5885309f6 0x18243e58ace8503) (w 0x179c263875f145e 0x2302535c41d0a4e 0x17e434383230f06 0x2ac64a58a189537)))) (q (q (q (w 0xb044684acf81f6 0x249450789229637 0x320e63088b498ef 0x21c463b4c9f97ea) (w 0x31de562868b0d12 0x1a141608c4511a9 0x190463b8ac71636 0x32140c542c1958a)) (q (w 0x22fc35b868b0d12 0xb060408c9f0582 0x322a35bcc611211 0x13846434ac78b62) (w 0x311663083229637 0x31de04086691636 0x2a0c023c523008d 0x31ac0de8c9104f6))) (q (q (w 0x29ac31c838f1046 0x25a4480810d06b6 0xcd402d825318c2 0x321664384d1074a) (w 0x3214652c22918fd 0x31dc62281630c52 0x20416086b70cd2 0x31de630890a988b)) (q (w 0x31142d68c859362 0x133620684cc988b 0x134426a89ef101d 0x32ae2d889b09953) (w 0x2046228c610646 0x32be1c28a06988b 0x1adc6228c610555 0x31164d8890a8d6f)))))))) (q (q (q (q (q (q (q (w 0x2ec2642c5b11909 0x152c099805d0446 0x134c489863912e2 0x1a1449185ad194e) (w 0x1d8c364868911a6 0x146c2e4875f0c12 0x15f421489ae8447 0x203408682230452)) (q (w 0x1924327862917ca 0x248c43a88d30b5a 0xb0404086890d0a 0x18fc0b142238d6e) (w 0x88c5634429924e 0x32bc1c288d08447 0x25925d8c6890d0a 0x13ec54349658646))) (q (q (w 0x2a1e31c838f105e 0xd6c5438ca51229 0x18a42698caf0396 0x26c44b2880f021a) (w 0x2ec45f285b10c92 0xb0435b85430446 0x14740fd42238102 0x88c45441fb8a26)) (q (w 0x1a24630889e8583 0x1ade2d689b11156 0x206452784fb1505 0x88c35b808092cb) (w 0x2a1e1c58c348d6f 0x24cc3bc879512e2 0x1d8c3ad86c91322 0x13843fb810d0b92)))) (q (q (q (w 0x159c630889f0a36 0x2b1444a88a10c72 0x321c26886490c4e 0x1adc44b89b11156) (w 0x2ec611185ad0582 0x32c630b84270af1 0x321c3148bb10b96 0x1adc44b82fd0c92)) (q (w 0xb0611182c10b5a 0x227c3428cab1155 0x305a35bc8a718c2 0x1ada5d8c5030a0e) (w 0x20604082230582 0x1c0c25e83210ae9 0xb0631e89911266 0x2cea190c21f139d))) (q (q (w 0x248410f87bd0752 0x1f143ab870f064a 0x18f425e88590e4e 0x172442284488aeb) (w 0x1ade08e8b3e8893 0x1ef6293841d02d5 0x626397870f0311 0x24ec36387551209)) (q (w 0x17d4482c7050e1a 0x2e1e7800a939f 0x15f24e7c10d139d 0x23844254b3b8c52) (w 0x18f40708b22967f 0x28ec4e486cc982f 0x9aa4e4c30906a6 0x1b0435f89911276))))) (q (q (q (q (w 0x13e410e805d0276 0x42c31e824504a6 0x36c1b0851b128e 0x87659281cb0102) (w 0xe844e389211371 0x2414194426b8736 0x6260c487cc9967 0x32d609181250e85)) (q (w 0x2ec094800501ed 0x724248855681ef 0x13ec0df89928253 0x18f427749939476) (w 0x26e429484ca89df 0xe741d382db1276 0x4d41168a8f0d7e 0xe761b081070366))) (q (q (w 0x6b21d3c1c313a9 0x6cc09a41ad89b6 0x1c4c279868e9373 0x291e29b8a4693ab) (w 0x273e06d863d139d 0x24fa1bac53706e9 0x249a65bc1b30746 0x146c10e4cb993ba)) (q (w 0x72c04080db0c7a 0x32ee28e868c843b 0x1034238851504d5 0x251413d893f0d82) (w 0x22fc0868463063a 0x36c475863d17ea 0x32640e5808106c2 0x9ae630890911a6)))) (q (q (q (w 0x244c62e89cf117d 0x234c64c836104d6 0x292a135c08111d6 0x83c19642e585ca) (w 0x32fe5f28804997b 0x25a465f85a70c9d 0x330e63089009983 0x20b43f481f71091)) (q (w 0x251c27d81c9036a 0x18f4086835712e2 0x22fa662c0db10ea 0x146c6628cc797ea) (w 0x20464c8c611212 0x124a135cac704d6 0x3262249c41f083a 0x2d62135c26b09aa))) (q (q (w 0x19542f089ed0436 0x24cc38186090e02 0x1d6c3af84f909ea 0x18f426589710f7a) (w 0x17742b383090a36 0x1ad43298c888f7b 0x1c3c62887030eba 0x1f343e287c70672)) (q (w 0x146c31e8bc1022e 0x1ef408785670612 0x2db401284bc8e07 0x18f44e389910656) (w 0x28c651884ca958f 0xfca3ffc51d0ffe 0x124a5acc1cd05c6 0x11343c0840d081e)))))) (q (q (q (q (q (w 0x4443ff47818ace 0x427c81f48fff 0x264456384bd0976 0x271c1944c898c7a) (w 0xd4c184863d198b 0x12f463d84ba9993 0x18f44e389910d9a 0x31362068c4c98f7)) (q (w 0x12f425d80250e6d 0x271c4c886cd0656 0xc2431e833f0e26 0x11040ff87c48e6f) (w 0x7fe2b38a6b1782 0xa22190c40f0641 0x2f7a173c2f305ce 0x12dc33a874d0b0e))) (q (q (w 0x254a179c63d0046 0xe9451c82f314d6 0x20405f8113173a 0x1cd427c847285e7) (w 0x264451787cd096e 0x161e38987190dea 0xbcc4f486931639 0x2e741d2863d0b0e)) (q (w 0xbce04080bf0226 0x132a2c3ca6b0881 0x26745ac469390ba 0x90432b485d839a) (w 0x1c3c19e8c110ace 0xc243ab874d0dea 0x2176248885c8caf 0x24ec4a8891d0e69)))) (q (q (q (w 0x1d5c3a686f51472 0x26761d2863d097a 0x2ef232bc6570975 0x2b542aa421f843e) (w 0x31343108574963b 0x31342774bbd861a 0x1d6c01d813697bf 0x12ea01dc10b0d82)) (q (w 0x3232608c4bd15ba 0x103c4464c4d8e22 0x2f7a646c4bd0976 0x1c3c1944bdf977a) (w 0x15b431b871c9997 0x103c34c84bb1242 0x15422b6c63d097a 0x1c3c3b886b5111a))) (q (q (w 0x18f464687571322 0x1ad60e5836101b6 0x1dea38ecbcf0e69 0x1ad424585551996) (w 0x72c1b080db0c7a 0x42c08088f8911b 0xe9463d8c8091f3 0xd4c18485270a46)) (q (w 0x90c20f8a7e9903 0x6de0db8a4c9997 0x7343e5843d1459 0x12d42c38b1313d2) (w 0xe9434482f3081a 0xbce0408b9d0e96 0x2f040ff8c510f89 0x10f61d2870283ff))))) (q (q (q (q (w 0x1cda2c3c39b1835 0x1cde1a98523074a 0x1d2e1d586871781 0x3e432881891349) (w 0x26961d283530612 0xdfc51482f50319 0x1a324f4c5a30b96 0x18dc1f54a2d8a56)) (q (w 0x4ec490816d014a 0x1cbc364870f0db6 0x12ec3a887570d32 0x6f41b080db0c7a) (w 0x122c4bf866e814b 0x22343108bbd0bc6 0x42c31e8689048a 0xd840e5851b128e))) (q (q (w 0x27ac192416d81b6 0x1d464e3899110b2 0x17442098c130ccd 0x1d4631e875092ff) (w 0x1d8a4f5c47115b9 0x4342e48add9806 0x1b343838462977b 0x300e1848361037a)) (q (w 0x2f6436089c70be9 0x13ec0df8a829827 0x9d603e82749837 0x43439bcc810e6d) (w 0x1b7408e87449903 0x138403f841512aa 0x7345264955839e 0x12441718c67199b)))) (q (q (q (w 0x1c0c56387c4999f 0xe941a983091782 0x2f040ff818899a3 0x1fb451f87ee99a7) (w 0x137c2b04cd58b82 0x25a45f28cd499af 0xc7c289851b0a56 0x20407080db04d6)) (q (w 0x2f9463085c099ab 0x269266cc081063e 0x32fc4d2c9e90aa6 0xd4c05f811305e6) (w 0x202c3f68ac50ff2 0x18f41298be50fe6 0x11ec07080d104d6 0x1a2466a808101b6))) (q (q (w 0x2e7466942f399b2 0xd4c1d280bf0226 0x16c42eb87f90612 0x336434482f317ca) (w 0x36c068847b19aa 0xbce040863d04a6 0x334e02d8ac511cd 0x2f944058969190d)) (q (w 0x190462f890699ab 0x2ef262fcc83158a 0x20466a8c5f1902 0x1fe262fccd305e6) (w 0x5344054c8197ca 0x33566408ac50c82 0x18bc32d810318fd 0x27a44bf80f918ae))))))) (q (q (q (q (q (q (w 0x215c40d821d116e 0x305c66985ad158a 0x33540e58b2509e6 0x317c28d868904d6) (w 0x876040863d05e6 0x87610e8bf51179 0x10344a986570881 0xc844ce869b0d2a)) (q (w 0xe94344851b0c7a 0xd4c05f810f0226 0x28e448e84c68caf 0x3324389875b0f8a) (w 0xe94344851b05e6 0x87610e808118be 0x107c1bc86bf0269 0x188427743798216))) (q (q (w 0x12f43a6895115a2 0x320248ec6870c7a 0x2544136499d97ea 0x4ec36086bf158e) (w 0x24741fe816d11f2 0x2c94080810b09f2 0x26741b081cb128e 0x20431e8c9f0a36)) (q (w 0x9b610e868705e6 0x44c0878bdf1981 0x149c2918737021a 0xd4c10e868705e6) (w 0x9b419a805b0102 0x15b43298c7a91f3 0x1f143878991158e 0x43c5e08a6b0f9a)))) (q (q (q (w 0xbcc47c86930226 0xd4c184821d0d0e 0xcd402d83a50102 0x43c668456d84da) (w 0x15b428d80bf0226 0x9b419a835300b6 0x204179821d0d0e 0xb043288778843b)) (q (w 0x2012136c9911266 0x26e2160c90103e2 0x14ec610456d820e 0x87463647798a72) (w 0x24763f98a2891f3 0x38441749b9986a 0x317e5f2880e98af 0x317c31f89690c95))) (q (q (w 0x317e10e8c5e98f7 0x2ee632c8bb91451 0x56405c4cc18fe6 0x297c2aa40b9818a) (w 0x7443e784910c0a 0x119c05c81830352 0x2f4c2a986670b86 0x144c29c853b0bb6)) (q (w 0x28a41ed842b1526 0x1a2c3f98659173e 0x31631f8cc11016 0x14ec5e9855312fd) (w 0x24741ed842b0a72 0x6741628a9282b3 0x5e40b880f707b6 0x16c40ac80c51452))))) (q (q (q (q (w 0x2f943f987ed0fde 0x27243ff8c5f0c7e 0x874135831f18f6 0x23e41a98309066a) (w 0x136c51f40c58102 0x300c4178bbd0a26 0x3de0868cb71096 0x5c608680db1825)) (q (w 0x3de0b880f71215 0x12ec4ae89eb13a1 0x1c644c88a2f097a 0x2a441cc86cf0e26) (w 0x144c0b880f70c7e 0x31406d8bbd1806 0x87447c833500b6 0x31613580810c7a))) (q (q (w 0x21c20bcc50d188d 0x20ba10ec20718fe 0x1564596426b8716 0x31fa162c51b0222) (w 0x19d22a9c629197a 0x202c2ee86851736 0x1c3c4f389510aa6 0x28ec4b887570e9a)) (q (w 0xe2c3f68c3509f6 0x146c184863d063e 0x18541618aee8aa7 0x15340d4848907f2) (w 0x28f4137454d964a 0x19ac2c582350672 0xc2431e82fd0a9a 0x202c2f087808673)))) (q (q (q (w 0x1dc432986550672 0x43c38789e70f5e 0x1d5c3a68991083a 0x13ec51d87ab12e2) (w 0x18f418f87ed186a 0x1fcc040830908f6 0x32fc1c585670a36 0x26c4324880f0aa6)) (q (w 0x2045f287fb0b62 0x25a44b54339933a 0x2b7426543398672 0x20ba2a9c10d0a9b) (w 0x32ac46a46059956 0x154c28d86050716 0x18f408683571836 0x31cc62c466b81b6))) (q (q (w 0x185c2e58aef057e 0x22f417882fd0c2a 0x153c2eb848910ae 0x264434287710b62) (w 0x13ec51d8993037e 0x206a178c51b063e 0xbc6178838b17ea 0x19ac1788bf51159)) (q (w 0x1e063358c6d05e3 0x2a3247cc51b0a99 0xe6449f86cf0a8e 0x18fc2a685130cfe) (w 0x19fe06d863d0cb2 0x36c31e8c050975 0x24ec3368448923b 0x159c224c40f127a)))))) (q (q (q (q (q (w 0x17d44e784ef0e0a 0x18f4411891d09fe 0xd5c086830901b6 0xe2c291833500b6) (w 0x13fe2d8864f09b6 0x3184464466d8102 0xce42a987810cda 0xce43c08c850102)) (q (w 0x2fd445a466d8102 0x1e043368c9e923b 0x112219cc0810672 0x17d42778705081a) (w 0x148c18480db0c7a 0x2cbc0d48bbe8893 0x13cc28385031506 0x1b3c4ea8be28cdb))) (q (q (w 0x2bbc15b819c927f 0xfe40378723017a 0xe640a48027028a 0x213c3de870301f6) (w 0x1a14162883303b2 0x1dc5e340bd8bba 0x3240a5814507c2 0xb1441981d9017a)) (q (w 0x223c44485dd0d0a 0x138432785ab0b4a 0xab205ec47b0fea 0xcac38282c593ce) (w 0x18f410b83e19482 0x1ef61aa87038612 0x28cc3aa84f90975 0x18f419484ef0e1a)))) (q (q (q (w 0x2eb24aec3550612 0x1bb44ae49d5842a 0xc240878113158e 0xb524aec7bd06aa) (w 0x290413282ad16be 0x8f418482170b3a 0x26a40a249eb86aa 0xe2c0648c3509c2)) (q (w 0x3ec088895d01c2 0x2f411e83551492 0xc2418f847b0a36 0x3845c284ba817b) (w 0x9c4279850b102e 0x1fd44438afb0dfe 0xc24334863d005a 0x2f44b4864b0c4e))) (q (q (w 0xa3410a86e092bb 0x1b7c1338265075a 0x52438986ed00ba 0x4440898979158e) (w 0x8f418480fb021e 0x7d2146c7bd06aa 0x12ec25e800108ae 0x10742918991158e)) (q (w 0xd0453f8a490e26 0x1ef44ca828d1996 0x25a4184863d08f6 0x332a000c355047a) (w 0xe24554428d8226 0xe2c41188151022 0x14ac37882670592 0x1741a08a490e2e))))) (q (q (q (q (w 0x2d840a2814b01f6 0x34414689eb132a 0x406480e101c6 0x193c4ae823d06aa) (w 0xc7c19c80bd12d2 0x1fb2000c3090c7a 0x272c25d40bd8716 0xeb44ea83269023)) (q (w 0xc2437a870f0dbe 0xb543aa806a92bb 0xcac13182650e1a 0x1bb436f83ad13aa) (w 0x18f423d8ac70e26 0x1ae3de823d0612 0x1cfc211862d018d 0x169403780770c8e))) (q (q (w 0x1384465840b0286 0x27ec4a989eb096e 0x20e461c87570ec6 0x292407d811112ba) (w 0x1fec31e831f0a36 0x20745ce80c9047a 0xa3423d80e301c2 0x344184887f06aa)) (q (w 0x14c42508b2e85ab 0x144c52481111072 0x137c2af81fd0ac6 0xb544648aa113c6) (w 0xc241aa80e1103a 0x443f87fb047a 0x2adc3b542d58672 0xb5403583090c7a)))) (q (q (q (w 0x21fc1aa828d047a 0x619c83090002 0x54216ac31f150d 0x279c4a884cb01f6) (w 0x124c22841519276 0x2f2211c621061a 0x5443a680bd9476 0x146c2d5880b0d0a)) (q (w 0x192c4b486410c92 0x2ffa4aec7f90c82 0x19045ff497991c6 0x22dc2cf88bc9353) (w 0x27561c5882a9397 0x384000897912b9 0x19bc32a8a3693c7 0x177434286d116fe))) (q (q (w 0x15cc20688bd0b8e 0x21f410b89890b56 0x238c2b3851b0c7a 0x1d4c4f38951012a) (w 0x25e451d87ab0e9a 0x1aba3d5caab0672 0x11ec55587ab11c6 0x9c23d5c00112ba)) (q (w 0x2bec2d2879d0cca 0x22d43578217003e 0x192c313864110fa 0x1eac31e89691556) (w 0x19a419c895d13c6 0x238c45647ab8002 0x600087ab0ff6 0x1e1c3be86ef0589))))))))) (q (q (q (q (q (q (q (q (w 0xc242b382170ae6 0x1fe418387c0858b 0x2bbc1aa832d0782 0x12c2e1879d0712) (w 0x1d5c3a9870f012a 0x16ac05e82171016 0x27bc4d88969132a 0x18fc32c87f30c7a)) (q (w 0xce43fa880f05aa 0x18fc13542d58002 0xb12135c0e1157e 0x85c3ce87ab8b86) (w 0x138432785a5122a 0x190444988c1088a 0xc7c55f86270c7e 0xce416a826b0c7a))) (q (q (w 0x24f41b3426b8002 0x19f42418a9085ab 0x2e0c46a44458cb2 0x6000826b0ff6) (w 0x1a145118b7f0925 0x2dd45df883484d7 0x2d8400f82711762 0x28bc3e4826b113e)) (q (w 0x1e4430486f518a2 0x8f441d87930f16 0x23144508639114e 0x16942d5887b1156) (w 0x138406780df0c9e 0xe2c1c28819112a 0x2f1455f86270c82 0x120e000847b0672)))) (q (q (q (w 0x227a3e0c4e11729 0x12ec27984fb04e2 0x23142c5878b1322 0x22842d586390ace) (w 0x138411e87c10c9e 0x206443d88951156 0x189c320838b070a 0xce42418afd157e)) (q (w 0x2e0c62044838002 0x132a241c0010906 0x177428d826b021e 0x232460e827084d7) (w 0x1f2441c840704d6 0x2b844998c51145e 0x8f43c587910c12 0x159c2ee88ad10e6))) (q (q (w 0x235431386410c72 0x27bc325864f1196 0xce443f84e10f82 0x1fec44b8a0711a2) (w 0x623d80010906 0x9aa241c3b312b1 0x314451787c9080e 0x1e2c3c886091266)) (q (w 0x9ae2b386391076 0x9ec2a5c54b12e1 0x36c31e851b021a 0x25760e48a5292b3) (w 0x25e608381b5128d 0x1a1445e8959114d 0x23e608688f892b3 0x18f428d854b128d))))) (q (q (q (q (w 0x271c5d2454b81b6 0x1d5c3878ba493c7 0x1d6c4fd8c8d1467 0x152c06d863d13c6) (w 0x724418454b86c6 0x272c25686169063 0x1b2441887d916de 0x21dc27984bb0eae)) (q (w 0x25642a588b70b96 0x36c31e831f0d0a 0x256643e836300b6 0x72452687731061) (w 0x25644c98bfe8ee7 0x256647c851b0672 0x152c48849cb8002 0x152e34288e7111e))) (q (q (w 0x1f8c42081f71049 0x108c53641f790d2 0x13d40fb840f042e 0x1fc425d84bd09f2) (w 0x1dcc0a887050e9a 0x36c4bc89930c7a 0x264c4ea87750a36 0xb20fbc51b0a96)) (q (w 0x16ac0fb854b86c6 0xce44e586490b4a 0x12b461241f78002 0x16ac3eb858b0602) (w 0x292435f862312ba 0xc06086823d157a 0x132c3118ab30ebd 0x231411e810d1492)))) (q (q (q (w 0x2b9c1c28775912a 0x139a4e5c95b0a36 0x272c01689d586ba 0x2dfc249884c9397) (w 0x4bc06587cb0f22 0x302a3c8c6850a36 0x101c3c884bb09f6 0x5443a6877d10d6)) (q (w 0x229c31c85670d0a 0x21ec44c88c51142 0x19242d585a5070a 0xce428d81f71396) (w 0x85c34141f78002 0x272e3898c7d138e 0x36c31e810d0d9e 0x1b9e37384ca93c7))) (q (q (w 0xc2451ecc7d1511 0x290606d863d021a 0x36c45a8a538f7a 0x12ac3ec4a5f80b6) (w 0x174033841b0866 0x10120b5c6e702d6 0x15842198531001e 0x17403387d90956)) (q (w 0xc2c1674405977e 0x1bbc387826914da 0xed42718c20859f 0x2efc20282cf0ec6) (w 0x1a5461d88371616 0x5ac0858101020e 0x274c205840d081e 0x22f410b85670bba)))))) (q (q (q (q (q (w 0x36c31e85530d5e 0x152c52f84db00b6 0x36c3de416b8b56 0x2efc2818bdc859f) (w 0x2c2c202c55f0ac2 0x294c543cc3b106e 0x191c0b585130a56 0x297c02d80db09b6)) (q (w 0x140c614416b8a96 0x11262b3844894a7 0x191c2d285531112 0x21f4086854b09b6) (w 0x5ae02d816b110e 0x1d8c546c70f0649 0x2b7606d8ab38996 0x8d4536817712dd))) (q (q (w 0xf141a58347060e 0x5de07d8107107e 0x7741fc837b1585 0x2da409b4afd878a) (w 0x2bf43f0806705c2 0x5dc56e852b107e 0x241c48085dd042e 0x136c2d585a510ce)) (q (w 0x152c324864b01b6 0x136c443416b82d6 0x5ae325816b02ef 0x5ac3f0cacb181d) (w 0x2d861c58a4e82d7 0xd7445a4b69870a 0x7dc0b54b6f834e 0xd20b5c0010672)))) (q (q (q (w 0x172c2bc857b0712 0x5ac320895883ef 0x1e3c18049598002 0x146c44a8775021a) (w 0x44ea8641070a 0x256c4ac816b0c82 0x2902180c33912b2 0x1dd62a582cf859e)) (q (w 0x170c2b98a8d0f0d 0x1e3e10b85670f3a 0x18f402d8775116e 0x20da4acc54b01b6) (w 0x30824eacc3b177e 0x27545438a8d8a62 0x6ac4a349d5906e 0x2752543c1070a56))) (q (q (w 0x2a1c61d84db1616 0x25642b58a411352 0x190402d862714be 0x152c06d830102d6) (w 0x11224acc3390002 0x273c086854d0a96 0xce42a5895910fa 0x5ac320805b0002)) (q (w 0x2efc5d8855e8893 0x136c2a6cb0b18aa 0x2a1c41a895983c2 0x227c1c58a4f1032) (w 0xecc34949d5870a 0x27540004a5f8a56 0xce45b784490602 0xc040b586410002))))) (q (q (q (q (w 0x5ae19c844912b6 0x1b1c3aa8b0908c5 0x245410b86830e1a 0x18f408685530cfe) (w 0x2543da430181b6 0x11263ab87530e1e 0x170c2248a3b17fd 0x22dc32c82170f3a)) (q (w 0x25e2231c63d1182 0x306c41747b58a3a 0x2c841a580fb0716 0x18f431886590f6a) (w 0x1e3a4bcc54b01b6 0xafc1a3478f8c7a 0x2bbc420817d0326 0x1ed448a8b210f32))) (q (q (w 0x1e3c48a86430142 0xc0423189790712 0x42a580db02d6 0x16c4e744638672) (w 0x2f542314643866a 0x19fe086867e88c7 0x109415f8bbb128d 0xf940d4867d088a)) (q (w 0x30f40be83c70a26 0x213c32c867f10fa 0x36c2a584631126 0x118e0b580010672) (w 0x19643c7c3851155 0x228431c897092f3 0x7ec13d49cf83f6 0x20644558979037e)))) (q (q (q (w 0x45b4838b070a 0x25920fdc46302d6 0x28431c82bf1776 0x22840df8aef07a2) (w 0x20644558853112a 0x2f541c4838b070a 0x118c0b5800103f6 0xafc5dd89ce83f7)) (q (w 0x13ec57783d10142 0x214c44a8a4f12f2 0xe2c1c288191156 0xd7432485a50712) (w 0x118c0b5800103f6 0x7ec242887a83f7 0x190a0fdc33908c6 0x1e3c1ae83010ad6))) (q (q (w 0x18fc32088931182 0x5ac000833903f6 0x1c1449e8a8883f7 0x2a4448a82170d06) (w 0x4342a585530a26 0x15ac51e44638612 0x16c4f1839908c6 0x5ac19a810d0612)) (q (w 0x42a580db0c7a 0x2b2c48544638672 0x154e26d88b4890b 0x240407d821715b9) (w 0x5f415f855b068e 0x284289879915de 0x192c2a9846d078e 0x118c5ea84850712))))))) (q (q (q (q (q (q (w 0x5ac00083390a96 0x7ec3f0446383f6 0x272c1a0446388c6 0x11b6086863d0612) (w 0xe2c41780d50f1e 0x242c460823d034e 0x118c31f864111de 0x7ec0b580010672)) (q (w 0x21f4183892c88c7 0x18f457785f50652 0x4d436089c7109e 0x205c06a802d0356) (w 0x2cdc41981070716 0x256c44386590c7e 0x5ac0fd84631126 0x21fa0b5c0010672))) (q (q (w 0x152c0b588c3059e 0x32320d5c3390002 0x1d5451184cb083a 0xc94382870d1276) (w 0x18f4461887f042e 0x36c19c854b0a36 0x19120fdc16b0002 0x18f4373890500c2)) (q (w 0x11e45a7446381b6 0x6940ce82b30a7a 0x26c23180fb06a2 0x2ca4514829f07aa) (w 0x1dcc4c987db103a 0x198c43b88d10d0a 0x230c43f86310cb6 0x19a42a1831f10b6)))) (q (q (q (w 0x152c3da88390a36 0x153a242c8cb01b6 0x28a4539881d0112 0x20c43df86b1053e) (w 0x1c3c36d87710d2a 0x40410882150d92 0x1e743ab89910216 0x13cc33284bb12e2)) (q (w 0x36c31e885b1186 0x1d443d240898a36 0x2b416485dd0c0e 0x5cc0ad8b2f08f2) (w 0x42c08081a5033a 0xa7c04d846301f6 0x1f6c40e8b291452 0x1a143b983cf1326))) (q (q (w 0x23442e185d30ba2 0x121404488770cce 0x230c43f81fb1196 0x6ac456831f10b6) (w 0x152c3da88390a36 0x5ac00080db0672 0x25402588d08113 0xc94050870b0bde)) (q (w 0x28ec40e8a290722 0x85c3ce85c30892 0x28632c863d10b6 0x13cc25185d10ccd) (w 0x1ed44b88839114a 0x144c45240ad8cb2 0x1092056c7b5015a 0x83c354857f0b3e))))) (q (q (q (q (w 0x199c3ce817908c2 0x14ec251867d0ba2 0x41c41c88a507b2 0x196405088cb015a) (w 0x6ac456808911aa 0x18f418f816b10fe 0xce4000854b01b6 0x28610b8ab28113)) (q (w 0x1284441865b165d 0x20e4336855d092a 0x18f405085130a56 0xeda056c0db0ad6) (w 0x1ebc4b786770616 0x56e2b389e712a2 0x85c0ad87050649 0xed20adc5dd0c7a))) (q (q (w 0x18843298a6d14f6 0x1a64390840d02b6 0x85c2b389d3081e 0x16f4280863d01b6) (w 0x2b40858101020e 0x274c468840d081e 0x136c32385670b56 0x230c43f82170eea)) (q (w 0x42a580db0c7a 0x5ac04488c90672 0x127426d8560815b 0x2cbc0d481bb0fb6) (w 0x141c55085031506 0x2aea0adc8c909e6 0x5e646581738b4a 0x5ac04488c9015a)))) (q (q (q (w 0x132c3ac8572815b 0x85c3ce85c30ace 0x152c06d863d10fe 0x235432c83390002) (w 0x23240bc816b015a 0x10020ddc16b0112 0x144c5488a1302b6 0x36c31e885b0376)) (q (w 0x22419c80010a96 0x5ac05688d50cb2 0x43408386fa8377 0x404480ad0376) (w 0x1794000408982d6 0x2b60b58089112e 0x12020ddc7cb15a1 0x2b2c46441fb9836))) (q (q (w 0x28bc0dd41fb83f6 0xede342851b0996 0x232c1db81731191 0x2b40fd86190c72) (w 0x225c50388d10002 0x22b2056c16b0112 0x2b407d810d1562 0x22444b885b0002)) (q (w 0x2bcc00040ad82d6 0xf6c50c41fb82d6 0x29ca200ca91076f 0x10042898947071e) (w 0x40fd87b51072 0x2354044889710b6 0x25c20fdc16b015a 0x56e279815b0a26)))))) (q (q (q (q (q (w 0x2c2c28981a9128d 0x136c0ad8883095e 0xe3c40e80d5140e 0x23240b986591192) (w 0x56c31c817882b7 0x225c00081fb1192 0x5ac05688d50112 0x43425288ac82b7)) (q (w 0x405688d502b6 0x2b60b58089112e 0x101c3c888610975 0x5443a6877d10d6) (w 0x2354342851b0bba 0x232c50785670c72 0x69c32488c90b4a 0x21fc00080ad1516))) (q (q (w 0x234442d88c30672 0x5ac0448897140e 0x18424584548113 0x4e42aa8711163e) (w 0x1dbc3b186c901b2 0x2b628d84cb1276 0x188451786850375 0x281c52484cb11a2)) (q (w 0x23540d5897b0a36 0x21fc11e8a8b0c7e 0x1904456810d0672 0x56e000816b0112) (w 0x2d9a0bcc0db08d9 0x1f6c362806715ee 0x6ae0d481df026a 0x2cbc29884a709d5)))) (q (q (q (w 0x136c0d58bbf1616 0x207406a8a871072 0x5e444b8a07071e 0x8f4086815b1192) (w 0x190446a88ad1516 0x224313862b0c7e 0x40b5887f1186 0xe1445140018672)) (q (w 0x306c1c588268113 0x2afc403863d01b6 0x45aa8001119a 0x16ac3b9891682b7) (w 0x222c57e86490fca 0x36c3c088b91086 0x2afc403810d020e 0x56c00088cd10da))) (q (q (w 0x446680890a36 0x11141f2805082d7 0x210c590898b0cfa 0x21b408681071172) (w 0x14648f865901f6 0x1440d5cabf100d 0x4466815b02d6 0x144565890280a3)) (q (w 0x1e042a540518002 0x22400080510356 0x240a028c001119a 0x4325805109b6) (w 0x162c19d867680a3 0x1d6c3c587c50996 0x5ae31e819882b7 0x16e428d815b0112))))) (q (q (q (q (w 0x18fc48f85b70b6a 0x157a0ccc6411172 0x210c27984db03c2 0x1d34289852b0976) (w 0x5ac070802102b6 0x16d42dc863d0612 0xe2c41380890b6e 0x247c45c81991206)) (q (w 0x2334028863f0c82 0x19fc44940018002 0x2f6c000402190fa 0x1a0c2b784bc80a3) (w 0x1d8c3ad870f1322 0x36c31e810d0996 0x5de2cb817682b7 0x5e448282570d05))) (q (q (w 0x66606d863d021a 0x87a0d5c4e10fe9 0x2bbc196829f0436 0x43c3f78a4b186a) (w 0x132c32a841f0222 0x1c3c49d87af1446 0xbf405e87570e9a 0x1fcc407880b0a36)) (q (w 0x18fc18f8be50612 0x16542b3863900b6 0x164c32781ab1902 0x14432080010b2e) (w 0x202c65787f6817b 0x165432780bd09c2 0x193a05ec0010b26 0x164c05e81bb92d2)))) (q (q (q (w 0xe1401a40bd8002 0x172c2bc857b0712 0x138431488051016 0x164c32782530b32) (w 0x172c17e8cb0806b 0xfe417d87ce83c3 0x2f120fdc1a90386 0x15443b889911476)) (q (w 0x2fcc3f783bf03f6 0x13ec0f0880b0d0a 0x146c112838b0fda 0x1fcc3fc880f100a) (w 0x193c320863f0c52 0x193c01a81ab09c2 0x2f402880010b26 0xd600085930376))) (q (q (w 0x21f41c288f910f5 0x2f6320863f1126 0x18fc178866b1181 0x1e5425e41fb8c82) (w 0x1b2431c8b6112e2 0x132c3ad89910ec6 0x22ac44a810d0a36 0x18fc05e81fb070a)) (q (w 0x14401a85970c82 0x13fc63b40bd8002 0x164c327817702b6 0x5de57f889e82b7) (w 0x2f42a9815b070a 0x42c985950c9e 0xd402886410c7e 0x22dc0fb88bc817b)))))))) (q (q (q (q (q (q (w 0x164c18f854b0332 0xa920adc25300b6 0x22ac605851b037e 0xd741c2863f02ee) (w 0x18a42cc815b09ce 0xd5c659415b8c82 0x36c31e810d0612 0x7860f0864e8333)) (q (w 0x66443e81fb0aa5 0x164c327864100b6 0x14401a80bd02b6 0xe1445041f78002) (w 0x206461a869e83f7 0x1f2c56886190716 0x132c3ad8a2f1322 0x136c44f851b0d0a))) (q (q (w 0x4b431f88a71156 0xe1408685930c9e 0x164c4ad81fb03c2 0x7dc27386290002) (w 0x401a80bd02b6 0x234201ac0510c82 0x165c2ca887f1636 0x1f0446540bd8ff6)) (q (w 0xd400087fb017a 0x5e45038896817b 0x166411e835d11a2 0xd4456805b0002) (w 0x56e05e80510c82 0x281c464866b112d 0x42ca88d118c2 0x2f40288641115a)))) (q (q (q (w 0x5e601a815b10fe 0x17406480850265 0x225c11489bd0666 0x132c3b186c90332) (w 0x232c63088c90a36 0x4340ad887f02f2 0xd446a88ad017a 0x18b431f864100b6)) (q (w 0xd6000859300a2 0x2742028c5931555 0x1c4c3ad83410b0a 0x434184835702d6) (w 0x192432088b90112 0x16dc4668051100e 0x42c980350b72 0xd60888a5e8003))) (q (q (w 0x216089823b1491 0x15f201ac3090069 0x2e62044c579045e 0x2f628e89910922) (w 0x2fe20adc07f13c9 0x1824156416b8612 0xc2410b87170de2 0x279c4a886d082f3)) (q (w 0x1c1449e876a8333 0xc24146832900d6 0x1ae31e823d06aa 0xc920f0c4a91421) (w 0x141c59741f78e0e 0x15bc19241fb8a06 0x1d8c3ad870f10b2 0x87e2398a228437))))) (q (q (q (q (w 0x2d4c3f88bcf1919 0x25443aa87771446 0x251c382870d1276 0x18e410b80db064a) (w 0xd7c0e586890a36 0x24ec4a8821e845f 0xc84195869b0e0a 0x255c08783090c7a)) (q (w 0x184a10fc51b074a 0x165c16242578566 0xbc626d890a854b 0x2c92190c5ab1361) (w 0xcb631e80db0396 0x132c25d803d0d79 0x1bbc49d8755006e 0x18f43c3877d0f0a))) (q (q (w 0x146c344832d06be 0x18f451984ba8673 0x5e436f43e581b6 0x1fe4231c3a50893) (w 0x1d9c45a446d86be 0x165c61544819036 0x1c2c2e18095090b 0x85c192879d093b)) (q (w 0x129632c84a38c7a 0x13e427a84931445 0x38c3be83391276 0x17c4308433981a2) (w 0x95a273c497094f 0xf2c0a04257857e 0xe6438443cb8de2 0x28407d813106a2)))) (q (q (q (w 0x8d41c98165087e 0x37413482630516 0x1a643b4879b16e6 0xc2c1f28845168a) (w 0x1bc404a803b061a 0xff4207885f1276 0x1974382870b138e 0xc944e986310ca2)) (q (w 0x85c2cb85670946 0x41af863d07d2 0xc040c340a181b6 0xb4c378826281bb) (w 0xa3419389f10e16 0xc2411e817901c6 0x189c48f88c10946 0xd7c31e864713ba))) (q (q (w 0x165c10b805b0002 0x2772180c4e1030f 0x328c180891509c2 0x61a06ec5ab01ba) (w 0x192431f891505e2 0x308206ec0dd0b56 0x199c286850509ce 0xce451484850b86)) (q (w 0x18f442b88b91036 0x165c10b8c1700b6 0x118c000835f0946 0x11b427086470c4e) (w 0x16ac000835f045e 0x1f8c0648372830f 0x138438981cd158e 0x1b7c4fc80fb021e)))))) (q (q (q (q (w 0x8f405f8805051a 0x21041678309074a 0xf40c3890d116e 0x402d835f0d12) (w 0x11b42318480830f 0xd7c25180db01c2 0x271c0b543018002 0x1b7c3b38713104a)) (q (w 0x240416783a5100a 0x189c180890d116e 0x3742d581870c92 0x18f41af8ae900b6) (w 0x182458640dd8002 0xed452d876f0ebe 0x274a0b5c6950006 0x13e40b58219081e))) (q (q (w 0x914592810b0202 0x159c2cb8639128e 0xfbc4ec8a7482d7 0x2aa0c3c3a513f2) (w 0x12b41b982ef0136 0x61c0e687d700f6 0x19cc41a88191452 0x44c087811109c2)) (q (w 0x146c34487f701f6 0x41f4897b017e 0x18e444c88a310a6 0xc844558177112a) (w 0x2ba444a8359047a 0x406e88a10b2e 0x261c51140ab8bf2 0x37635e8045168e)))) (q (q (q (w 0x2cf2034c1cd00d1 0x5de2cf85cb0c52 0x2c543b5839b005d 0x84410a86f50dbe) (w 0x18f425d88110eae 0xbe11e830906be 0x2ac10cc17717a1 0xca453d892a8157)) (q (w 0x36c31e86b5059f 0x18f4167865685df 0x31c39142cf8612 0x3240a1807700de) (w 0x224c05f80fb059e 0x191c4ee862b0c5a 0x6ac40b89c51066 0x5c44e487ff0fea))) (q (q (w 0x4574887d0612 0x2204016888b10f6 0x294a063c8890b56 0x31a167cbbf1616) (w 0x2ac57d88870432 0x31e0fe8c0c8157 0xab2180c4631169 0xce610b88c10612)) (q (w 0x19121f2c65b1851 0xe40ab443f8e1e 0x734377893904d2 0x11ec2638a450ec6) (w 0x166c16f851b042e 0x73 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139094127206464),(1,2531769444516546252675979575209085394022471273033167323140),(3,100066162565253),(4,119860593524869),(5,6752283043033209102486),(6,9076622340864383107224),(7,119860593524871),(8,7121298995897762578577),(9,119860593524883),(10,810728206269186100),(12,89464347826477860678443013),(13,3434404604424254153563074486997713356115222534),(15,15099961385),(16,42040527181231767026870404765383458841),(17,521333856346938778160903031958348875096130),(19,972865490711134341),(20,1044931881915957381),(21,8744801651410700206278),(22,11274756136),(23,144296340790624807236321876670982706765844),(25,8560316189676816998536),(26,38386641791565406776238111),(27,6937316976387446558893988303372295),(28,6428530769336586513921645632952817529175648360147736865161220),(29,125731532258722362635223047),(30,572010483352510495),(31,127553549811736),(32,316947711304182156519794802713),(33,1643850149081956356),(35,6378185216848137531824739544412514285349609876363106245214233),(36,2941225),(37,13134604260167631282212),(38,6494006103054195196039),(40,1253481),(41,272378244440588174445091561510),(43,13826056343),(44,8412535052260882022553),(45,1491011),(52,653661659592031801468912713732),(53,21103644626021654308784690456225316884),(54,972864940955279495),(58,7674638256169058181253),(64,761166618121920564),(66,232759326963668714167399161863),(67,972877036053012613),(68,626467786025566774630070681732),(69,1531345377126187028),(71,626459623562386836869090517128),(72,9076653868811560534184),(73,9408839382822892593309),(74,3481957),(75,819754098428919829),(76,574467049602952806670441521288),(80,2821379135872915545490021934496305315391545369),(81,14966907014),(82,11601851323298928179294388378028403746622759116806),(83,8892402627796626907281),(85,9335137967774550917207),(86,95792573233500767248539132709273046566601820809117717),(88,819740904289386517),(89,92918933880856),(91,1026913079789002789),(92,5071211535724598421478847825551515),(94,6916581478613943833437058046877713),(95,314466089676631050460212944918),(97,4685909891719199383577),(98,6235476935654840655937),(99,5152358512855799896663529763373182),(102,8560316189677420871812),(110,1416238893856344239888835572439649654946308100),(114,28319895109264641381790909916839606787286159786005),(117,2832442395853313397648931940276266453512192025),(118,1148557008301318303),(121,1557204807516076491448916788636731474002258613981445546008),(122,92918933823575),(123,5152358475071813026768398068391961),(124,1139548160853319900),(126,8052809885670516225224695043317785),(129,981897982156251301),(132,14647012062339038109700),(138,163424406791147737239764647940),(139,38690312209625145355517990),(148,871548477452536442068228317201),(149,972891881875767367),(151,71282447736864191190079033402181492757),(166,16510165145),(168,8377088291052830543897622483763287),(171,19948161548430509430849540),(172,631425893153955227431465058328),(173,127554691555481),(174,130870905739043096184111142),(175,7969862720892540469396),(177,16510754985),(179,19948751844240868136501252),(181,784717044767007117996897069626881335648345730637405298708),(182,172882219891462712570809923065189165867033),(183,1445708811263516697),(184,29319698144460635768266777),(185,16510656737),(186,1062977070777794597),(187,9335165022911514181800),(188,11474329708199722524713),(190,9408978994412750389408),(191,12655042965143426940990),(195,316951036920110765473664385056),(196,34986122849208829504444507251066415212278097002502),(197,15570288694),(198,8892393620597305114799),(199,96718788372538105765756957),(200,792320314347832162433081090065),(203,67405731727066671241920652),(204,124826313813712613996740646),(207,871548476862218111512295505951),(208,556719234295341803844733341544849883586564),(211,15100870713),(213,119308286230552),(214,132506252460192),(219,871548175221081539510446317585),(221,15570042904),(224,190088477479989806085072850169941651072876342741229593),(240,1139543212245655728),(245,911162558709727164256689332265),(246,1148555360040894670),(248,17114603673),(250,262473514794756239832709087236),(251,1265542285173751828),(252,4989789694795478801905753528647700),(253,9335065932723052347456),(254,1013430876934627488),(255,305313539461230173126864094630308302589052386602893362),(256,103367843486943064869183567),(257,9372031486712591286446),(258,10957888428130131394596),(268,1139543212245287080),(269,103669263303121875371466772),(270,9335083949867857633392),(271,6428530764098564645722244889863460191030109262314261977399302),(272,140204713033950),(273,6678482521300979605556),(274,9335097462319832473769),(278,2596366326361660258415667480543252),(279,2576116112871395935117466170368025),(280,1026915284316102788),(281,1026919682631049348),(290,316947712484904400870336364564),(292,855784545857036423),(294,11363649243757330972713),(295,95668787273862),(296,100067236438150),(299,1085497268139057319),(300,1080943079768596521),(302,115457138711697588155506750),(309,172882219891470141420303500869939073835049),(310,1032518461159475459337096822837),(312,5152358512554121880115829651734681),(314,1044931881915941009),(316,262472305979671133941301526556),(317,232759326963668714166191071252),(320,859426470521900662653479306350487551731764673376720211812976158777366),(322,174245675589258824015186471433742116454425),(323,564555368043046983271384285271),(324,102266259734690),(326,3247018800930479292423),(330,31435687268183406276821014),(336,27038962371683996419969558187436301742823174094852),(337,886458763716527409739390640166),(338,35062833720438519711047721),(339,1612345847780466735),(340,11437233557518980341775),(341,1139533863174537280),(342,7261835529137998185228618292338724),(343,1878054376833458205),(344,128452426897000134244352014),(348,1139542109512409250),(352,1148543256016715800),(354,287234733948715480448282042409),(355,869294244757758097),(359,626465670110189492458883375144),(362,124825870961220765738262566),(370,869287647687991453),(371,837766848812695697),(374,1085473625552068770),(375,95790654878785048583605599319687995093412029833355287),(376,139652540383328),(377,418462120584409463764223008789),(378,1085469776657326242),(380,21270224056089493010815649794511601672),(383,132502493905041),(384,4543710399779395500832915309633577),(385,314466089676631053209595994153),(393,32704555888273756857168882846982243626494988435460),(398,2352977417767153582150290294120468),(400,2089201),(401,1144046261780881473),(402,1387139475112755220),(406,316941969976585270537650348057),(407,16576921686),(408,316951037510582239310199111718),(412,7261835575384059684776721256980521),(418,2576138397908092222693037859717142),(419,104465886920854),(423,89767464909768833163198496),(435,1022632168480830251131166187558),(436,15385134030717125541914),(439,15571099801),(440,1008926177124515936),(441,7969709596305985274001),(442,77078245453457084787196063),(444,26599578017209840302194695),(451,106114550349981),(459,316941969976585270539126571030),(462,11693273235045619500334933902062159304159882584084),(467,38689205287875584846962705),(471,9297726496392966553624),(474,465523892125557326703118934011255638245380),(475,9408978993313104543903),(477,63477086921929593147719996805176737822),(478,869299743725289634),(479,869299742987010207),(480,1148524020670759074),(484,7969862721992052097160),(485,70618482840465232215549145319133724708),(487,860288145685758111),(488,1148522920622260386),(489,631424986976153428354602909855),(494,631425893670432554441829171358),(495,174243349318581647217507659110908426584096),(496,2353009594838520271164598061924372),(497,628947895979253461895951335572),(498,9335183018066892357672),(499,911162558709718157058575302673),(504,9335137996364337029282),(507,2150098843603716468584700197396484),(509,17114734808),(512,77078356160941473192493215),(513,887298196832829572),(514,5132006769844903939268511184183350),(515,107598678058756990325563397),(516,26296719373020321737318425),(520,1459221259950268420),(522,972865490979594373),(524,125358017388676),(528,25994783133581884581265412),(529,11693429349792574066176660350508370931960926068740),(530,131957436039342),(532,138554639720574),(533,140204712902846),(542,95792573233500768411877325111372928599170975896346644),(543,71946818293835832885486047006059298822),(544,15053020595190753755202),(546,1148557009710866622),(548,3726521556856243396649),(550,2292182188181463838263381710028846),(551,96718788444595699803684905),(552,316951037953344627276448981062),(553,500916914047728736808634654312452399169564),(554,2150158270771006118223683948429316),(556,4549852937414294849610095199145540102765690928),(557,9372085499664435781725),(558,8560316189676816892036),(561,38387121307832131422429225),(562,8449424030210194456708),(566,450656118166951669994195591192),(569,67798375982450341819159346552366448702),(570,9408852879870630625310),(571,31435797993686594795110436),(573,548888),(575,139654017376430),(577,38690312097027455539666975),(578,13134604257418381959204),(579,16108085391),(585,262470492369517728869279481860),(590,11401155254442642448420),(591,72845418376549429549342860),(593,626473221468766983868796706836),(594,631425888320273215940274233364),(595,8892393620597372477615),(599,631425893006363295082123821237),(604,9408979023552426246306),(612,139104396026076),(614,772464563785227007231534654835895321871940247899477278724),(615,1860043827285901350),(622,1085491220019675289),(630,1139534415280054305),(631,3246933232537425035284),(632,11474451344426015637566),(648,869299193432563872),(651,119688342092277903713206338),(662,138553096519884),(677,92362802372633),(678,76472860098334950895640628),(681,119309226213430),(684,1724930340235698198),(692,68916741526723104842367124),(694,693273021577870709375000322068),(698,11693429362042739417302354455190497376700610019334),(699,33853944681723146380099628),(705,8194885800189954724827150770577440),(707,14905446628856175190060),(708,762606126775057607192803090452),(711,13208364209914352427049),(712,96718788507646094184210480),(718,3726494534708589101097),(724,9335083925128846000281),(733,21270224078383294382401949328417882153),(734,15089828501747556081668),(735,18777495616067495222851165422361100332),(736,1008905282778824725),(740,1540282755445891094),(746,104465887043734),(747,1900727),(748,76171219038349435975631020),(752,13208377720715113586735),(757,13503584177088541343790),(758,9408979023553701355727),(763,139654017433774),(766,980486596373007170792585642030),(768,1900633),(770,92919202562076),(772,3481959),(775,911162558709718157057434591273),(786,1945622117018779698),(793,8892375602351109079176),(794,1031432078955454612),(795,14905541226988472623148),(802,51177630859696522371364061689178914822),(816,13245338775502938030142),(832,140203706269886),(833,1387138925356941337),(838,232759326963709247112526110740),(839,1878064822462644244),(840,1769950938648330244),(841,232759326963695736315254816790),(842,1787965337157812228),(843,15237249312708716838931),(844,1823994134176776196),(845,1842008532686258180),(846,1135007172259405847),(848,1612356293946572838),(849,316951037768791600552099635238),(850,1445719258235076628),(851,12581251468754810495046),(852,105565197295772),(854,3350793),(855,128105319268406),(857,119687567288493311217205314),(859,1134994527540666500),(860,163423802254450952530827460612),(861,3318037),(865,3449113),(867,3514649),(868,3547417),(870,1387139475112869917),(871,11437373172956055117849),(873,12618009843965538787359),(874,3416349),(875,30225949706249592599789572),(876,3514653),(878,972865490711109768),(879,11437260579666835972137),(880,231981141728482844655400983932343267865469223761395716),(881,1008928926910234782),(882,93694038668630719478358041),(883,232759326963668697672845525000),(884,1148557008100360354),(887,3547433),(888,3481897),(890,3547447),(891,1384537),(892,1783483730447679532),(894,972878135564640391),(895,1876193),(896,14942340130748496445506),(897,3726494534708589043732),(900,160950945523577515915509760020),(903,3547445),(904,106390195001530327132381216),(906,3137847),(909,15975159621799385645094),(910,58492968715571784309974352511724281888),(919,3547457),(920,15100879001),(921,8412530547011919970436),(922,1540300898059345990),(923,1416241615782932043631107450749210249950052372),(924,3318085),(925,1540279456911253511),(926,1026940575633997924),(927,864771401797632064),(928,1148524020133937318),(929,138548264091780),(930,1143994578694602878),(931,1080983771162443888),(932,92363339276341),(933,14093884491595489222687),(935,102767992528881949518528532),(936,8458012419329406896811272648671238),(938,3514709),(942,3449175),(944,257518127749439373908791050262),(946,386578382959305069783817477890380000296977),(949,11437373169657520111635),(950,80273342496854),(953,21103786585559532746109741331061571601),(955,3514721),(956,9408843892471176093750),(959,9076667379610442653856),(961,15100993689),(964,8855256897381701705751),(966,3449191),(971,35062243366081365715222548),(974,5132068671074418705631883152359444),(975,1008886589873487968),(979,316946806270231605805400326182),(980,3481969),(981,586818641307416736232219516969),(983,1860053724098740274),(984,34155880939179279707873318),(985,15237433991633413005337),(986,29319698144455686355099668),(987,11474167581911739138080),(988,26296534901074886576562205),(989,126034354072493372568150057),(990,454893802491289620),(991,419247152002633911266214393359404347064326),(992,1876121),(993,8412530547011919970441),(1001,725163654659670032),(1006,9408852906269245431953),(1016,186922882850869),(1022,140204511576254),(1023,240186967199421528763531673631),(1028,123314603042287727235702850),(1033,15053034108739421585474),(1044,17614319630945720442027993338986151940),(1048,693275741697817789794676277265),(1053,13208440776057900425257),(1058,1012738318540036922087944896516),(1062,1612358493171130438),(1064,84628054247701536751951879),(1066,14093884491595690549279),(1068,1878049427688955924),(1070,2596428233036211820100495746727953),(1071,36876517584254843809579028),(1074,38387453493345594139607071),(1077,881516070945971054201803571277),(1079,17114734821),(1081,1612349146516611113),(1089,9335178533160573698252),(1094,95791294341508688866411801660249356561802169503916055),(1101,1031423831812767891),(1111,9408979023552627327135),(1112,9408663734191759048854),(1117,732894659248564768110910160904),(1122,1080962875139153972),(1127,76473450452714096398680092),(1132,1144014365272825887),(1134,2352974934330845912435841193730068),(1136,35062058795057287434330132),(1137,1499289),(1138,140198672515126),(1140,1148524019664150688),(1142,118758531121192),(1144,11437553313092724842521),(1159,3300664114626700120080608254662740416550551556),(1164,2007197752083061805342928082900756913262354436),(1166,123156644495414),(1168,11363649243757330931732),(1172,96718788228417969417609245),(1173,1540284404780949583),(1174,1148557005482770607),(1175,855784546461016217),(1176,1148524020133961878),(1177,3416421),(1178,107901352276055761768742960),(1179,15369429145),(1180,89464680070542517336350758),(1181,3383639),(1182,3383607),(1183,23112782493449361044531350868627025322245326315540),(1184,84628017358724685541613588),(1185,14093884496544566616126),(1186,26296719373020321737285652),(1187,232759326963668701521337565204),(1188,11437535302542707580950),(1189,1107986125795221654),(1190,93694961032856553415680031),(1191,2596462899286320620911296640319520),(1192,3383679),(1193,15053020599040051101762),(1194,9371707185203189588094),(1195,2596462894450396080603087229083670),(1196,9335065917328144457780),(1198,693275741697817789794676293649),(1199,14093889002893241729086),(1200,1134995623226376222),(1201,8302007698110253547656),(1203,1612349146718314566),(1204,14563409944),(1205,1769641),(1206,98966314582056),(1207,1612349146718314534),(1208,35062317171089653530542100),(1209,1866120348840465588042324057948172),(1210,11400664334043095433264),(1211,14496546928),(1213,3894673308481768392368518821478425),(1214,2596462902913688519698325548236832),(1215,1139538264443289805),(1216,9408663727593816768563),(1217,123159798612008),(1218,1135039057156775977),(1219,2941271),(1220,13134550210372348321833),(1221,1148518521434792086),(1222,118757859328030),(1223,1148518522240098454),(1224,3416405),(1226,128103306002456),(1227,316941969976585270539126882336),(1228,99517749108884),(1229,83566373601304),(1230,11341840408),(1231,1974488),(1232,9297848146915528572982),(1233,1134991228535906436),(1234,57224229401059508283536848458733163711289183719094142176745455924973102317574),(1235,92919873962117),(1236,1139546499706175516),(1237,227807566105550905620778090504),(1238,57429843203460139597349006),(1239,8449478080004202184840),(1240,2089192),(1241,2596462900193605457090606491222064),(1242,15571026103),(1243,14497013929),(1244,9334863244897672167445),(1245,1769655),(1246,9335097462316812542088),(1247,1148524019664019609),(1248,2596435659165068793347233986904084),(1249,68915449876284992429301785),(1250,6198831172421740118044),(1251,3416373),(1252,3579064702804680941597),(1254,26598877040946585889177620),(1256,12617969311017995788313),(1257,287233524912201908171026235412),(1259,824254950418931862),(1260,3137857),(1261,316946805937996529653279621140),(1262,17114661080),(1263,6641553030194527731764),(1264,8892375584755768656008),(1267,3383655),(1268,76473450452706948768088221),(1269,1416255228739326449763992827036602632985690116),(1270,1819512527466643500),(1271,2089176),(1272,3456759796463270525362247087982890508338905092),(1273,8302007725051375820960),(1274,689133764974657566),(1275,1085473624411127944),(1276,316951035850159076251772698656),(1277,1540300898059345999),(1278,53198639728292136364343429),(1279,972865490711134353),(1280,93696436785893249061896230),(1281,2793769),(1282,2531625),(1284,38387564160299237917401120),(1285,21269757464108379263739997547835686920),(1286,1144037465621381275),(1287,1148557005482795170),(1289,1148557009711120606),(1290,2292187139941215097370564656316460),(1291,38689205319405180285083677),(1292,139100369043618),(1293,3449129),(1294,11363716797751875772452),(1295,93694961046367352297668639),(1296,100616253898804),(1297,12618144956902229598278),(1298,11437260579666835972134),(1299,11437274089915827929119),(1300,139099899183261),(1301,19275996696640531701629421660118761508),(1302,314463369556544345255868309524),(1303,3514711),(1304,1400671167065022486),(1305,12581134352622161305620),(1306,732894659137843769623208861734),(1307,17614096576439003012277372519050453031),(1308,11437553318590417379366),(1309,1531277205525930013),(1311,9335065933273478979741),(1312,17614299403014243969043834389559320601),(1313,2596435651003860239722608381394964),(1314,316951037030912844700194488352),(1315,9408852908468805558429),(1316,232759326963668714167399137302),(1318,871548175221081539510446325777),(1320,38387674854289324141756436),(1322,93696436785892698970439705),(1323,38386641647448567889256473),(1324,886458763938104515254779568166),(1325,14610298737421724516418),(1326,9408924951217087725728),(1328,1144053405720756252),(1329,93392766444406249623814152),(1330,38387490355314592152240172),(1331,1080949679992283157),(1332,819754092590473241),(1333,4685941417467823382590),(1335,262463237744544753136515039236),(1336,1148524020133937302),(1339,257521150100958464220858728473),(1340,15385107028362761183300),(1342,17281748935912820717348933904443293704),(1343,217903743633599948705191215126),(1344,262472608211071987802104184836),(1345,287229897654938536393492840468),(1346,287229897654830446153943908360),(1347,314463369556503799115192410132),(1349,864791195288018969),(1350,68010305529033451176714294),(1351,2596366326361438861457985946959892),(1352,1148557009710989502),(1353,1148557009711120574),(1354,11437841544018766643222),(1355,819740900598718518),(1356,693273020434118520414937350149),(1357,9371635111113523732534),(1358,1144006670839177256),(1359,97021019827456608211435552),(1361,111229993524735999197642800),(1362,138548934877277),(1363,16510681241),(1364,8301904124665948029087),(1365,1900697),(1366,96718788228417968478093329),(1367,1400667868462891030),(1370,98966247776308),(1371,11474397262193998839828),(1372,2596309380212937400788363063328790),(1374,1860038329056813078),(1375,2015385),(1376,38387564128774039586201629),(1377,869296994543485073),(1378,16174735529),(1379,69288037739146501298677962030723514374),(1380,1148557008100057247),(1381,2015457),(1382,1843383),(1383,9335160487422828232727),(1385,1013430876934242399),(1386,123314603042287727034376258),(1387,86871620378757),(1388,72544367589844176610787472),(1389,2810153),(1391,9408965512753745215647),(1392,576938091432193553381248516127),(1393,16510656728),(1394,1031421083033845924),(1395,2015473),(1396,1974455),(1397,8412426936178380103767),(1398,16510623897),(1399,139101174349986),(1400,7969808689242353901701),(1402,13577380161132121882672),(1404,139648580722783),(1405,1974497),(1406,9334921796641302503569),(1408,215421516141055859897210675204),(1409,7121267467951591915677),(1410,3023129),(1411,108505778278851482113851423),(1413,1139534415280054432),(1415,12952715316),(1416,39880004246396683026209662867618709536),(1417,38690312137562053356797984),(1418,11437274090465718059055),(1419,9076667379610442522774),(1420,11437373172956122243091),(1422,555399311443214344427040748572495107866656),(1423,106390195064580722116984864),(1425,314471832406320128970423771156),(1426,316947712484917913868308840468),(1427,3456759796463128548495021526298933375638061060),(1428,725166955476254736),(1429,13208337185018053320745),(1430,115457138711697588155244575),(1432,11437535302542707580966),(1433,9261373516625682489504),(1434,1144034165945630846),(1436,8458527408431780868292013197697044),(1437,1112516666678870180),(1439,5152123266465381822184294969679892),(1440,1639371844329504817),(1441,2596462902913799200162767537045536),(1442,13134604256868827963428),(1444,316951035850159076251974107158),(1445,84628054252205136379322373),(1446,9298028290349524762676),(1448,12953493532),(1449,1720445434923409502),(1451,9076667379610442629270),(1452,792320314938272089629532815377),(1453,139104999932013),(1454,7748752017072907259816721550794784),(1455,2941239),(1457,12544308438262710738963),(1458,732891939054749633958316810245),(1461,17281748935912820717339926705188536328),(1462,6896306497557074566937116013543428),(1464,14093889002892771704891),(1465,14905446628855839596585),(1466,93696436884972440863948831),(1467,1612420065218281510),(1468,119860593524822),(1469,15975159621799385546774),(1470,4259616578594857141790073091914923799635935276),(1471,14093889002892771942487),(1472,13023977846617617973310),(1473,2089113),(1475,12617982822367774367769),(1476,262463237560108839246212947972),(1477,108504929485408270180204552),(1478,1612344197237891113),(1479,11363446580124294914068),(1480,122408425186410819356295234),(1481,9335178533160036696237),(1482,1876184),(1483,15975456864322661515296),(1486,1842008535035191302),(1487,1868003),(1488,8560316189677488537798),(1489,15237289858851003482134),(1491,15385107025613981720601),(1492,1135039056150536257),(1493,1135039060378656865),(1495,129662016957052695708631072),(1496,9335065932723052249140),(1497,1139510773430009884),(1498,9334872255941527183414),(1499,13245041498890371907606),(1500,77078356160951917277864093),(1502,423386197420056601),(1503,1013428677307007135),(1504,14093889002892973293630),(1505,2596462902913909939176202228424754),(1506,1139516818797789208),(1508,871548476862200096563560718367),(1509,21269940117222110898395189689482346528),(1510,824256600089026713),(1512,16510755045),(1513,981897982155882520),(1514,2015461),(1515,693273020434118520415205924886),(1516,693275741697858329887904022548),(1519,95792573155441352243269014349907001301466659963420678),(1520,2015401),(1521,9335178522162974015650),(1522,1384601),(1523,257522055614587429940934025224),(1524,71335183677961894102401192),(1525,76472970373431441928667166),(1526,316941969902780279292264947734),(1527,12987079838376353341469),(1528,9408695262138332397718),(1530,1499305),(1531,2015321),(1533,1499225),(1534,8377402727822808944895961646686246),(1536,76775091584778102184861822),(1537,3210026233041367834649),(1539,792320313167200005470195867671),(1540,9408979023553700946079),(1544,56494542842845254061162640242181898260),(1546,4560924392418039826201839283701726798888091654),(1547,38386973837479376276856861),(1548,1842008533156143110),(1549,287231408812213053030693781524),(1551,5152296605274111090764729423413278),(1552,981897982156128310),(1553,12148039828),(1555,128453091209504457738747952),(1556,981897982156013608),(1558,810734804546076693),(1559,13134604255219358924836),(1560,1013431976445870225),(1561,1080962876816883733),(1562,98966516727829),(1563,1026919681288339477),(1567,11806713380046446723104),(1569,16322454054790491575328774),(1570,127558382239840),(1572,1139503068191457308),(1573,626465669999509048907883872296),(1574,32154463422797814247199426987743289551225159204868),(1575,9372085499664435191829),(1576,15385107032211924385869),(1577,34894779011850233023444365930977878587125122220060),(1578,8302039248048468779060),(1579,1144000075715223573),(1581,68010305529033449633153048),(1582,15369429161),(1584,1843369),(1585,17114636457),(1586,1044949476047913029),(1587,106692426456441132325404720),(1588,1144000077460652053),(1589,1008892088639291413),(1590,11342430262),(1591,711654513232298005),(1592,76775866167871466177216660),(1594,103670111970456603439382566),(1596,824258248953544804),(1598,423330540405769362423107320099912896659476),(1599,9335137994716478775460),(1601,100066900312118),(1603,16175005865),(1604,38091568498561244912169080188098648213608718303238),(1605,16913334398),(1607,9334872255945217851413),(1608,287228688692279494956382658585),(1609,95043279534748181232662125113079434413124022480044036),(1610,31435318328784587556306951),(1611,8377402727822809016953555684614166),(1612,16912818200),(1613,12705963552945825622517542277730927706882794407650000803921941),(1614,1139510221727825944),(1616,1139510221728120856),(1617,127553550401560),(1618,9335137994716478873769),(1619,106115018989589),(1620,83571340157015),(1622,9335061407129567756309),(1625,1293587517855485634895666066895915387705278484),(1626,1135007722082852996),(1627,26598766355978542729338902),(1628,138554036125822),(1629,240186967199421528761920856084),(1631,125355667783704),(1633,125355667783776),(1634,15385107005820423782420),(1635,16912818230),(1636,1878036782432821268),(1638,871548175221081539510446596113),(1639,21270224078386015904499766873299623953),(1641,11342315587),(1643,1013431975908999321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2494477891f121d 0x139e31e87968903 0x163414f841f0f7d 0x24445378a290b32) (w 0xc2c486886911be 0x85410b8623061a 0x279c5c783250652 0x12ec3ab874d0e1e)) (q (w 0x13ae00087490c7a 0x212c19c811f06e5 0x6e437786090fd6 0x265c3b1875f039a) (w 0x1242c644ff898e 0x1a5411f8049946a 0x159c2cb84ff0d66 0x13fe48f868b05be))) (q (q (w 0xb14280c5c713e1 0x23041848179047a 0x138427f841f1376 0x32431e891f101e) (w 0x36c23d80d101c6 0x85c2b38477081a 0x1eac45a44778b2e 0x202c47188bc89ff)) (q (w 0x132c56d82688a7b 0x333c20f80dd02ae 0xb7c2ee803910ca 0x165c2b384630a7a) (w 0x11ec06880e30a36 0x22d201cc21701b6 0x3764b484631376 0x11dc49240398072)))) (q (q (q (w 0x11141cc844888ef 0x18fc3a3853d0a9f 0xf4422480968ab7 0x2f4c3f984450732) (w 0x6e45d7456181b6 0xf7441b872d0a26 0x28a41cc83db07da 0x238c6108857088a)) (q (w 0xdfe31f837f07d2 0x15be184823d0f61 0xb7c345856106fe 0x1d2423b863f0ab6) (w 0x156e1c880db0002 0x26ec31f854f1169 0x156c1b889691216 0x141428684eb01b6))) (q (q (w 0x2ac000874909e6 0x1ffc1ed884086e3 0x18fc1bf84450612 0x245451482df0d16) (w 0x2444480873d186e 0x1434275837110d2 0x43a484f30a0a 0x36c01c43718156)) (q (w 0x2a201cc6690646 0x1f8c04f807b0932 0x146c01e8ccf1082 0x30dc51485990bba) (w 0x21a448889010e7a 0xdc433483230072 0x1434275817b0302 0x1d2405584f30a0a))))) (q (q (q (q (w 0x1e94551409f8002 0xdc62a4860e82f7 0x1b244c88b4b16d9 0x1c9a1bfc7cd0f8a) (w 0x203a24cc3f50ea2 0xce44ed88e30396 0x1c144f389250646 0x1d24192870b0de2)) (q (w 0xce63a484a5042e 0x1d2419c84a51215 0x11426543398002 0x24ec5c787bf098e) (w 0x181c3d687a30e1e 0x14fc1ed8a930bb6 0x111c14f81ed0a26 0x220c51485c30886))) (q (q (w 0x166432c863f0cce 0x240448a82df0d16 0x243443488df1222 0x43a4863d0672) (w 0x18342f3844c89d7 0x15241cf83a90c1e 0xb7c2cd89db07da 0x2d4c022821f0a7a)) (q (w 0x13d41178a230996 0x1c144a8893b0a36 0x271c393870b0f52 0x12f420684bb0fe2) (w 0x85c192870d0eaa 0x114c629421f8c7a 0x240c16f859b109a 0x12f4206821f120e)))) (q (q (q (w 0x1ea43aa87f10976 0x1c2c38689e712a2 0x18f410b83250e0a 0x87e00086690646) (w 0x844022870f0f7d 0x139c52889710eae 0x8be28d863d0976 0x9a401289fb03e9)) (q (w 0x17437788591276 0x2a43d687a50f46 0x170c233845f0c0e 0x237c48686671106) (w 0x177466787e305be 0x244428d80010b32 0x1f3420f843e804b 0x94328866f08a2))) (q (q (w 0x26c11784f909ea 0x1f8c0e88a29053e 0x17744328ccf1082 0x240416f851b0b32) (w 0x243443488df1222 0x13ac3348323043e 0x43a4863d0156 0x60a012c09f02ca)) (q (w 0x284c29f819b032a 0x2d6c16240a99526 0x249429e86590b2e 0x2a4499817a832b) (w 0x110c2238467090a 0x18fc33388830b86 0x85c06484770cb2 0x654345859b05be)))))) (q (q (q (q (q (w 0x5ee000863d01b6 0xdc13481cd02ad 0x1c9c376875b07ea 0x1a2c0bd84b50f76) (w 0xb7c10b847b01a2 0x38c0ca859b0002 0x199a0bdc63d01b6 0x25a432c89bb09fe)) (q (w 0x6542cd817b1216 0x27c01280db0c7a 0x5ee05580010e92 0x121c0cb80b91359) (w 0x7b405488410cf2 0x111c23383090ffe 0x199c44188b70886 0x138432c863f1376))) (q (q (w 0x5ec4808c37122a 0x27c0128b9f0192 0x27e05580010e92 0x55a054c4630a79) (w 0x1dc401b8269199a 0x146c3dd86ed0eb6 0x36c23d80d101c6 0x166c00082df042e)) (q (w 0xe425a80a901ba 0xdca01cc00101b6 0x21043f180bf01f6 0x26ec4328ccf116e) (w 0x146c27085990bba 0x24444808c3705be 0x27c33483230072 0x1d2405580250192)))) (q (q (q (w 0x7141fa40258002 0x240441282df0d16 0x1d5c3978a331222 0x240451d88248073) (w 0x43a480390672 0x22d447188028073 0x241c4ed8463037a 0x85c273821f09f6)) (q (w 0xe433483230e92 0x305c412409f8002 0x401c809f1202 0x140201cc0250156) (w 0x5e411e82c5051a 0x26ec04fc81b0612 0x209441384e10b36 0x38c61a847b1056))) (q (q (w 0x9401c80db01c2 0x43a4863d0156 0xe62528924804b 0x24e424285c714dd) (w 0x1bc404a830d0616 0x1c1438586510f5e 0x274c20783250946 0x85c477891f0ace)) (q (w 0x1d2431e80390b36 0x43a484a50002 0x144c34688048073 0x110c58581ed03ce) (w 0x196452388831082 0x1d2401c891509b6 0x28201cc50b0002 0x2a43de88bd0c82))))) (q (q (q (q (w 0x2d1424940a18002 0x254186884d16fe 0x1c2c42f89e712a2 0x128c19286510e0a) (w 0x274c1fe840f081a 0x85c31e85670bba 0x28400086870b36 0x150c00087490143)) (q (w 0x14c439e40dd8072 0x75451f8bbf1616 0x22dc3c1880482f7 0x5ec4208035145a) (w 0x2ac01c80dd09b6 0xe601280010e92 0x120206ec4251525 0x1bc4186830b0516))) (q (q (w 0x1974385885f0726 0x128c19286510cb2 0x103c10b83e90ace 0x431e8a33097a) (w 0x20120cbc0010e92 0x2fac36487830ada 0x12ec0178757116e 0x24342a1863d0002)) (q (w 0x2f8c06e419b91be 0x13cc44186a90886 0x245432c863f0336 0x1d241f4819710d2) (w 0x150c05041978002 0x1c9c08087508143 0x6f41fa8a8f06f2 0x1ac3c188b68337)))) (q (q (q (w 0x1a1c2cc819b100a 0x237c488882505be 0xe40cb80a1121a 0x9400087490156) (w 0x9c458580c68073 0x286285880f03ce 0xc9c07d830717e1 0x1c3c49d84cb07ae)) (q (w 0x1e1c3be8235012e 0x159c02582c51456 0x85c0ca82df0b36 0x36c00087490c7a) (w 0x7b428986670b86 0x265432c88830886 0x220c58581e71372 0x2ac050865913ba))) (q (q (w 0x150c01c80db12d2 0x12a063c0250a16 0xc2c5e1404b926a 0x199c53786370ca2) (w 0x12c2d985c30b8e 0x1774029823f0d32 0xb7c2cd86870ace 0x11ec31e82170152)) (q (w 0x210401a88b6832b 0x65461b817b0f06 0x1d24055850b018e 0x25a406880e30002) (w 0x942a1803901b6 0x1e0c2cd809e818f 0x30d44158825104e 0x384071847b018e))))))) (q (q (q (q (q (q (w 0x2ac012803901b6 0x9600087490c7a 0x3ec44682bf1301 0x14ec5498947084a) (w 0x20cc56483d90a26 0x1d240e580210f6a 0x434588811116 0xe6449863f111e)) (q (w 0x18fc01c81ab0c95 0x21f201cc8891126 0x5b40d589bb087a 0x220444585950072) (w 0x223c000868b1112 0x147456488328073 0x1a343fa409f8a26 0x2c2c2ae81e70a26))) (q (q (w 0x199c441883308be 0x136c0008659148e 0x14c461440c78a16 0x75451f8b0b03fa) (w 0x1e0c3fa416d8a16 0x20cc01a8a2d10fa 0x1d24063889302da 0x211201ac4db0002)) (q (w 0x9b449d8441081e 0x1494294869718a2 0x1a3408386c10d7e 0x18f460184750ada) (w 0x220444580010e92 0x76c1ba40c78ace 0x21f4470883302f7 0x196406387f50f06)))) (q (q (q (w 0x223c2ca84db0c7a 0x2dfc5ef40c78002 0x1d34080846912a2 0x140c25d8a831852) (w 0x1d2431e84f30a0e 0x1a1c44388811116 0x8d43d341958002 0xdb43ea835105c6)) (q (w 0xe4c2ae81df0326 0xa7422f8b0b17c6 0x199c44186a90b86 0x16542b3884f07d2) (w 0x15720cbc88f1112 0x2920cdc4950a6a 0x144c3ea842309ee 0x1284585855d03be))) (q (q (w 0x103c206819b1852 0x196c42f8575061a 0x19040ca81970ca2 0x2a1c43e83791066) (w 0x1d2431e8c03037a 0x159c26d88811116 0x224c2ee80010d0e 0x222401a8817018e)) (q (w 0x2f7a052c887111e 0x1c14329893d1632 0xa34366885f14d6 0x1e0c43e8309074a) (w 0x224c34380a50fea 0x165401a8817018e 0x18f401c88870ace 0x220444580010e92))))) (q (q (q (q (w 0x111201ac889111e 0x14346148a2907b6 0xe631f884f0a0a 0x119c22380b90305) (w 0x18fc01c86671106 0xe940ff40398cb2 0x271401c8893153a 0x18f434587ff1066)) (q (w 0x220444580010e92 0x165443e8309102e 0x220a01cc88f1112 0x142c58581fd07ca) (w 0x2e7401c888703ce 0x21f45cf8309051a 0x1fd40d588171376 0xd406480db01c2))) (q (q (w 0x1d2405580251102 0x47c0a440258002 0x2d9450184bc806b 0x1c3c4904039881e) (w 0xcac18682a0814b 0xda05cc6eb0e0a 0x18da01bc6ed0eb6 0x15544a7877b014a)) (q (w 0x1a644a98ad50bc6 0x18f4122832d0b7a 0x72c4a381010216 0x12f45cb8756814b) (w 0x72c31e80a5081e 0x31e1b987d4814b 0x2fc419885d01f6 0x21f418487ff074a)))) (q (q (q (w 0x11840ba879c8307 0x5d631e897f0ba2 0x24940cac5a51361 0x15ac4778498832f) (w 0xff442c872683bf 0x4040f6c49907ea 0x15ac00081f58216 0x2d2c62641ff951e)) (q (w 0x42c08086c90ee2 0x12ec54187571322 0x72c16f81fe843f 0x7fe00087490d16) (w 0x77c2e187a506e1 0x13cc0878667158e 0xbc31380851492 0x23043238309047a))) (q (q (w 0x203c49b84e10b32 0x1a2c16f856b123e 0x77e2d2847b0002 0x9b632384e11945) (w 0x16940ef828b8c7e 0x65c0ff80010e92 0x1c04393858283bf 0xa3427c85471912)) (q (w 0x24dc4608309005e 0x15ac000891f101e 0xa2c28a851908f6 0x77c00087490b4a) (w 0x65c000868b03fe 0x169437f8c44805f 0xbe01280ab005e 0x182a0cbc1f5151d)))))) (q (q (q (q (q (w 0x1f0440741df8b86 0x7fe2d28aa683eb 0x1694136428b9866 0x1744286866684db) (w 0x18fc06d826c8543 0xbc01280db03ea 0x20cc29c8c28805f 0xf441ce842b088a)) (q (w 0x222c27984f91726 0x18fc32c8881109e 0x1a2c31e81cb048a 0x9b606d888f0002) (w 0x5d4136809f0659 0x221c06d80210d16 0x18fc32381730356 0x223c44985a50cb2))) (q (q (w 0x43a480ab005e 0x1c745be4021804a 0xb2c169875b0ee2 0x239c1bf81970ea2) (w 0x13e431e8245122e 0x4040858689065a 0x146c00081cb128e 0xffc35387f0805f)) (q (w 0xbc16f8196813f 0xbe00086890396 0x28940878ac70e25 0xe9405f823d010a) (w 0x27c28d853d0612 0x8540228114810b 0x27c31e84e714a2 0x15243d2860a822b)))) (q (q (q (w 0x182a0bac1ed0ea2 0x1cbc3d483f50a92 0x288c0f6c7630ebe 0x27c3448175008a) (w 0x199c3178be8808b 0x1140f684ca82eb 0x8bc27981750b86 0x1d245148391053e)) (q (w 0x27c344851b0ad6 0x1fb43f9880705be 0x199a0bac001182e 0x1944279854903be) (w 0x1c9c33784bb07ea 0x271c4a887a90eaa 0xca4382870b0e1a 0x24dc2ee8175061a))) (q (q (w 0x1a2428d87490c7a 0x5d600082df0b4a 0x201c3fc859900d5 0x454397859080d7) (w 0x18f425d89710eae 0x45601e86890a36 0x309a022c5dd0089 0x132c3af85990bba)) (q (w 0x13cc33385c3008a 0xb7c344851b022a 0x1f4c0a140458002 0x333403b803101f6) (w 0x1ddc59d80890996 0x1c14386840b1276 0xc3401e832909de 0x191c3138629008a))))) (q (q (q (q (w 0x2140ba806b09c2 0x15ac3a4863d005e 0x16940008c170a36 0x15541cf85be805f) (w 0xb6c393877107de 0x4040cb875105a2 0x251c12284f90216 0x18f4018c1cb065a)) (q (w 0x1a2428d856b0e92 0x116445809f0002 0xe945e08cc90f89 0x1143fa893710fa) (w 0x1a2428d802f111e 0x190445e402f8002 0x239c4838a4102e6 0x1b9a022c56b122e))) (q (q (w 0x314a035c10b00c2 0x1d5425d84bd08ae 0x131c1d486450e1a 0x1c9c3ad87c507da) (w 0x18f446d89030ea2 0x1a1c16f856b0e92 0x40465940858002 0x65c0de8085061a)) (q (w 0x15ac3a4863d00d6 0x240c46d868705be 0x1efa035c0010dfe 0xec1f68b8f0752) (w 0x1d5c4c8872f0e1e 0x148c0cb81bd1822 0x236c481806b0a4e 0x11416f86870dfe)))) (q (q (q (w 0x15ac00087490c7a 0x31d4263403b805e 0x1162cc823f083e 0x22d441b81db0809) (w 0x2164b48b9480d7 0x94010802f0076 0x1bfc443403b8156 0x94055802f0076)) (q (w 0x6443f3402f8042 0x3ec49e83730e4a 0x13841d280bf0dbe 0x30cc29e803d108e) (w 0xee34480db0192 0x1a64265863702fd 0x11ec06880e31886 0x226344851b01b6))) (q (q (w 0x1f2c1f683bb064d 0x1d8c517872f0e1e 0x132c39082770422 0x18f462186990112) (w 0x36c23d80d101c6 0x11401e86890a36 0x24dc40380898bba 0x1a2428d80db066a)) (q (w 0x22208ac00105be 0xb7c344851b1172 0x1c9449e86de8113 0x45404483a507da) (w 0x1a243a4803b05be 0x24dc0c1403b8002 0xec44787f50356 0x43a4851b0d12)))))))) (q (q (q (q (q (q (q (w 0x2f0201dc0db0192 0x1aa044c6df0e2a 0x212035c8b51616 0x2ac01780db0076) (w 0x1a3a010c021004a 0x26cc4a787c50a92 0xb7c2cc85dd1782 0x18f40188000804b)) (q (w 0x5aa017c09f0a36 0x229c34588991146 0x40e583351142 0x147456488348063) (w 0x238c3fb80310a26 0x72c13d40319156 0x12ec2038a808077 0x24cc58c892b0e76))) (q (q (w 0x1c9c49e893b1322 0x159c31c83ed0e4a 0x26440458666810b 0x21cc3d3878b0b86) (w 0x2141cc8a930bb6 0x22644518567047a 0x1a2c31f865905be 0x22842cd86390002)) (q (w 0x22ac0188895114e 0x27bc27087f68063 0x16f4404408586ca 0x4d45a585510aaa) (w 0x1ca439686c30eee 0x4560e583f48117 0x21405581950061 0x4010887b1156)))) (q (q (q (w 0x101c41482628063 0x286c58c873b0bc2 0x24ec4f383671266 0x1c943938729127a) (w 0x18e42b382df07da 0x2b7c41a4143847a 0x5ea0bac3990746 0x136c4f7417b89b6)) (q (w 0x22ac018817f913e 0x16f426540318042 0x15442aa84f515aa 0x1c94396893b0eee) (w 0x228c0e5811501b2 0x60e000868b1132 0x1bd437786bb01c9 0x171c3c9816513da))) (q (q (w 0x10943d3896f0d52 0xe6c2228a930bb6 0x8f40a183990742 0x13844dd88950ace) (w 0xfa42cd81830fee 0x18fc16f88991146 0x229c000868b010a 0x16f4030813881cb)) (q (w 0x13d42458ad508aa 0x1ddc38885510aaa 0x364394872d0d86 0x13843fb81cb022a) (w 0x39445085a50c8e 0x18fc16f88991146 0x229c000868b010a 0x228c2cd814281cb))))) (q (q (q (q (w 0x434580851132 0x22542158399114e 0x144c28e88351592 0x21ec455803101ca) (w 0x2282018c0210156 0x844558031032a 0xc601088ab02fe 0x216592861912f9)) (q (w 0x72c045c08b07e9 0x1a1c16f88991146 0x39628d8001114e 0x96012861b0661) (w 0x22542cc83a5047a 0x1fdc27089bb118a 0x4453868701ca 0x1cb41fa40e58a36))) (q (q (w 0x1a1c16f81cb025e 0x1f5a0bfc51b0002 0x20d466780fb06e6 0x22544328599017e) (w 0x1fdc27089bb118a 0x228c07280c902fe 0x4453868705be 0x238c3fb40e58a36)) (q (w 0x5fe1ac8365112a 0x20643ab81bd172d 0x60e279850b0976 0x18dc39585c7184d) (w 0x65e343894f07ea 0x77e2af8b0b18a9 0x7b60cb81010d31 0x60c0ef81a9151e)))) (q (q (q (w 0x228441a86390072 0x228c3fb86ff145a 0x166426d82df1132 0x21ec0008687008a) (w 0x1f34311815c8307 0xe9411e86750662 0x1a1c0c18783112a 0x57643d85990002)) (q (w 0x1c9c628810d1231 0x18e401c8a8f07ea 0x1fdc37f81bd1142 0x434382df1132) (w 0x2064291887b0b32 0x136c2958835147e 0x60e44f815d0a26 0x60c117c1db0a99))) (q (q (w 0x136c0ae852b106a 0x77c41a415d913e 0x1a640cb81a90366 0x32c06c850b1142) (w 0x228c3fb8c350dfe 0x166426d82df1132 0x2ec42b1418390f6 0x20d424481a9177e)) (q (w 0xe9424189b3129e 0x1140c18783112a 0x136c000868705be 0x30d2022c87b0b32) (w 0x14ac41a8a3f045e 0x23140ae80450a26 0x5fc072889f09b6 0x2ac45380010062)))))) (q (q (q (q (q (w 0xca2010c02110f6 0x111406e40318612 0xa241b6892e808b 0x177c50a40ab879e) (w 0x3964ba832481bb 0x8720aec5971311 0xa3c2bb417f841a 0x65e23d86b88307)) (q (w 0x1b920efc3fd0dad 0x11ec0ab420d86ba 0x8761aa859c82af 0x32117c639080d) (w 0x36c621400d8416 0x9b63458b588417 0x2d220dbc521036d 0x135413d427786a6))) (q (q (w 0xa3e2698b2284f7 0x1132162c68b10b9 0xffc24942cb8b66 0x4160828cb68673) (w 0x5e21a8c1131929 0x16d406e417986aa 0xd9e61183e281bb 0x2d0a1b6c4d5128d)) (q (w 0x90415143718d0a 0xdd631c89d28547 0x102029c59700a5 0xd642c140418c7a) (w 0xe4631c886a86ff 0xc7205fc4d3017d 0x134c3ff431d89aa 0xe763448cce8727)))) (q (q (q (w 0x12a047c07d011d 0x85c156404b8b2a 0xbe61ac82f8855b 0x28da1d0c3ff08e5) (w 0x16940ac43a987fe 0xeee1fe845882b3 0x1b7a189cb8d0625 0x134c12243cf86aa)) (q (w 0xa9631d82a4848b 0xe82156c3550559 0xd5404443a196a6 0xeee57a83ba8113) (w 0xf464928871141d 0x155a1ebc6391505 0x116c10f43e389f6 0x242c19181cb02d6))) (q (q (w 0x247c4778335063e 0x87e000863906ca 0x12443a2806d0fd5 0x307c2ab80f101d2) (w 0x264428e8af90ee2 0x71427d84bb164a 0x87c4078a6109c2 0xcd448a863907a2)) (q (w 0x2b2c191890b1126 0x87e000864115ce 0x286454780fb1295 0x203c1b281cb07a3) (w 0x87c492893705be 0x2b9c565890b0646 0x190400088791126 0x239409e800c843f))))) (q (q (q (q (w 0xf6450783351442 0xc7c4f7892d0122 0x87c006c3150c82 0x103c189413d8042) (w 0x314449e89e7083e 0x1b0435f8945063a 0xec5ec81cb0a2a 0x4342cb863906b2)) (q (w 0x102c20d8430843f 0x20bc0de8c91128a 0x24942d584a9071e 0x133464843138002) (w 0xb7c01c838f105e 0x87c48582f10626 0x18e40008359123e 0x13ec4e0421f8b2e))) (q (q (w 0x20a2178c68b038a 0x98c39d8313845e 0x24ec16a80950ed6 0x1d343a986f50dde) (w 0x13cc14f84bb0eae 0x2bb431382711432 0xe3c41782f11216 0x13844bb85f905be)) (q (w 0x159c2cb821f101e 0x247c43c89150c72 0x87e0008359047a 0x2a0c60d84f3119d) (w 0x1afc49e83410c3a 0x1842178c1cb17b2 0x242c0f084a90572 0x21e449285cb05e2)))) (q (q (q (w 0x1945b641e18b4a 0x1dac1a082670c3a 0x107c4c8893d0de2 0x251436086bf0d8a) (w 0xe3c41781bd1282 0x4340f0859905be 0x15ac0008359047a 0x78610f81f5043e)) (q (w 0x7f42af85d11801 0x78446041f58cce 0xf4a0f0c05b1126 0x16ac1c683f10ef2) (w 0x87e42b86590c7e 0x1a2c20085130115 0x20dc10f88bd05be 0x16c00081cb1976))) (q (q (w 0x22e45c88570c7e 0x1afc548893d1529 0x401d8bd90a26 0x176c110421f821a) (w 0x10041ee42218a26 0x208c0de827b0a26 0x87c433838f06fa 0x18fc00083e9047a)) (q (w 0x220c276827a8573 0x277425785ab0a26 0x2a4a178c65909b6 0x21cc3f785db076e) (w 0x1d3449d89e70da6 0x327218ec7f30c7e 0xc7425d438d89f6 0xc4a18ec38d0c72))))))) (q (q (q (q (q (q (w 0x1dac131873b0bc2 0x24ec4f382d5012a 0x1d343a986f50dde 0x159c31c823d0eae) (w 0x154c1b2808a8627 0xae2045c0010ff2 0x41ac863f1596 0x25a418e89948573)) (q (w 0x27bc4d8808b0572 0x144c20088328117 0xb4000803b1976 0x13cc1eb403b909e) (w 0x205c1788889037a 0xec443838f02e6 0x21f401687f5021a 0x78431f80010116))) (q (q (w 0x7845c18021027a 0xf8a01dc021027a 0x18242c7408b8eee 0x7861c78816827b) (w 0x286215cc639051d 0x3ec4a5834d0412 0x19041b281cb06da 0x826000851b062a)) (q (w 0x201431c828f1939 0x4ac58842f18002 0x1ec2a4840b0912 0x1f4425d84bd03d6) (w 0x5441ce874d0f46 0x18e4147882b0bba 0x2fba095c6890a36 0x244441281510ede)))) (q (q (q (w 0x138432685930256 0x1904178838f15ce 0x4ae00086890a36 0x5443b78bef1939) (w 0x1a2428d880b0b32 0x24dc3208bd10002 0xf42095c2090256 0xb7c1c78823037a)) (q (w 0x2b2c4338323120e 0xd94320866915ce 0x20fa104c0010256 0xbc650c8bcd1582) (w 0x4ac10489691375 0x1f62095c03b0042 0x20c42e58611095a 0x176c2ee86c9117a))) (q (q (w 0x13ec5f780850ef6 0x1abc45b838f1036 0xc7c1b281cb02d6 0x1a2428d88b900b6) (w 0xa3c5d9416b8002 0x2aaa104c0010c72 0x5ac3fc82090d5e 0x66c546855c82d7)) (q (w 0x19942538c208413 0xfc450c82090a06 0x20dc42b85ab0952 0xdb2104c001145a) (w 0xa0f6c1bd03da 0x1c94393810118a2 0x7b429183f5151e 0x1a1c2ee803906f2))))) (q (q (q (q (w 0x165c10488bd05be 0xc7c45b86390ace 0x206c0de88b900b6 0x1bfc000801f071e) (w 0x181c1cf82ca8007 0x25443d483ed16fe 0x1d343a984690e5e 0xa7c25d8c210eae)) (q (w 0x177427985030a0e 0x286431c82df1536 0x164c35788bd04e2 0x2aac3e08afb0c4e) (w 0x7c00187f915da 0x215c0b588b50aa6 0xe02d86690002 0x324c26584e504f1))) (q (q (w 0x314451784bb045e 0x1c4c38c89911266 0x159c2cb834314d6 0x240c480823d0c72) (w 0xd6408680bf074a 0x132c0d48ad28073 0x1c643638a2f1282 0xe94285823d0686)) (q (w 0x5ae0008359021a 0x6f42898c310fa1 0x250426581a9038e 0xd0c38c86c7145e) (w 0xe426d816b047a 0x43400083a506b2 0x6f41c788228073 0xd0c38c86c71282)))) (q (q (q (w 0x43405f83a5047a 0xe437f800106b2 0x157201cc00300b6 0xa3a0b5c5310a06) (w 0xe9428d86890d46 0xe3c3f681bb03db 0xd642d58aab047a 0x4ac00180390002)) (q (w 0x9aa104c0210076 0x201440588030b2e 0x9ac4154279900e 0xd640f68825104e) (w 0x50c48341ed847a 0x164c0f689031202 0x19a419182791556 0xe3c00083a506b2))) (q (q (w 0x1bbc60a88128287 0x1e9c25d84bd0dea 0x29ac1a883130f26 0x1a1c41d85dd022e) (w 0x18e42b3859705be 0x201c402880b047a 0x2efa0f6c3a506b2 0x211c3a3826b83b6)) (q (w 0x1bd44f38b751076 0x18e425d87570e9a 0x9ac4204279847a 0x244439e86870906) (w 0x13cc281850704f2 0x136c576862704e2 0x7b41ac86690286 0x146c01241438002)))))) (q (q (q (q (q (w 0x962ee86870b32 0xcc43e686230e35 0x6ea0f6c5dd1782 0x2aac405823d004a) (w 0x169400083a506b2 0xc01c82090286 0x8401d812b00b6 0x2fc57d88868007)) (q (w 0x16ac2eb887d021a 0x2b3c1b64025805a 0x2b2c443851b0396 0xe6427802d0c82) (w 0x250435f893d192d 0x28fc40b85dd037a 0x255c443851309b6 0x21f41d2810d017e))) (q (q (w 0x9444786870072 0xb40008a2d1066 0x221c15c8888804b 0x21f46248783126e) (w 0x4ae2d58aaa8073 0x221c0ed82cf04e1 0xe3c31c8817051e 0x1f0432588890c4e)) (q (w 0x20cc0a1c12b0cd2 0x4ac44786870906 0x943fa81ab0072 0xc7c0008003005a) (w 0x131a001c03b0042 0x24ec4a8869b0742 0x255c3928113021e 0x62a012c3a507da)))) (q (q (q (w 0x31b4001403b8b5a 0x3de07b88aa821f 0x18fc10f85850101 0x25140b888ab1146) (w 0x24fa0b8c0010396 0x20fc548839907b6 0x41431f86590a26 0x242c433863d177a)) (q (w 0xd6c0008171113e 0x255442541718002 0x3dc000418b901e 0xe4c0c5860481ef) (w 0x31840b8890b1392 0x26c4455830906a6 0x400185b1021e 0x19bc310801a821f))) (q (q (w 0x1b2438789510276 0x17fc2aa877b0ede 0x29417182db0c06 0x42c0808689005e) (w 0x146c00081cb06da 0x125c2f886148037 0x29632d8c20805f 0xed4310840f0ae9)) (q (w 0x18f4122821b05de 0x42c344832d09f2 0x5c628d81cb06da 0x22dc07c897f0149) (w 0x28a4174802f02e2 0x206c279801b117a 0x146c3448c17065a 0x31442b805b0b62))))) (q (q (q (q (w 0x28a2052c0011172 0x21c4423800b04fa 0x27c51680c50036 0x146c1b680fb158a) (w 0x5c600083610396 0x1f9425e807d18c9 0x1224248841b1322 0x245c1b884510f8a)) (q (w 0x62e28d85b916a6 0x3140b8801b1055 0x29404f8ac50316 0x16c43448c170396) (w 0x247400083610c7a 0x150c2eb8c828037 0x5411589a6813f 0x91c00582490246))) (q (q (w 0x214c514827d07aa 0x215408385588017 0x2c40c40158a36 0x228400a84fb106a) (w 0x229c4628595010a 0x1a240e58081158a 0x227c45188950a36 0x42d8809f0036)) (q (w 0x1f1c3ae87348017 0x2c4ce40158836 0x1892005c10f0006 0x1cdc37a85b90b6e) (w 0xc2431e8bbd0d9e 0x2fc19a805b074a 0x2e8a00dc35b021a 0x25044a286bf0b0a)))) (q (q (q (w 0x136c040854d0352 0x6c44f88a3106a 0x4341ad80bf145a 0x269200dc001074a) (w 0x1fcc19a805b04a6 0x161451140a5900a 0x3324389875b144a 0xd4c1d28807018a)) (q (w 0x16c40dd800117ca 0xc087800b0036 0x5c44b687f682e3 0x94c087800b0036) (w 0x165463c400b8006 0xec4608081124a 0x16c44d8831f123e 0x2142c08a448037))) (q (q (w 0x22e40408bb50077 0x1a2428d831f158a 0x13ec01d410f8002 0x245c040838f1056) (w 0x4344851b063e 0x3ac232403b821e 0x13ec4de807100f2 0x17742ca8085116e)) (q (w 0xec2eb88b90102 0x1a2428d89b1063e 0x6c48e80010396 0x20200dc5b1013e) (w 0x22e445e803b8b2a 0x5342d48641116e 0xc7c01f812b02b6 0xc00585b10036))))))))) (q (q (q (q (q (q (q (q (w 0x306c1c786048037 0x242c2c283410c3a 0x1afc49e89b118c2 0xd6c0e58bd9128a) (w 0x247c040801b021a 0x26c4630890b063e 0xc00085b10016 0xfc555880e807f)) (q (w 0xfe00185b11362 0x9ec5418471008d 0x208c0de8c910812 0x94c6618639071e) (w 0x240c1d2833500b6 0x41ad80bf18c2 0x58c3148ca5021a 0x2162ca8900808f))) (q (q (w 0x241c18f89030102 0x434000835b017e 0x1c403c81c0813f 0x11c191809f137a) (w 0xcd42d889b118c2 0x434000835b017e 0x327415c8cbe808f 0xa3c415409f8256)) (q (w 0x27c4888639071e 0x1c403c80f2813f 0x5fc2d4807d00f3 0x16c44d8809f137a) (w 0x27e00086890a86 0xc7c403803b1009 0x117400a8bc08077 0x138403f8059044e)))) (q (q (q (w 0x56344851b0076 0x26f403e807f00f1 0x16c44d8809f002a 0x6ec00086890a86) (w 0xcd401f83a5008e 0x42d8800b0036 0x27bc48540038006 0x199c24e83248017)) (q (w 0x5632c82170a16 0xcac26284cf0e09 0x8f418481790682 0x23042b38597042e) (w 0x13444ee88931156 0x11200dc639034e 0x6bc38483990d52 0x5ec40d82df106e))) (q (q (w 0x196410b8015117a 0x230444a85ab0c7e 0x1e0c0d383e910fa 0x22ac2b78924802b) (w 0xe8c224403b9126 0x20ca01fc88f108e 0x69c01f856f11c2 0x142c441403f8c72)) (q (w 0x6a40d78b0b1032 0x287c49e872507d6 0x229c41a823d05be 0x5ec01f887b02ea) (w 0x16ac01d863f0cb2 0x18e400a856b034e 0x134465487830036 0x203c4ca89dc802b))))) (q (q (q (q (w 0x79c0fa8b3e8037 0xee3c188c10a16 0x2efc58585031669 0x1ee442581db03ea) (w 0x249416f803b105e 0x230448a863d02ee 0x277431388931156 0x245201dc7830c92)) (q (w 0x18f4470403f8b4a 0x16940bd88a11082 0x1abc01f86590b56 0x5400d87830076) (w 0x134c26a84d10016 0x26d4180400b8006 0x561af84d309a2 0x2544499822f0171))) (q (q (w 0x159c10b863d0f8a 0x116295874a8077 0x47c1a3839901c9 0x171c01d8045107e) (w 0x14c0258235047e 0x1ef42ee82df116a 0x164c2d589070646 0x200c3348217002a)) (q (w 0xd7c269890309aa 0x2adc1e740158c7a 0x24dc45a83a50612 0xd7c31e80151202) (w 0x1354443889f1006 0x2c2c62d401589a6 0x142c0ea8a3f03fa 0x279c1d4884c808f)))) (q (q (q (w 0x19140728705073e 0x17142e3803b16fe 0x14c025823f0472 0x202c34385dd05be) (w 0x165c32086470b56 0x1fd4403821708da 0x135423d84d1156a 0x1e631c8015034e)) (q (w 0xa04fcbbf1895 0x2a3403540b98c02 0x1ae0ed8bbf1616 0x8fc01d8045106e) (w 0xb7c02580530b8e 0x2a445c86870bba 0x1e0c31c821708c6 0x196c28182708077))) (q (q (w 0x27e0ed809e8097 0x20cc4a687150089 0x21f444783a5013e 0x12c3c181a70076) (w 0x2dea01dc6690ad6 0x2a60f687930986 0xe9411e88730d0e 0x21ec44a88c5114e)) (q (w 0x2e42c985ab0076 0x69c26984d509a2 0x2c00a80790f06 0x1bfc402403b8006) (w 0x1ae0c2806a80f3 0x22438b84c10279 0x24441e786870bba 0x16941d288891142)))))) (q (q (q (q (q (w 0x2e42c986af0b56 0x135401d80790f06 0x2e001800b002a 0x1f0445a87bd1201) (w 0x221c44f88031376 0x279c37882ac802b 0xee382870b0612 0x230205ccca90005)) (q (w 0x2e0c45540e593de 0x1e0c07288ed0e06 0x134c00a81a70172 0x2e600184d109aa) (w 0x6c1b781f1007d 0x135426980150172 0x163a00dc00309a2 0x1c4c3c58341098a))) (q (q (w 0x1ef403c403f847a 0x2ad43fa8acd0ff2 0x134426a84d3002a 0x1ec3ec40b98006) (w 0x102c20684330eca 0x1c3404a86d902ba 0x2bbc192829f0e16 0x11a424a8cd708fa)) (q (w 0x220c02584f31842 0x2c2c2d586271352 0x7cc1b7864b106e 0x215c45c806b042e) (w 0x1e0c0d3887d115a 0xecc46e40958ad6 0x12c3de809f131a 0x254184864f0b56)))) (q (q (q (w 0x6c33481a708f6 0x5431c856b0172 0x134426a84d30016 0x23141a240958006) (w 0x16ac088852b0766 0x20d42b38597047a 0x256443d889506de 0x1e0c00d8095112e)) (q (w 0x134c00580150172 0x2e00184d109aa 0xfa04ac6af06dd 0x18f418485dd198a) (w 0x169444488a11222 0x69c30085930b56 0x134c00a8783012a 0x2e400584d109aa))) (q (q (w 0x1eda005c0030036 0xe8c00aca1f035e 0xb7c50c80ed0fde 0x266c4ee85ab1016) (w 0x7c3f9831f101e 0x200c4dd87f9047a 0xd0c262858c8037 0x184201fc7130f16)) (q (w 0x2f4c0cd85f10cca 0x185204ac4a902d6 0x24f42ed8725187e 0x14ac50f81af068a) (w 0x286404a87ef0222 0x7c3f984a907e2 0xe942cb8567047a 0x1a1c054883a813f))))) (q (q (q (q (w 0x2a61d28597047a 0x16ac1c7809f0fd9 0x7c00d80a91016 0x134c40189bb0ff2) (w 0x163a00dc4d509a2 0x130c260834316be 0x6c03c409f83da 0xc26a84d31006)) (q (w 0xc26a87f51942 0x219c178401b8016 0x241c1c78823062a 0x1e609589ef1216) (w 0x1e445a83590151 0xb7c26889ef1216 0x1e6269812b120e 0xd6411e83a5013d))) (q (q (w 0x1e44808937116a 0x241c2ee85990646 0x13444f7890b0256 0x134c44382ab09a6) (w 0x20dc16f8ac080f3 0x2304035881b0a7a 0x236400a409f8f06 0x8f416f826b1096)) (q (w 0x564bb882f166a 0x53c0a983390b19 0x6bc38b81690c12 0x1e24423840d0686) (w 0x24cc13584bf045e 0x1d1c41586d51322 0x159c054803f122e 0x8f41d284d10c72)))) (q (q (q (w 0x9ac57581ec8173 0x2e4488873d0d0e 0x27c00a83a5047a 0x164c3c184d309aa) (w 0x141c279804b0c9e 0x192c31389ef04e2 0x24a200ac6ff09a2 0x20cc343804513b2)) (q (w 0x50c01c888f102e 0xc7c09580151126 0x1e41c781a713de 0x2b8441c401589a2) (w 0x2354456826b047a 0x9c41c281fb10fe 0x1e0c4f7812b0dfe 0x5432586270c9e))) (q (q (w 0x1344005801b00f2 0x13444c1400b8006 0xc269800b04a6 0x88a001c00b18c2) (w 0x240c48389bd010a 0xc7c63085b100fe 0x1a4a005cc870166 0xc241d1811106a6)) (q (w 0x6e0de8134802b 0x209c40b83650159 0x313c06a882b103e 0xe5a01cc38f0002) (w 0x203c3f6851b09f6 0x1fb201cc38f0072 0x31ac01c81c50396 0x2b9c1c780fb0646))))))) (q (q (q (q (q (q (w 0x324510864118e2 0x8418f80010006 0x20bc58080be8073 0x35406c805b1036) (w 0xce429184ca808b 0x1c4c38c8c51145e 0x8f42cb87610686 0xd6c02240858c72)) (q (w 0x8f40e28186813f 0x1fb41ac851b0d12 0x31ac04f87f5101e 0x1344000838f0162) (w 0xf7c22040ad863e 0x3062059c95315aa 0x188c53f40b98342 0x112072c10d14ee))) (q (q (w 0xc7c1f48a8b071e 0x166400c40458002 0x7143e681970dde 0xc7c2ee894f0cea) (w 0xe9428d880b05be 0x203c05f8113016a 0x6619187f906b2 0xd0c49e872507d9)) (q (w 0x8401c80ac81d7 0x200a056c00309a2 0x2c72079c4d509a6 0xe5c49d84f50ede) (w 0x1454059410f8996 0x2e4059c10f0a32 0x32c0e580d90b36 0x214205cc2df021a)))) (q (q (q (w 0x43c3b18c190d92 0x62087c10d0996 0x402287f5133e 0x2edc41d401981e6) (w 0x646564045847a 0xc05680210072 0xe6471801981e6 0x20bc37984910115)) (q (w 0x6a40e782670fd6 0x514425805d00f6 0x22e07d8111028e 0x12dc20683390529) (w 0x8f431c85670626 0x1f0448a40ad8b32 0x13ec1cb8515015a 0x20bc06f80cf038a))) (q (q (w 0x8f42cc808b071e 0x2494460835905be 0x11ec0648893123e 0x4ac00084e1025a) (w 0x78c54b83968117 0x51c0a580fb0352 0x17741ce87d900f6 0x146c43e88bd0b32)) (q (w 0xbe42c0894e815b 0x17403d81a904b2 0x3ec0a381450606 0x146c2708359017e) (w 0x31c41940f3874a 0x2fc24182c501f6 0xe94079802d111e 0x324045851b015a))))) (q (q (q (q (w 0x4095832309c2 0x1740d482f88117 0x10da056c147028a 0x240403b84170b4a) (w 0x1d84022879f0836 0x2b407d811d0232 0xb7c2cc8483107e 0x241c1ac83a5047a)) (q (w 0x22c443890b116a 0x4010812b0646 0x6427080030192 0xe94044408b8072) (w 0x241c44f8887116a 0xc8c16f82770986 0x242c44f88b5110e 0xe2c4644089920e))) (q (q (w 0x384411812b0112 0x22c2698079113e 0x6600c80030072 0x205201cc93d17f9) (w 0x283c03cc7f301aa 0x21ca044c38f0162 0x1c9433e89e70bb6 0x1a6450c837f07b6)) (q (w 0x1fbc06f81c50d16 0x201c40287ed1016 0x2d408681110226 0x18fc26980010cb2) (w 0x22e03c833500b6 0x2094415868b0171 0x16c26980d5104e 0xe6407540ad866a)))) (q (q (q (w 0x144c34d842b0476 0xb7c2cd83970166 0x37c06781c50d16 0xe3440287ed1016) (w 0x134c0008359100e 0x22c056833500b6 0x41908089071e 0x323c001408989a6)) (q (w 0x31ba045c4d30042 0x18fc289851d0802 0x1a2c08740ad80f2 0x72c06a88271056) (w 0x26544d840b389a6 0x22c1c780ad0166 0x15ac437800d00b6 0x8400080030112))) (q (q (w 0x645c1801909a6 0x1fd406a81e0801b 0x3426980210006 0x9b2006c0191706) (w 0x2260e68491153e 0x143c15a84e90d01 0x172c2d083f10c26 0x28642f7838f01f2)) (q (w 0x2e0c656408b8cb2 0x6400680030042 0x3600c863f17ee 0x841c780b1159a) (w 0x76c00340198006 0x26640a581470462 0x192c31687c30666 0x205a003c4df0f06)))))) (q (q (q (q (q (w 0x2092056c7f501aa 0x32c0868827010a 0x2862042c0d901aa 0x2562d583f1012a) (w 0x14ac0888a3116e9 0x1a1c16f85ba8167 0x31bc04a880b0173 0x201411e89690166)) (q (w 0x31a41d280ad010a 0xe3c00380790032 0x69c2a180030192 0x660108001001a) (w 0x6600c86ff0019 0x28bc43982210995 0x21638b87190c12 0x287c1cc8adf18dd))) (q (q (w 0x209411e80850686 0x196400080d5021a 0x3b450c40c78c7e 0x4440428a1e819f) (w 0xb0411e80cf18de 0x1e40008543018e 0x2b450780b1071e 0x69c064800700f2)) (q (w 0x6431f8173071e 0x6600680030042 0x2b3404b83b30891 0x1fdc61a8047185a) (w 0x69c40787f5100a 0x11e02585408043 0x157c2a184dd00d6 0x1ae28581e703fa)))) (q (q (q (w 0x4c1c580a90e7d 0x1d1c39e8009001e 0x1374585804b0142 0x142c26881e703fa) (w 0x27ac08983408013 0x2626a8008801f 0x2426e816d008d 0x79c2af81fd00d6)) (q (w 0x843c181a70a16 0x206a004c4d109aa 0x22aa009c89501c2 0x384412404798ae) (w 0x118c453404b9142 0x209c007406b8152 0x344071830902f2 0x8f425984d501c2))) (q (q (w 0x2c1c439400f8b2e 0x277c462854d106a 0x8f457d806b001e 0x1e0c00984d10a86) (w 0x3844b6400f8096 0x24023800f102e 0x340d380030042 0x27bc00c84d509a2)) (q (w 0xd12004c01909a2 0x14ac08886110bb6 0x2542b88c6f0b86 0x202c49984a90b56) (w 0x12cc1d280a9007e 0x2f143fd80790962 0x1fe411e8567063e 0x13542cb84d11376))))) (q (q (q (q (w 0x21cc2fd83ec801f 0x24cc30487250ae2 0x287c01f8717127a 0xb7c0678c6f0746) (w 0x203c4ee85ab1016 0x159c11e8597001e 0x1e405688050ff6 0xe3c0038bc50ff2)) (q (w 0x324004831f1376 0x1354268800d034e 0xc00c84b10966 0x203a003c00d0dfe) (w 0xa041cb400981ee 0x36c0e5810d1146 0x25c4d88008801b 0x1c2d880030bae))) (q (q (w 0x1c9c2068a788013 0x146c31c83ed004a 0x2c52007c3a50d12 0x4e1d285e909e2) (w 0x554393865506d1 0xb6458983ef0df2 0x663658689039a 0x23c03a84190131)) (q (w 0x1f3c25681d100fa 0x4c00782c90032 0x61461a81651866 0xe94344851b186e) (w 0xc2400388070fe6 0x4343fb80e30d2a 0x405f80b50226 0x165402d8003012e)))) (q (q (q (w 0x2fc086880705e6 0x16c42eb8097186e 0x3e0008003000e 0x3c1a9835b0fed) (w 0x16c400185d7012e 0x25ea007c0070002 0x3c004401381b6 0xce2004c0030b82)) (q (w 0x132c4e887110a2a 0x1c94396893b0eee 0x144c006400f821a 0xfbc1cc839b0856) (w 0x1a2c007811505a2 0x3dc31f8bb90516 0x317404b801314d2 0x72c06c83e9186a))) (q (q (w 0x214c44c80cb0002 0xc06d88a3000e 0x30cc0c48bc0801b 0xe9405f8113014a) (w 0x1c12983530612 0xc068847b186a 0x1a2428d87f70c7a 0x662eb8096801f)) (q (w 0x340ac880f001e 0x15ac0008003186a 0x22aa006c0070b4e 0x22007c0db0026) (w 0x2600185c1001a 0x204006c5931361 0xc06d88a3000e 0x542c980188027)))))))) (q (q (w 0x1c40387f7018a 0x24616851d0002 0x2f0200ac0030b82 0xeac61980198f96) (w 0x22ac5628689025e 0x41f48013001e 0x17040048c2d0a3a 0x5406d88a3000e)) (w 0x98006 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139094127206464),(1,16979255316),(3,16979918935),(4,9335061406579811876951),(5,76472527899309585556234264),(6,2089065),(8,7121298995897762578577),(12,15790989457674252042302),(13,693273020766173422891324063764),(15,15099961385),(17,521333856346938778160903031958348875096130),(19,972865490711134341),(20,1044931881915957381),(21,8744801651410700206278),(22,11274756136),(23,1085495067438088367),(24,11363716797751875772436),(25,8560316189676816998536),(26,7969817686545936883848),(27,1029997548003765170004153368583),(28,1022577162761848142376085151782),(29,1391667813886107689),(30,572010483352510495),(32,38688024583650033143119897),(33,1643850149081956356),(34,314470925859412259954806300694),(36,18777455061154225679514140223746678822),(38,6494006103054195196039),(40,1253481),(41,33249186533935911046291494),(43,13826056343),(44,8412535052260882022553),(45,1491011),(52,653661659592031801468912713732),(54,972864940955279495),(64,761166618121920564),(67,972877036053012613),(68,2596428233036138033124200908521489),(69,77078356138427326232174754),(72,9076653868811560534184),(73,9408839382822892593309),(79,42206680650985555486903566130949070869),(81,14966907014),(83,8892402627796626907281),(85,6752292051881731285145),(89,38386641791565406776115231),(91,1026913079789002789),(92,314470925859425774052290519081),(94,6916581478613943833437058046877713),(95,38386973832963681417617430),(97,4685909891719199383577),(98,6235476935654840655937),(102,8560316189677420871812),(110,34156249986663390040768556),(114,257518127749439370610256166937),(122,92918933823575),(124,1139548160853319900),(126,8052809885670516225224695043317785),(129,981897982156251301),(130,3246919721188786954265),(132,14647012062339038109700),(139,38690312209625145355517990),(148,871548477452536442068228317201),(149,1974425),(168,8377088291052830543897622483763287),(171,885524789128048197636),(175,7969862720892540469396),(177,16510754985),(179,19948751844240868136501252),(183,1445708811263516697),(185,16510656737),(187,9335165022911514181800),(188,1400675013140848681),(190,9408978994412750389408),(193,4132561606655657517102),(195,316951036920110765473664385056),(198,8892393620597305114799),(199,96718788372538105765756957),(200,792320314347832162433081090065),(202,2089189),(204,124826313813712613996740646),(207,871548476862218111512295505951),(211,15100870713),(214,132506252460192),(219,106390158108042179712901137),(239,3689691126247949647876),(245,911162558709727164256689332265),(248,17114603673),(251,1265542285173751828),(252,4989789694795478801905753528647700),(255,16510656665),(256,103367843486943064869183567),(257,9372031486712591286446),(258,10957888428130131394596),(261,1992487067235100303366),(262,11437260579116140453913),(268,1139543212245287080),(270,454893802491346985),(274,9335097462319832473769),(278,2596366326361660258415667480543252),(279,13134550210374361489413),(281,1026919682631049348),(290,38689906309192431679307796),(294,11363649243757330972713),(295,95668787273862),(296,100067236438150),(299,1085497268139057319),(302,115457138711697588155506750),(314,1044931881915941009),(317,28412966746644428917776404),(322,174245675589258824015186471433742116454425),(323,564555368043046983271384285271),(324,102266259734690),(326,3247018800930479292423),(330,31435687268183406276821014),(336,1139548160047816861),(337,108210298305240162321702959),(338,3984951614273644568617),(339,1612345847780466735),(340,11437233557518980341775),(342,108209781782894749682122793),(343,1878054376833458205),(344,128452426897000134244352014),(355,869294244757758097),(362,124825870961220765738262566),(370,869287647687991453),(371,837766848812695697),(374,1085473625552068770),(378,1085469776657326242),(383,132502493905041),(385,314466089676631053209595994153),(401,1144046261780881473),(402,1387139475112755220),(407,16576921686),(419,104465886920854),(423,89767464909768833163198496),(435,76775866208404963610247316),(438,28412966746631784064270356),(439,15571099801),(441,7969709596305985274001),(442,31435797993684394429415444),(451,106114550349981),(454,9334867736398981210136),(456,107606942200102012205072461),(459,316941969976585270539126571030),(467,38689205287875584846962705),(471,9297726496392966553624),(477,67798092028711659381631302289832058928),(478,869299743725289634),(479,869299742987010207),(480,1148524020670759074),(484,7969862721992052097160),(485,70618482840465232215549145319133724708),(487,1396149973036736553),(496,2353009594838520271164598061924372),(499,911162558709718157058575302673),(504,9335137996364337029282),(507,2150098843603716468584700197396484),(509,17114734808),(513,887298196832829572),(520,1459221259950268420),(522,972865490979594373),(524,125358017388676),(528,25994783133581884581265412),(532,138554639720574),(533,140204712902846),(544,15053020595190753755202),(546,1148557009710866622),(548,3726521556856243396649),(551,96718788444595699803684905),(558,8560316189676816892036),(575,139654017376430),(577,38690312097027455539666975),(578,13134604257418381959204),(591,72845418376549429549342860),(595,8892393620597372477615),(604,9408979023552426246306),(612,139104396026076),(648,869299193432563872),(651,119688342092277903713206338),(662,138553096519884),(677,92362802372633),(692,68916741526723104842367124),(707,14905446628856175190060),(708,762606126775057607192803090452),(724,9335083925128846000281),(734,15089828501747556081668),(740,1540282755445891094),(746,104465887043734),(747,1900727),(748,76171219038349435975631020),(757,13503584177088541343790),(758,9408979023553701355727),(763,139654017433774),(766,980486596373007170792585642030),(772,3481959),(793,8892375602351109079176),(794,1031432078955454612),(795,14905541226988472623148),(816,13245338775502938030142),(833,1387138925356941337),(839,1878064822462644244),(840,1769950938648330244),(842,1787965337157812228),(844,1823994134176776196),(845,1842008532686258180),(846,1135007172259405847),(848,1612356293946572838),(850,1445719258235076628),(854,3350793),(857,119687567288493311217205314),(859,1134994527540666500),(867,3514649),(868,3547417),(870,1387139475112869917),(878,972865490711109768),(880,231981141728482844655400983932343267865469223761395716),(881,1008928926910234782),(884,1148557008100360354),(887,3547433),(888,3481897),(890,3547447),(891,1384537),(892,1783483730447679532),(894,972878135564640391),(895,1876193),(896,14942340130748496445506),(897,3726494534708589043732),(903,3547445),(910,58492968715571784309974352511724281888),(919,3547457),(920,15100879001),(921,8412530547011919970436),(922,1540300898059345990),(924,3318085),(928,1148524020133937318),(929,138548264091780),(932,92363339276341),(935,102767992528881949518528532),(938,3514709),(949,11437373169657520111635),(950,80273342496854),(953,21103786585559532746109741331061571601),(955,3514721),(959,9076667379610442653856),(961,15100993689),(966,3449191),(979,316946806270231605805400326182),(985,15237433991633413005337),(987,11474167581911739138080),(990,454893802491289620),(992,1876121),(993,8412530547011919970441),(1001,725163654659670032),(1006,9408852906269245431953),(1022,140204511576254),(1048,693275741697817789794676277265),(1053,13208440776057900425257),(1079,17114734821),(1081,1612349146516611113),(1089,9335178533160573698252),(1101,1031423831812767891),(1111,9408979023552627327135),(1112,9408663734191759048854),(1117,732894659248564768110910160904),(1137,1499289),(1140,1148524019664150688),(1144,11437553313092724842521),(1173,1540284404780949583),(1175,855784546461016217),(1176,1148524020133961878),(1177,3416421),(1179,15369429145),(1180,89464680070542517336350758),(1181,3383639),(1182,3383607),(1184,84628017358724685541613588),(1185,14093884496544566616126),(1187,232759326963668701521337565204),(1188,11437535302542707580950),(1189,1107986125795221654),(1191,2596462899286320620911296640319520),(1192,3383679),(1193,15053020599040051101762),(1198,693275741697817789794676293649),(1199,14093889002893241729086),(1200,1134995623226376222),(1201,8302007698110253547656),(1203,1612349146718314566),(1205,1769641),(1207,1612349146718314534),(1208,35062317171089653530542100),(1209,1866120348840465588042324057948172),(1211,14496546928),(1214,2596462902913688519698325548236832),(1218,1135039057156775977),(1219,2941271),(1221,1148518521434792086),(1223,1148518522240098454),(1224,3416405),(1228,99517749108884),(1232,9297848146915528572982),(1233,1134991228535906436),(1237,227807566105550905620778090504),(1239,8449478080004202184840),(1240,2089192),(1241,2596462900193605457090606491222064),(1243,14497013929),(1245,1769655),(1246,9335097462316812542088),(1247,1148524019664019609),(1249,68915449876284992429301785),(1251,3416373),(1254,26598877040946585889177620),(1259,824254950418931862),(1260,3137857),(1261,316946805937996529653279621140),(1262,17114661080),(1264,8892375584755768656008),(1267,3383655),(1268,76473450452706948768088221),(1269,1416255228739326449763992827036602632985690116),(1270,1819512527466643500),(1271,2089176),(1273,8302007725051375820960),(1274,689133764974657566),(1275,1085473624411127944),(1276,316951035850159076251772698656),(1278,53198639728292136364343429),(1279,972865490711134353),(1280,93696436785893249061896230),(1282,2531625),(1284,38387564160299237917401120),(1285,21269757464108379263739997547835686920),(1286,1144037465621381275),(1287,1148557005482795170),(1291,38689205319405180285083677),(1292,139100369043618),(1294,11363716797751875772452),(1298,11437260579666835972134),(1299,11437274089915827929119),(1300,139099899183261),(1301,19275996696640531701629421660118761508),(1303,3514711),(1308,11437553318590417379366),(1309,1531277205525930013),(1313,2596435651003860239722608381394964),(1314,316951037030912844700194488352),(1316,232759326963668714167399137302),(1318,871548175221081539510446325777),(1322,93696436785892698970439705),(1323,38386641647448567889256473),(1324,886458763938104515254779568166),(1325,14610298737421724516418),(1326,9408924951217087725728),(1329,93392766444406249623814152),(1330,38387490355314592152240172),(1331,1080949679992283157),(1336,1148524020133937302),(1342,17281748935912820717348933904443293704),(1345,287229897654938536393492840468),(1346,287229897654830446153943908360),(1351,2596366326361438861457985946959892),(1352,1148557009710989502),(1353,1148557009711120574),(1356,693273020434118520414937350149),(1362,138548934877277),(1363,16510681241),(1364,8301904124665948029087),(1365,1900697),(1366,96718788228417968478093329),(1367,1400667868462891030),(1372,2596309380212937400788363063328790),(1374,1860038329056813078),(1375,2015385),(1377,869296994543485073),(1378,16174735529),(1381,2015457),(1382,1843383),(1387,86871620378757),(1388,72544367589844176610787472),(1393,16510656728),(1394,1031421083033845924),(1395,2015473),(1396,1974455),(1399,139101174349986),(1400,7969808689242353901701),(1404,139648580722783),(1405,1974497),(1406,9334921796641302503569),(1409,7121267467951591915677),(1410,3023129),(1413,1139534415280054432),(1415,12952715316),(1419,9076667379610442522774),(1423,106390195064580722116984864),(1426,316947712484917913868308840468),(1427,3456759796463128548495021526298933375638061060),(1428,725166955476254736),(1429,13208337185018053320745),(1430,115457138711697588155244575),(1432,11437535302542707580966),(1433,9261373516625682489504),(1436,8458527408431780868292013197697044),(1437,1112516666678870180),(1440,1639371844329504817),(1446,9298028290349524762676),(1448,12953493532),(1451,9076667379610442629270),(1454,7748752017072907259816721550794784),(1457,12544308438262710738963),(1461,17281748935912820717339926705188536328),(1464,14093889002892771704891),(1465,14905446628855839596585),(1466,93696436884972440863948831),(1467,1612420065218281510),(1468,119860593524822),(1472,13023977846617617973310),(1475,12617982822367774367769),(1476,262463237560108839246212947972),(1477,108504929485408270180204552),(1480,122408425186410819356295234),(1486,1842008535035191302),(1488,8560316189677488537798),(1491,15385107025613981720601),(1492,1135039056150536257),(1493,1135039060378656865),(1508,871548476862200096563560718367),(1509,21269940117222110898395189689482346528),(1512,16510755045),(1513,981897982155882520),(1514,2015461),(1515,693273020434118520415205924886),(1520,2015401),(1522,1384601),(1523,257522055614587429940934025224),(1524,71335183677961894102401192),(1526,316941969902780279292264947734),(1527,12987079838376353341469),(1530,1499305),(1533,1499225),(1539,792320313167200005470195867671),(1540,9408979023553700946079),(1548,1842008533156143110),(1553,12148039828),(1559,13134604255219358924836),(1562,98966516727829),(1575,9372085499664435191829),(1576,15385107032211924385869),(1582,15369429161),(1584,1843369),(1585,17114636457),(1587,106692426456441132325404720),(1588,1144000077460652053),(1589,1008892088639291413),(1592,76775866167871466177216660),(1594,103670111970456603439382566),(1598,423330540405769362423107320099912896659476),(1599,9335137994716478775460),(1605,16913334398),(1607,9334872255945217851413),(1612,16912818200),(1613,12705963552945825622517542277730927706882794407650000803921941),(1614,1139510221727825944),(1619,106115018989589),(1626,1135007722082852996),(1628,138554036125822),(1631,125355667783704),(1635,16912818230),(1641,11342315587),(1643,1013431975908999321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d40048c61000d 0x260038be5000e 0x323a007cc4f101d 0xe3c5334013958a) (w 0xe6400c40159016 0x146c2658349145e 0x286463580fb048e 0x190418a838f06ce)) (q (w 0xfa400180c91846 0x244d880010646 0x4c00a8c8f000e 0x16c44d88003001e) (w 0x19d2009c0070012 0x291427185810046 0xe3464d8bd3038a 0x1a241d28807193a))) (q (q (w 0x27c65f802f0a36 0x8a417a8c6b18d2 0xccc1be838f1432 0xc7c573862d07e2) (w 0x26c400180c91846 0x1c00480010b62 0x56009833500b6 0x244d8800f0005)) (q (w 0x202c0618906801f 0x240406188048033 0x105c03884028043 0x8e31a889b137a) (w 0xa1c48180c3100d 0x6401180210b2a 0x308c00a8323001e 0x16c44d880030192)))) (q (q (q (w 0x4c00380090002 0x33402b845c8003 0x26dc0a38059044e 0x308c270807f0b52) (w 0xc06480070b62 0x1c63080010012 0x1354269800a8003 0x1c004800109a2)) (q (w 0x28642f786108003 0xe2e5808b0952 0x2ce2003c101128d 0x196c4414009938e) (w 0x3e63385548017 0x2740d28479015d 0xa414c82328027 0xad4144401584de))) (q (q (w 0x8616d86368033 0xfd2011c2970511 0x1622010c3ef0042 0xe7c5b940258c76) (w 0x2892017c3f507de 0xc9201fc3b1046e 0x1740648269140a 0x932023c149028a)) (q (w 0x28340d2404b8612 0x4e04d8013033a 0xb202bc10d12b9 0x64c4c5405986aa) (w 0x16e1e6842b02fa 0xa22035c1f70275 0x197411282f5031a 0x1d62d185cb0c5e))))) (q (q (q (q (w 0x58203cc23d01c9 0x2160d281a30182 0x11203cc35d00f1 0x13f42ab40458766) (w 0x23e0dc819e8117 0xfd41f782db0b0d 0x22e247808a812b 0x259a04bc0651531)) (q (w 0x25204cc5df083a 0x2f5a04ac08b0e02 0x95c4fb409b821a 0x10ec0278430813b) (w 0x2861648a8e813f 0x15ea052c3651385 0x98c2c5820f0aca 0xc9a054c6f10c12))) (q (q (w 0xbb2056c2631712 0x2be1c08aa906ee 0x2272058c2bb0a21 0x107c07240b58002) (w 0xa0c18240c18486 0x445940c784fe 0x33631b894e8197 0x21d2067c5ad13c1)) (q (w 0x6a40d640df8002 0x37e06f886281d7 0x1d02076c3ad16e1 0x15618a893100aa) (w 0x3ce07480f10ed9 0x3d608d81210ed9 0x80a07bc1cd1559 0x40613e82910532)))) (q (q (q (w 0x43e11e85671455 0xefa08ac2eb070d 0x77417d83f9052e 0x4be15787708233) (w 0xd4c0de80d31485 0x2d445441358612 0x4f63308872816b 0xa220a1cad90cf9)) (q (w 0x2cc409e414b8586 0x21cc3c986f5047a 0x166463a84ca827b 0x1e3452c414d847a) (w 0xa740a5414f8dea 0x52e1b586170c2a 0x54e0f288e9070d 0x19c43e6814f0f8d))) (q (q (w 0x45608a8b02829f 0x25240aac3a50ce1 0x56e25587dc82b3 0x29a0aec1c91499) (w 0x642053c4ad0b5e 0x187c3d34161874a 0xe9434385dd029e 0xe941ad83f282d3)) (q (w 0x5b64ec83ee82d7 0x146c2aa893b0401 0xdac149801882e3 0x200406988208033) (w 0x12ec22b81de82eb 0x22ec47d417b897a 0x22c41b3417d910a 0x20020bfc3151332)))))) (q (q (q (q (q (w 0x444241858002 0xc1415b80848313 0xd7402b4085818e 0x1354557834280af) (w 0xd5415240c7821a 0x6363208b168317 0x1d20c8c0df13d1 0xd5401f407581be)) (q (w 0x4661038118807f 0x15a0a5c0190295 0xc24156405789ae 0x65e6118c708327) (w 0x2220cdc63918a1 0x168400140898d16 0x6761aa8be68007 0x58204dc3570135))) (q (q (w 0x308c0bf416186b2 0x86343802082ff 0x12a087c597021d 0xd54224404b86aa) (w 0x68626a8c7c833f 0x22a204ac1c50129 0xd020d1c80d01b6 0x23d20d0c3090342)) (q (w 0xec50e41a58002 0x5b40aa41ab842e 0x4da0aac1bd074a 0x296a06cc06501b2) (w 0x1b1c51780fd170e 0x5b617d8274826f 0x2122034c1cb00d1 0x43447e41af831a)))) (q (q (q (w 0x7062eb88be8377 0x182437a87c902b1 0x22420acc3a50f26 0x93c3a041d598c2) (w 0x22fa090c1210efe 0x21c3a141df8f06 0x258c10e811d016a 0x261421789130dba)) (q (w 0x12a4255864f0f82 0x7860ed84df03aa 0x7840f3c9bb117d 0x1ef448941e189be) (w 0x22a407081d50f82 0x14d42968509105a 0x7842b18cd70a62 0x1e0c45f84df03b6))) (q (q (w 0x1f0407487c283c3 0x754129806f0e86 0x192c0ed862d15e2 0x1d0a0f6c4df03c2) (w 0x7b436e8963023a 0x784325862d15e2 0x23f208ec1db09be 0x248c0ef80450222)) (q (w 0x7c3e08afb1226 0x21240f8892703aa 0x170c0544045823a 0x177411e82df02d2) (w 0x177409e40a98b32 0x295405487168223 0x53c48986210b4a 0x8f42ee85990222))))) (q (q (q (q (w 0x203400f8687074a 0x4da054c1d5008a 0x83438987190336 0x1e420e81b30746) (w 0x71c53e407989aa 0x21240ad87e900ce 0x43426a823d00f2 0x5cc47e85931226)) (q (w 0x2a4493863f13ba 0x203400f88eb1236 0x75416f84db008a 0x144c075813880f3) (w 0x28bc21c84cb00ba 0x31c38c841b0d8e 0x8f408684d50686 0x12a449388fd074a))) (q (q (w 0x1e449183fb0b56 0x20340ea801f09b6 0x2e2c41d4079808a 0x2614489859300ce) (w 0x1bfc32787e91246 0xc2405a8011015e 0xd041cc884912c2 0x7c43a834316ea)) (q (w 0x1e44698045101a 0x136c0ea823d0a86 0x2b2c31f892711fa 0x248c41d8912803f) (w 0x249c0ea8afb0dfe 0x1c5c3048acb0c7e 0x11440681bb003e 0x188c1ba401f83ce)))) (q (q (q (w 0x41c0d74045939a 0x136c00f407981f6 0x2a611e8052803f 0x5c2057c5930bad) (w 0x31e35f86c90ef6 0x146c3b1877b0e39 0x175401288a881d7 0x12f400e817b02ce)) (q (w 0x97431086190732 0x1cd451787cb16ba 0x11ac237848d0e9a 0x146c475855502e2) (w 0x24aa075c0eb0e1e 0x3ae075876f1276 0x44607d810d1699 0x18f4086823d0341))) (q (q (w 0x31c075813a823b 0x42c07d84d3000e 0x7c484851b06da 0x31e2c981c0800f) (w 0x68a075c5971121 0x2032085c9230256 0x23ac48d811d0256 0x1640758891026f)) (q (w 0x248c08580c71152 0x1fa43e989fe81d7 0x1cbc3bb816117de 0x19d427087cd0f96) (w 0x203407d83030b02 0xe941ac80bf0906 0x146c26986890186 0x1fa205fc01f1212))))))) (q (q (q (q (q (q (w 0x1afc4248057058e 0xd743d980b300af 0x234c11e812b101a 0x21d449180eb017e) (w 0x249c28d889109a6 0x31c00f8909001a 0x672006c8910b32 0x54c0a082c900ba)) (q (w 0xb7c6038938817f 0x1c9c05f88d31756 0x17e443a8a1d138e 0x8140e780fb124e) (w 0x18f406480e1105a 0x73c0a040bf8612 0x38c4f580be818f 0x5e41a0863d1236))) (q (q (w 0xf844068309047a 0x1dac1a0810d0d3a 0x18f419a800d02f2 0x1641468891047a) (w 0x7c48484d30612 0x99400e817a817f 0x24f437887550ed6 0xcac382870b0e1a)) (q (w 0xa3411e863d139a 0xd3c131401d8612 0x234c5d581cd0922 0xdcc0af87e9130a) (w 0x242426980fb0d3a 0x17e40068891003e 0xb840ab40eb89c2 0x3aa085c26504c6)))) (q (q (q (w 0x24ec1a0892b12a6 0x20b408586eb127a 0x38407180d1173a 0x7406481a301b6) (w 0x34475891b017e 0xa34448823d066a 0x134c454830900b2 0x244a05fc01f1212)) (q (w 0x3ae44882170f82 0x3ac40681a30239 0x23ac48d80bf042e 0x2fe45480591122) (w 0x292428d84e11971 0x8f400f890909a6 0x47610b813681d7 0x21bc49383ad0dc1))) (q (q (w 0x844184891b079e 0x23ac10a82171226 0x102c59d8aa6826f 0x28bc4958953096e) (w 0x4dc38987191322 0x4740d180d1173a 0x83c10b89130b3e 0x248c31e88eb1236)) (q (w 0x1641468891017e 0x242426988a90612 0x31c34e411d803e 0x20b402e80eb01f6) (w 0x9942cf880d0192 0x244c341832b1476 0x5e44e389910de2 0xcd400687130e2e))))) (q (q (q (q (w 0x8f405f89230c7a 0x22a418480591122 0x47400f890909a6 0x28741e5870a817f) (w 0x324070882d039e 0x64c00e40c78c7a 0x1c1438589e70de2 0x1a7440680c70656)) (q (w 0x2fc1a080fb021a 0x8f431e8335001a 0x22a418480591122 0x47400f890909a6) (w 0x146c342814c803b 0x134c4918c8b021a 0x22442d2801f1212 0x2af402b88d2817f))) (q (q (w 0x249c28d80c30166 0x134c43a80bf10de 0x8f400e801f1212 0x15e448835d021a) (w 0x8bc220876b0d35 0x1afc499819b127a 0x2ce2b3823d0d82 0xee416d8213021d)) (q (w 0x1c7c4f685fd0bd6 0x1a6434a82a70f42 0xd0c2c5869b0d22 0x24f44f382d50ed6) (w 0x250205fc567047a 0x110460c84bb0a8e 0x2fc3a6877d0722 0x146c28a80b301b2)))) (q (q (q (w 0x1074060810d0a3a 0xd7411e84d301ca 0x2d02059c5670c72 0x84c2b982630b8e) (w 0x1a64153879b13da 0x182406c83430d36 0x1bac3be86f50336 0x1d7c188830f0d7e)) (q (w 0x292455e87630eb6 0x18e42b380b30996 0xd7406080571226 0x134c475891b021a) (w 0x8f4006801f1212 0x42c5a040579122 0x27b4109857304c6 0x182434c8343054e))) (q (q (w 0x1d7c188830f0dea 0x246c2658a490ec6 0x18e402b823d11d6 0x242426983910dd6) (w 0x1df4117874d003e 0x2ce2b3800d1122 0x30606480ef0e9d 0x51c18b80771345)) (q (w 0x3ec27080778ad2 0x244c31c874d0182 0x134c00e8057101a 0x10a063c01f1212) (w 0x31c52480b30622 0x7c48484d311d6 0x22443be822f047a 0x10e4898567001a)))))) (q (q (q (q (q (w 0x2ce20f81130529 0x234c2d58ba91649 0x1fa41e480330386 0x20b43a1806d00de) (w 0x32407780f101d2 0x2a9427089130c72 0x106c270807701de 0x2af426380fb0d3a)) (q (w 0x203419a80431276 0x159c059801d00ae 0x34448823d1226 0xce00f890909a6) (w 0x31d408b83370995 0x27bc49189270d0a 0x244c01984e10256 0x3400f890909a6))) (q (q (w 0x15c4068891047a 0x15c3e0880c8067 0x25441640338066 0x2fc0e787250ede) (w 0x23ac48d8017010e 0x147442485150a32 0x4ac5d5897706b2 0x159c059863907d2)) (q (w 0x138432685a51226 0x249c31f8057101a 0x8f400e80330a36 0x2424269800d1122) (w 0x1dc404a4043803e 0x20b43ab89910e5e 0x23ac48d80ef0182 0x3ec02186b680db)))) (q (q (q (w 0x244c31c806d00ee 0x25dc3268bab0b4a 0x203426984e10256 0x145428c801d00ae) (w 0x249c31f851d1092 0x7c48480330a36 0x10e448835907d2 0x297432f82930109)) (q (w 0x1ff416389bf0126 0x10c46981d9079a 0x147428d8849124e 0x15c40680330a26) (w 0x7c4848875003a 0x24c409f8120803b 0xce32089bb062a 0x1fa427d80bd1475))) (q (q (w 0x7640f7882d1092 0x242426981a903ca 0x2ccc1824043803e 0xf1c1fc82930286) (w 0xc640908a7080af 0x10c1fc80571586 0x190443a80331152 0x7445f83c71246)) (q (w 0x18f41b18a828067 0x13ec0df807900db 0x20b461a83191152 0x15c08a8ac30022) (w 0x2424269887507f2 0xf1c3208891003e 0xcc406801d117e 0x169405d87328023))))) (q (q (q (q (w 0xc5402a8ad7024e 0x1b405a8b4d0bae 0x20b408384fb01aa 0x134c0ee81e91092) (w 0x22fc448801f1212 0x6a44068669003a 0x13ec06a8a8480ab 0x16944898b510c72)) (q (w 0x134c05a81110bae 0x7445f801f1212 0x16944894057901a 0x36c5b582170c92) (w 0x2614033805706c6 0x440d480550fd2 0x134c3348033101a 0x34448801f1212))) (q (q (w 0x7445f88d30c82 0x41c59488488023 0x2c941b6877309f6 0x134c31e836301b6) (w 0x7c48486850a36 0x5743f440338352 0x24ec416876f03d2 0x1e41cb84cb09f6)) (q (w 0x6a401980b5062a 0x7445f889109a6 0x249c342851b11a6 0x7c48489230022) (w 0x15608a882c8067 0x134c43a839709f6 0x2d4202bc01f1212 0x1fa402b806d837e)))) (q (q (q (w 0x132c49d876f02ba 0x134c05a831500f2 0x242449186850a36 0x8d463a4057803e) (w 0xf1449186410692 0x1dc183832880ef 0x3426587630e1e 0x134c06d863d0d0a)) (q (w 0x248c02b83630a36 0x24240da88491122 0x1de00e88bf003e 0x8d419481990e09) (w 0x3ec03c8347060e 0x6d442483c500ee 0x36c31e8685001a 0xd8c00f89090a36))) (q (q (w 0x248c00e88bf00ae 0x92c3a140779122 0x16f41a38387002e 0x212418d8953078a) (w 0x41c03c882d000e 0x2c941b684fb01f6 0x18f41b180db00ee 0x23ac48d803300ae)) (q (w 0x234c44884d310ea 0x1a1428d801d117e 0x24244918011124e 0x1cc3a14007803e) (w 0x93a009c24b0026 0x2ac14d8033809a 0x7c1e283470026 0x22fc18c8ac30636)))))))) (q (q (q (q (q (q (q (w 0x152009c875003a 0x21d40098849142e 0x146c00e88bf09a6 0x242449189270d0a) (w 0x2340194013803e 0xf0c17b8a17105a 0xd2c5ab834d1092 0x19042698013031a)) (q (w 0x1a1428d801d117e 0x7c4848923124e 0x39c270815e8027 0x9e27080268067) (w 0x1bf2019c0330e85 0x13600e88bf09c2 0x20b2013c0270065 0x12440268027074e))) (q (q (w 0x249c34280130fd2 0x4e00f89091246 0x20b40db81150fd1 0x212449d8a170ede) (w 0x4c07d811f0996 0x7445f84d310ea 0x248c49386850a36 0x24ba009c01f1212)) (q (w 0x257c0604027878a 0x65c4c889510732 0x3ec3b8876f0baa 0x21240d88bed0aa2) (w 0xe0c41684fb004e 0x190426980b5062a 0x7c48489270a36 0x9c0218012804f)))) (q (q (q (w 0x249c3428007101a 0x7c48489230022 0x2ba4469801d117e 0x22fa003c01d117e) (w 0x702008c01d15d2 0x3dc0ab4013803a 0x1bbc01b8269004f 0x3443c389330e5e)) (q (w 0x11461780db01c6 0x85c1af863d09a6 0x36c06880268067 0x1a4122402786be) (w 0x1a6c34883bb0d56 0x1ab403489da806f 0x1c343aa84bb12a6 0x9c01b830d0656))) (q (q (w 0x1d6c3d282691256 0x18f426987270dda 0xcc207821706be 0x374029402785be) (w 0x12ec1858b8909ea 0x171c4c889c7004a 0x18f410b8933090a 0x2644c3892a806f)) (q (w 0x1161af80ac8087 0x1ddc265808f0415 0x11437586f31276 0x34425a86950d66) (w 0x24cc24285c7006e 0x18f42698027138e 0x103c206821706be 0x122013c2df0066))))) (q (q (q (q (w 0x159c013823f083e 0x34475891b1226 0x24241f48bab003a 0x4449182df003e) (w 0x1694448800706be 0x1fa40e889fc804f 0x29f402e8067072a 0xa0c15982bd046a)) (q (w 0xd2407d8cb504fa 0x263c1b281cb0122 0x224442483af07b2 0xc5449383e90c82) (w 0x2c92019c8bf016a 0x203406480ef154a 0x134c07d810702fe 0xfa40088bab0c82))) (q (q (w 0x147400e88bf016a 0x7c48480070372 0xfcc1b2880c806f 0x17540bf839901de) (w 0x11605a83e90c82 0x2682024c36501f9 0x13840f1811b082a 0x1fa40228049101a)) (q (w 0x1b243b78bc90922 0x24ec4168a5b0e5e 0x13d427d84f90ec6 0x6e401b83970996) (w 0x18e402180330a3a 0x23ac48d85a51226 0xfa45d5800d09a6 0x248c16f801f1212)))) (q (q (q (w 0x9c00388910022 0x332013c01d117e 0x123c2458b1f0e02 0x171c1b281cb001e) (w 0x13843038913101a 0x5443b787a30b4a 0x23ac48d89bb0bba 0x7445f800d09a6)) (q (w 0x224449182df1756 0xfa401389090a36 0x4c00f8011000e 0x362708034800f) (w 0xe1a008cc99000d 0x4e17d82730162 0xc200ec5b1000d 0x146c26587630e1e))) (q (q (w 0x318c0868357124e 0x134c4898c5d117e 0x18f4003801f1212 0x4a013c01101b6) (w 0x5743f4807d03d2 0x13ec49d882d0ede 0x134c43a89710b92 0x4406d801d0c7a)) (q (w 0x7c484851b000e 0x4c0868cc68027 0x322c4918011000e 0x16540624013803a) (w 0x248c013801311a6 0x7c48484d31236 0x2b140034013800e 0x146c214401d8026)))))) (q (q (q (q (q (w 0x1c009801f1212 0x8d417f87e8804f 0x9c13d8a490392 0x22fc184810d06ae) (w 0x4406d8013003a 0x1c00f890909a6 0x102c24b84348023 0xafc25e85f708fe)) (q (w 0x26bc48985d90c72 0x21d4099805d13ee 0x26440368ca705fa 0x17243b1875b0d92) (w 0x2bc45f84d3021a 0x24244d889270a36 0x246c0408593003e 0x4405a80070702))) (q (q (w 0x4c555880c8027 0x1c00880810b26 0x165448940139236 0x21d403f801d935e) (w 0x1fa403e801c804f 0x172449d876f02ba 0x248c013880d021a 0x249c45f851b0026)) (q (w 0x134c43a89b1015e 0x164c05a801f1212 0x246c00380110102 0x22fc06189268027) (w 0x19242eb8c990c7e 0x2042c9801f1212 0x234c48d80070022 0x4647e80078026)))) (q (q (q (w 0x141c5bc4013870a 0xe1405a401d8a06 0x14bc2998b78804f 0x1e00080068063) (w 0x223c31d80590355 0x4ac3e08be51222 0x248a019c12b117a 0x4ac01980b5070a)) (q (w 0x23ea019c4e11376 0x4c05a4035800e 0xde00089228027 0x27dc06782bb0045) (w 0xfe41b5814b085a 0x16ac17e80df12d6 0x23fc0e48a568047 0x1c3ef883d1166))) (q (q (w 0x10e1de83c1077e 0x12b402183890021 0x10e2d583f90296 0x2214022c70311e9) (w 0xbb41bd80108093 0x4c01a80df0086 0x13608485168087 0x42021c4d90085)) (q (w 0xcc0218053830a 0x28c02786328087 0x7a027c4a913e6 0x5dc5d040559616) (w 0xc7c00f8647009e 0x12a426d80230b56 0x8e26d8055035a 0x8c47980011211))))) (q (q (q (q (w 0x8e00980350086 0x406580450311 0x864574854b01b6 0x20f201ac011063e) (w 0x22cc4108a5703a6 0x8cc06740438352 0x25ca022c00500e2 0x1f7c37c84fb0106)) (q (w 0xeb408488f711e6 0x1b1c19e83410136 0xc94382870d127a 0x13e184835701a6) (w 0x5c02780010085 0x10b4067820f0466 0xa7c15f80a70c2a 0x173c11a804504a2))) (q (q (w 0x16ac18f81a9002a 0x25ac26882fd18c2 0x27200acac50196 0xbf430b8203085a) (w 0x5c2e58014802f 0x8c334801119a6 0x5601a896b0b56 0x440b18001065d)) (q (w 0xcc0298035002a 0x23ec01b80118026 0xa8c15840138022 0xec415485e90482) (w 0x5e50c80b4802b 0x2082010cb910041 0x444840238002 0x298c0124033910a)))) (q (q (q (w 0xd605280b4804b 0x3603d81d70019 0xb201bc001118d 0xe64215402d86b2) (w 0x2e042a840438a26 0xe943458134808b 0x13e47d88c71042 0x14e3e686f511e1)) (q (w 0x61202ac35b02a9 0x7e2d8801f06de 0x15e18483a51485 0x18a45f481010af5) (w 0x2a02ecbd10b3e 0x14c596400b888e 0x1a61be80b480a7 0x2d2036c2290169))) (q (q (w 0x252c05a4071871e 0x1de4e180b480e7 0x2d203cca0f0169 0xc7c0bb407b810e) (w 0xe00180b480fb 0x17203fc0f30169 0x1bc03f405d863e 0x1db2037c1450292)) (q (w 0xfda03fc1250246 0xeb41848341007e 0x8541088357144a 0xe2c0ba8328807f) (w 0x1c5c304858b0c36 0xcbc2ee88fd007e 0xc2409688d711ee 0x2f542cc823d06ae))))))) (q (q (q (q (q (q (w 0x23f2040c253016e 0x23ec5e8808380fa 0x1a0c12980b70102 0x21637f88f48103) (w 0x212043c86305c9 0x5d463088850e06 0xd5c09688fd0716 0xb5c0328b26810b)) (q (w 0x3b4131826501fe 0x1bc400a803f0682 0x1c2c49e89e712a2 0x8f404085990e0a) (w 0xd5c18488d711ee 0x5619780130bba 0x4a201fc11902d9 0x13ec01f87df025e))) (q (q (w 0x21c41086f70b62 0x14c41e8015110a 0xcbc00985dd0d0a 0x4c04288f28027) (w 0x169406d80488027 0x5600986490b62 0x23ca01fc72f0041 0xe2c47e4049959a)) (q (w 0x21e000883c80a7 0x23ec16f87b70419 0x18f4347408d8746 0x15e1a98056811f) (w 0x20f2048c7831165 0xe6447f832f115e 0x24f41e78a39144e 0x8f418486cd0e0a)))) (q (q (q (w 0x2561d280b88127 0x221404a8afb11f5 0x7c447f88f50e62 0x7c0d340918122) (w 0x6aa048c12d0122 0x7c31d8885034e 0x12445988f5161e 0x4b42a18091118e)) (q (w 0x1824350401f8dfe 0x17743438717029e 0x53a048c3a51472 0x17204ac23d074a) (w 0xf3c0bc88f50b96 0x1765f28885004e 0x1a1424882e11365 0x1c9204cc5990bba))) (q (q (w 0x1a240b0802d0072 0x26447d805d118e 0x8f4334801f11e6 0x61a01ccbe5110a) (w 0x7bc4638689005a 0x8f41d980390fbe 0x14840d48be5110a 0x22ca02ec01f11e6)) (q (w 0x17602e809991c6 0x148446383ab1411 0x7c4798be5110a 0x2761978abe8137) (w 0xfea02ec8fd00ba 0x1a2447d88ff09c2 0x7c47980a58d16 0x17441e81d9118e))))) (q (q (q (q (w 0xc442108b2a814f 0x280402f80630c46 0x24f44f380511416 0x58401c87250a3e) (w 0x22cc11e802d074a 0x7c47988d711c6 0x75c3ef82dd0352 0x7644638be5110a)) (q (w 0x23fc053805d107a 0xe647e84e113de 0x26c41e811f008d 0x24dc57380b711f6) (w 0xfa401c888509c2 0x11e3208be50e92 0x11c16f8ae711f5 0x11e3208be5110a))) (q (q (w 0x6e43ef800d1079 0x7c4798047039a 0x7fc47a400d813a 0x3445987490152) (w 0x221447d82df065e 0x1c94227404797ca 0x2a4c1cc83cf127a 0x221447d80470bb6)) (q (w 0x344598be50e92 0x184a023c8ff065e 0x290a00cca930032 0x4bc07085510086) (w 0x17bc5148821038a 0x13cc268863d0032 0x167c26485cb13ba 0x12a00cc74910c6)))) (q (q (q (w 0x11c00c88f50076 0x7c47988ff065e 0x22cc1848be5110a 0x127c5bc4019801a) (w 0x14140c0883d0592 0x208401e83ed0542 0x191c2688a3b0cc6 0x23d42cf84c900fa)) (q (w 0x1c940b087df0326 0x23ec4c886f10c12 0x2443898717127a 0x8f400c83a51472) (w 0x7c479800d1166 0x2f943a48039110a 0x23f400f88f3014a 0x23d40418646801b))) (q (q (w 0x16642cb88fb09c2 0x2f94442800d0b26 0x6609588fa801b 0xe8c11e802d1571) (w 0x3d44fa88b30372 0x1384037807b01f6 0x23cc345800d0072 0x221400c82df003e)) (q (w 0x9c463400d97ca 0x23d200cc8fd001a 0x38402c87030f82 0x665f288850032) (w 0x1a142ee8bfb0089 0x20f457c88ff0362 0xb61cc83c5078e 0x231a00cc0190131)))))) (q (q (q (q (q (w 0x64410800d00a6 0x662538016801b 0xe60b783a5031d 0x23fa021c7270041) (w 0x400f40458002 0x4042401f830a 0x12e200fc027003e 0xcbc2f68537003a)) (q (w 0xba023c86311fe 0x12e1b280970d32 0x279c4a886a11285 0x43ef40518bba) (w 0x14e2cb81a48003 0x24cc00483910305 0xc2c17082cd1322 0x945b586c10c46))) (q (q (w 0x1dc10b80db1062 0x2626c81c900ce 0xd942a58027006d 0x6940298009004b) (w 0x94c012400984a6 0x35407d81f8804b 0x5c0118073037a 0xdc34382df00e2)) (q (w 0x2f4402288fb004e 0x94431864100f2 0x11630e8a82804b 0xe940198c6311fd) (w 0x1141a0833f047a 0x6f400d86bf127a 0x13ec26c835b01aa 0x23ec04480008037)))) (q (q (q (w 0x1b457282f505ce 0x8d411e833b0066 0x13641ad806910c6 0x9c01b801b09f6) (w 0x340c280710046 0x18745d387268003 0x1c44fc83ef0046 0xe940e584d906b6)) (q (w 0x1bfc0d2401b8d12 0x126c00c4023833e 0x172c2cf84c9003a 0x6400e403790c6) (w 0x27a00cc8630cca 0xac05180050832 0x12a4333855d0b9a 0x16ac26d86470c4e))) (q (q (w 0xdc2d584a90032 0x4c40ac40058046 0x1bac350816b02fa 0x1a1c02880950e4a) (w 0x23ec2cc82df0bba 0xe94006880106b6 0xe94002401984a6 0x12011c01f118e)) (q (w 0x8c02380870746 0xca002c01f118e 0x22ca002c00518c2 0x162d580050bae) (w 0x8e00680db1001 0xae06b806500d5 0x2734532896f0821 0x98412d873909f2))))) (q (q (q (q (w 0xc345b1839f05a6 0xfbc1fa802f163e 0x18401586890096 0x1d5438289e700d6) (w 0x1b1c4e387270eee 0x72c1b283250e1a 0x26c447f402b8c7a 0x235c47b802b005f)) (q (w 0x1344400800511e6 0x8c00685ab0c9e 0x9545bb8610806f 0x26ac213878b04be) (w 0x13cc2058565011e 0x172c264857f0af6 0x8c01b820f016e 0x23cc0e5864f09a2))) (q (q (w 0x20041b28253000a 0x23fa011c5ab001a 0x13cc43180030036 0x3440080350992) (w 0x22cc11e800511e6 0xe2d580230bae 0x31fc2bc84130205 0x16b4317865b00ea)) (q (w 0x18a40b140238b96 0x172c2d684610af2 0x1a242058038806f 0x1924314832f0af2) (w 0x34400835b11e6 0x6442828b78808b 0x3e401b80451042 0x16b400285cb0046)))) (q (q (q (w 0xc0198ac51166 0xe9418480408047 0x110c225850e806f 0x1034207804c8083) (w 0xe9401c8b25045a 0x13641ad81cb0d12 0xbc01cc0d50c72 0x16b446b88f709f6)) (q (w 0xc0198ac51166 0x14479800d1002 0x3022017c02311ea 0x218c51488ff065e) (w 0x20840388105107a 0x3440084d9005e 0x2b14459800511e6 0x15a022c0030066))) (q (q (w 0x1c406d80450d12 0x23d431c802f1042 0xcc56288b30046 0x3440081cb0006) (w 0x22ca001c00511e6 0x4446340058026 0x25f2001c5f90006 0x1a1426881bf09f6)) (q (w 0x2b0c0ee83f88023 0x20c4582860c8047 0x8c3ef82e10922 0x1a140088af9077e) (w 0x192c47f84d10bba 0x218c31386510cb2 0x23ec2cc800d1002 0x2c141f340118006))))))))) (q (q (q (q (q (w 0x285a017c2e11062 0x1f7c011883d15f2 0x26ec1de84d1005e 0x23fc34280151166) (w 0xc47d859910c6 0x22ca00ac00d1002 0x2c0c5853f00b6 0x111415f85a511ea)) (q (w 0x18fc1e086e91526 0x199c2e180151362 0x2bbc0ba854b0022 0x23cc1c4802706f6) (w 0xc006880110c6 0x2e1c588210066 0x4600f8acd1165 0x192401d85a511e9))) (q (q (w 0x3440080130102 0x2f52009c033004e 0x5600988b30c82 0x2be42ee86850509) (w 0x2bf43718a9111fe 0x1f7c2a5802d016e 0x540208009004e 0x13cc00988b30c82)) (q (w 0x44479800b037e 0x2004431838b1042 0xcc00188fb001a 0xd406d89da8013) (w 0x23ec345803311ea 0x3440081cb0006 0x654005c009118e 0x3c01f87ac8027)))) (q (q (q (w 0x3e34582df03d6 0x253c31b82110055 0x3c24585450e02 0xb7c2cc84f909ea) (w 0x17740e5868b06ca 0x1a94010400f81b6 0x3c5e5848f164a 0x1344012863d01b6)) (q (w 0x4c47f85dd15c6 0x166446b88f70016 0x1904019836505be 0x72c00188fb0d16) (w 0x24463800d1002 0x6cc046400f8092 0x218c3748537107a 0x23fc006880106ca))) (q (q (w 0xcc001823d0032 0x3c4598009118e 0x19ec2f980168027 0x196419785070062) (w 0xc11e801911fe 0x20840498863003a 0x3c45980130a16 0x200400488c706ca)) (q (w 0x23ca009c033001a 0x2f52005c0130016 0xcc11e8019065e 0x231c001800f1166) (w 0x2f84004c00b0012 0x447a400b8c7e 0x13ec45980390036 0x23dc63088f317ea))))) (q (q (q (w 0x23fc006880111ae 0x231c41080090016 0x10a000c02700e2 0x4bc0478b250116) (w 0x26dc268863d09f6 0x72c1b088d711ee 0x3e006880101a6 0x22cc02a8619009d)) (q (w 0x344008165001e 0x3e1f488fb0bba 0x4005803711fd 0x4e00688010396) (w 0xa426880db0141 0x41b085b1136e 0x1fc004800d1002 0x22cc12389d701f6))) (q (q (w 0x3c4108a290026 0x218c0e5803d107a 0x24001800d1002 0x3e000800b11fe) (w 0x16c432485d70009 0x34400800f118e 0x23ca000c0010012 0x6004800118c2)) (q (w 0x1a14463801111e5 0x23fc00188fb0d0e 0x1c47e80010016 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h41 h42 h51 h59 h62 h92 h94 h100 h107 h122 h124 h128
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3930 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),Z2869⟩,⟨⟨Z258,Z4020,Z258,Z258⟩,(R u85 Z1064 85),(R u101 Z1997 101),(R Z3261 u128 128)⟩,⟨⟨Z516,Z4133,Z516,Z516⟩,Z1228,(R Z2353 u62 62),Z3540⟩,⟨(R u94 Z717 94),(R u94 Z1537 94),(R u51 Z2600 51),Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3951 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,(R Z1787 u36 36),(R u57 Z2925 57)⟩,⟨⟨(R Z349 u69 69),Z4042,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1130 21),(R u100 Z2048 100),Z3333⟩,⟨⟨Z546,Z4161,Z546,Z546⟩,Z1296,Z2392,Z3611⟩,⟨Z773,Z1558,(R u100 Z2685 100),Z3825⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3973,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u51 Z954 51),(R u37 (R Z1888 u5 5) 37),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1169 85),Z2175,Z3433⟩,⟨(R Z612 u92 92),(R Z1365 u59 59),(R Z2434 u107 107),Z3665⟩,⟨Z791,Z1583,(R u101 (R u85 Z2746 85) 101),Z3880⟩⟩,⟨⟨⟨Z149,(R Z3997 u107 107),Z149,Z149⟩,Z1008,(R u101 Z1936 101),(R u121 Z3144 121)⟩,⟨⟨(R u42 Z478 42),Z4088,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1201,(R u124 (R u100 Z2269 100) 124),Z3488⟩,⟨(R Z669 u69 69),Z1406,(R Z2486 u128 128),Z3722⟩,⟨Z813,Z1602,(R u51 Z2813 51),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),Z2882⟩,⟨⟨(R Z270 u5 5),Z4026,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),Z2011,Z3274⟩,⟨⟨Z520,(R Z4139 u62 62),Z520,Z520⟩,(R u57 Z1239 57),Z2370,Z3566⟩,⟨Z748,(R u94 Z1541 94),(R (R u51 Z2615 51) u59 59),Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3956,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,(R u100 Z1859 100),(R u121 Z2936 121)⟩,⟨⟨Z401,(R Z4048 u62 62),Z401,Z401⟩,(R u21 Z1141 21),(R u100 Z2054 100),Z3351⟩,⟨(R Z562 u107 107),(R Z1311 u30 30),Z2400,Z3616⟩,⟨Z777,Z1562,(R u100 Z2689 100),Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3979 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R u101 Z1892 101),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,Z1182,(R Z2192 u41 41),Z3439⟩,⟨(R Z616 u92 92),(R Z1389 u92 92),Z2450,Z3690⟩,⟨Z795,Z1587,(R Z2777 u62 62),Z3884⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4002,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1015,Z1958,Z3211⟩,⟨⟨Z488,Z4096,Z488,Z488⟩,Z1215,(R u101 Z2304 101),Z3506⟩,⟨(R Z694 u30 30),(R Z1470 u30 30),(R Z2537 u115 115),Z3749⟩,⟨Z817,Z1606,(R u51 Z2824 51),(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,(R Z1735 u36 36),(R Z2906 u128 128)⟩,⟨⟨(R Z298 u69 69),(R Z4032 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1103 85),Z2031,Z3319⟩,⟨⟨Z531,Z4144,Z531,Z531⟩,(R u57 Z1251 57),(R Z2380 u106 106),Z3572⟩,⟨Z754,(R u94 Z1546 94),(R (R u51 Z2620 51) u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3961,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u100 Z1865 100),(R u121 Z2941 121)⟩,⟨⟨Z405,Z4052,Z405,Z405⟩,Z1154,(R u42 Z2132 42),Z3375⟩,⟨Z570,(R u94 Z1331 94),Z2412,Z3620⟩,⟨Z781,Z1571,(R u124 (R u100 Z2693 100) 124),Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z988 u115 115),(R u101 (R Z1904 u69 69) 101),Z3105⟩,⟨⟨(R u42 Z469 42),Z4075,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1191,Z2223,Z3449⟩,⟨Z621,Z1393,Z2458,Z3710⟩,⟨Z805,Z1592,Z2796,Z3896⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4010,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1039 u92 92),(R u37 Z1969 37),(R Z3233 u59 59)⟩,⟨⟨Z499,Z4102,Z499,Z499⟩,Z1219,Z2325,Z3512⟩,⟨(R u94 Z703 94),(R u85 Z1487 85),Z2562,Z3759⟩,⟨Z821,(R Z1630 u30 30),Z2842,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,Z899,(R Z1763 u106 106),(R u57 Z2915 57)⟩,⟨⟨Z331,Z4036,Z331,Z331⟩,(R u85 Z1109 85),(R u100 Z2044 100),Z3325⟩,⟨⟨Z539,Z4155,Z539,Z539⟩,(R u121 Z1274 121),Z2387,Z3578⟩,⟨Z764,Z1553,(R u51 Z2654 51),Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3966,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u51 Z943 51),(R u100 Z1869 100),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R Z429 u41 41),Z4059,(R Z429 u41 41),(R Z429 u41 41)⟩,(R u85 Z1159 85),(R u42 (R Z2139 u41 41) 42),Z3412⟩,⟨Z590,Z1349,Z2424,Z3639⟩,⟨Z787,Z1577,(R u37 (R u21 Z2720 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,Z994,(R u37 Z1911 37),(R u121 Z3132 121)⟩,⟨⟨(R u42 Z474 42),(R Z4084 u107 107),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1196,(R u42 Z2236 42),Z3456⟩,⟨Z645,Z1399,Z2463,Z3716⟩,⟨Z809,Z1598,Z2804,Z3902⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4016,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1057 21),(R u101 Z1986 101),Z3257⟩,⟨⟨(R Z510 u106 106),(R Z4128 u107 107),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1223,(R u42 Z2340 42),Z3521⟩,⟨(R u94 Z709 94),(R u94 Z1529 94),(R Z2588 u122 122),Z3763⟩,⟨Z827,(R (R Z1657 u92 92) u128 128),Z2859,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3931,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),Z2878⟩,⟨⟨Z261,Z4021,Z261,Z261⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R Z3262 u128 128)⟩,⟨⟨Z517,Z4135,Z517,Z517⟩,Z1230,Z2358,Z3559⟩,⟨Z719,(R u94 Z1538 94),(R u51 Z2601 51),Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,Z920,(R u100 Z1798 100),(R u57 Z2927 57)⟩,⟨⟨(R Z352 u69 69),Z4044,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1131 21),(R u100 Z2049 100),Z3337⟩,⟨⟨Z550,(R Z4163 u62 62),Z550,Z550⟩,Z1302,Z2394,Z3613⟩,⟨Z774,Z1559,Z2686,Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3975,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u51 Z956 51),(R u101 Z1889 101),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z447 65),Z4065,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1170 85),Z2177,Z3434⟩,⟨Z613,(R Z1366 u59 59),Z2435,Z3666⟩,⟨Z792,Z1584,Z2753,Z3881⟩⟩,⟨⟨⟨Z153,(R Z3998 u107 107),Z153,Z153⟩,Z1011,(R u101 Z1937 101),(R u94 Z3194 94)⟩,⟨⟨(R u42 Z479 42),Z4092,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1202,Z2276,Z3491⟩,⟨(R Z670 u69 69),Z1408,(R Z2487 u128 128),Z3724⟩,⟨Z814,Z1603,Z2814,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z873 65) 85),Z1712,Z2883⟩,⟨⟨Z284,Z4028,Z284,Z284⟩,Z1076,Z2019,Z3284⟩,⟨⟨Z521,Z4140,Z521,Z521⟩,(R u57 Z1242 57),Z2371,Z3568⟩,⟨Z749,(R u94 Z1542 94),(R (R u51 Z2616 51) u59 59),Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3957,(R u65 Z65 65),(R u65 Z65 65)⟩,Z925,(R u100 Z1861 100),(R u121 Z2937 121)⟩,⟨⟨Z402,Z4049,Z402,Z402⟩,(R u21 Z1142 21),(R u100 Z2055 100),Z3352⟩,⟨(R Z564 u107 107),Z1312,Z2401,Z3617⟩,⟨Z778,Z1563,(R u124 (R u100 Z2690 100) 124),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R u65 Z116 65),(R u65 Z116 65)⟩,Z979,(R u101 Z1895 101),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u42 Z463 42),Z4071,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1187,(R (R Z2193 u41 41) u59 59),Z3445⟩,⟨(R Z617 u92 92),(R Z1390 u92 92),Z2451,Z3696⟩,⟨Z796,Z1588,Z2790,Z3885⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4006,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1016,(R u37 Z1959 37),Z3213⟩,⟨⟨Z491,(R Z4099 u62 62),Z491,Z491⟩,Z1216,(R u101 Z2311 101),Z3508⟩,⟨(R Z696 u30 30),(R u94 (R u85 Z1475 85) 94),Z2541,Z3752⟩,⟨Z818,(R Z1627 u30 30),Z2830,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,Z896,(R u100 Z1750 100),(R Z2907 u128 128)⟩,⟨⟨Z305,Z4033,Z305,Z305⟩,(R u94 (R u85 Z1104 85) 94),(R Z2034 u36 36),Z3321⟩,⟨⟨Z532,(R Z4146 u62 62),Z532,Z532⟩,Z1256,Z2382,Z3574⟩,⟨Z757,(R u94 Z1547 94),Z2647,Z3792⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3963,(R u65 Z70 65),(R u65 Z70 65)⟩,Z934,(R u100 Z1866 100),(R u121 Z2942 121)⟩,⟨⟨Z406,(R Z4055 u107 107),Z406,Z406⟩,(R u85 Z1156 85),(R u42 Z2133 42),Z3385⟩,⟨Z587,(R (R Z1338 u92 92) u122 122),Z2416,Z3632⟩,⟨Z783,Z1572,(R u37 (R u21 Z2710 21) 37),Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,(R u37 Z1907 37),(R u57 Z3117 57)⟩,⟨⟨Z471,(R Z4077 u62 62),Z471,Z471⟩,Z1193,(R u42 Z2224 42),Z3451⟩,⟨Z622,Z1395,Z2459,Z3712⟩,⟨Z806,Z1595,Z2797,Z3897⟩⟩,⟨⟨⟨Z178,(R Z4013 u62 62),Z178,Z178⟩,(R Z1040 u92 92),(R u37 Z1970 37),(R Z3234 u59 59)⟩,⟨⟨Z502,(R Z4124 u107 107),Z502,Z502⟩,Z1220,Z2329,Z3514⟩,⟨(R u94 Z705 94),(R u85 Z1490 85),Z2563,Z3760⟩,⟨Z822,Z1631,Z2852,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,Z1765,(R u57 Z2916 57)⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,(R u94 (R u85 Z1110 85) 94),Z2045,Z3327⟩,⟨⟨Z541,(R Z4158 u62 62),Z541,Z541⟩,(R u121 Z1277 121),Z2388,Z3579⟩,⟨Z766,Z1554,Z2660,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3967,(R u1 Z92 1),(R u1 Z92 1)⟩,Z944,(R u100 Z1870 100),(R u57 Z2955 57)⟩,⟨⟨(R u65 Z434 65),Z4060,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1166 85),(R u42 (R Z2140 u41 41) 42),Z3418⟩,⟨Z591,Z1358,Z2428,Z3651⟩,⟨Z788,Z1579,(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨Z139,Z3988,Z139,Z139⟩,Z995,(R u37 Z1913 37),(R u121 Z3137 121)⟩,⟨⟨(R u42 Z475 42),Z4085,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1197,(R u124 (R u100 Z2266 100) 124),Z3458⟩,⟨Z648,Z1400,Z2468,Z3718⟩,⟨Z810,Z1599,Z2806,Z3903⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4017,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R Z3258 u128 128)⟩,⟨⟨Z512,(R Z4129 u107 107),Z512,Z512⟩,Z1225,(R u42 Z2342 42),Z3522⟩,⟨(R u94 Z713 94),(R u94 Z1530 94),(R Z2589 u122 122),Z3764⟩,⟨Z829,Z1659,Z2861,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),Z2880⟩,⟨⟨Z262,(R Z4024 u107 107),Z262,Z262⟩,(R u85 Z1068 85),(R u101 Z1999 101),Z3272⟩,⟨⟨Z518,Z4136,Z518,Z518⟩,Z1231,Z2365,Z3563⟩,⟨Z724,(R u94 Z1539 94),(R u51 Z2604 51),Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R (R Z1817 u107 107) u115 115),(R (R u57 (R Z2929 u41 41) 57) u59 59)⟩,⟨⟨Z365,Z4045,Z365,Z365⟩,(R u21 Z1133 21),(R u100 Z2050 100),Z3339⟩,⟨⟨Z555,Z4164,Z555,Z555⟩,(R Z1309 u30 30),Z2395,Z3614⟩,⟨Z775,Z1560,(R u124 (R u100 Z2687 100) 124),Z3827⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3976,(R u1 Z103 1),(R u1 Z103 1)⟩,Z957,(R u101 Z1890 101),(R u124 Z3086 124)⟩,⟨⟨(R u65 Z449 65),Z4066,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1171 85),Z2179,Z3436⟩,⟨(R Z614 u92 92),(R Z1367 u59 59),Z2437,Z3668⟩,⟨Z793,Z1585,Z2765,Z3882⟩⟩,⟨⟨⟨Z155,Z3999,Z155,Z155⟩,Z1013,(R u101 Z1940 101),(R u94 Z3204 94)⟩,⟨⟨Z480,Z4094,Z480,Z480⟩,Z1213,(R u37 Z2278 37),Z3495⟩,⟨Z671,Z1411,Z2488,Z3733⟩,⟨Z815,Z1604,Z2815,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3938 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z875 65) 85),(R u42 Z1729 42),Z2884⟩,⟨⟨Z287,Z4029,Z287,Z287⟩,(R u21 Z1077 21),Z2020,Z3317⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,(R u57 Z1245 57),Z2375,Z3569⟩,⟨Z751,(R u94 Z1544 94),(R (R u51 Z2618 51) u59 59),Z3787⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3959 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,Z929,(R u100 Z1862 100),(R u121 Z2938 121)⟩,⟨⟨Z403,Z4050,Z403,Z403⟩,(R u21 Z1143 21),(R u100 Z2056 100),Z3359⟩,⟨Z565,(R Z1313 u30 30),Z2406,Z3618⟩,⟨Z779,Z1566,(R u124 Z2691 124),Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z984 u115 115),(R u101 Z1896 101),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z465,Z4073,Z465,Z465⟩,Z1188,(R (R Z2194 u41 41) u59 59),Z3446⟩,⟨Z618,(R Z1391 u92 92),Z2456,Z3707⟩,⟨Z797,Z1589,Z2793,Z3886⟩⟩,⟨⟨⟨Z172,Z4007,Z172,Z172⟩,Z1022,(R u37 Z1960 37),Z3227⟩,⟨⟨Z496,(R Z4100 u62 62),Z496,Z496⟩,Z1217,(R u101 Z2317 101),Z3509⟩,⟨(R Z697 u30 30),(R u94 (R u85 Z1478 85) 94),Z2551,Z3756⟩,⟨Z819,(R Z1628 u30 30),Z2840,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,(R u100 Z1751 100),(R Z2910 u128 128)⟩,⟨⟨Z308,Z4034,Z308,Z308⟩,(R u85 Z1105 85),(R u100 Z2042 100),Z3322⟩,⟨⟨Z533,Z4147,Z533,Z533⟩,(R u121 Z1265 121),Z2383,Z3575⟩,⟨Z760,(R u94 Z1550 94),(R u51 Z2648 51),Z3797⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3964,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R u100 Z1867 100),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1157 85),(R u42 Z2135 42),Z3401⟩,⟨Z588,Z1341,Z2417,Z3635⟩,⟨Z784,Z1573,(R u37 (R u21 Z2716 21) 37),Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,Z992,(R u37 Z1909 37),(R u57 Z3118 57)⟩,⟨⟨(R u42 Z472 42),Z4078,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1194,(R u42 Z2227 42),Z3452⟩,⟨(R Z640 u5 5),Z1396,Z2460,Z3713⟩,⟨Z807,Z1596,Z2802,Z3900⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4014 u62 62),(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1041 u92 92),(R u37 Z1972 37),(R Z3236 u59 59)⟩,⟨⟨(R Z507 u106 106),(R Z4125 u107 107),(R Z507 u106 106),(R Z507 u106 106)⟩,Z1221,(R u42 Z2330 42),Z3515⟩,⟨(R u94 Z707 94),(R u85 Z1493 85),Z2565,Z3761⟩,⟨Z823,(R Z1632 u30 30),(R Z2855 u115 115),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3946,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,(R u51 Z1782 51),(R u57 Z2918 57)⟩,⟨⟨Z335,(R Z4040 u107 107),Z335,Z335⟩,(R u94 (R u85 Z1111 85) 94),Z2046,Z3328⟩,⟨⟨Z543,(R Z4159 u62 62),Z543,Z543⟩,Z1282,Z2389,Z3591⟩,⟨Z771,Z1556,(R (R Z2673 u36 36) u60 60),Z3821⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3971 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u51 Z945 51),(R u37 Z1875 37),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1167 85),(R u42 (R Z2141 u41 41) 42),Z3424⟩,⟨Z595,(R Z1363 u59 59),(R Z2429 u107 107),Z3661⟩,⟨Z789,Z1580,(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,Z1001,(R u101 Z1932 101),(R u121 Z3138 121)⟩,⟨⟨Z476,Z4086,Z476,Z476⟩,Z1199,(R u100 Z2267 100),Z3460⟩,⟨(R Z666 u69 69),Z1402,(R Z2482 u128 128),Z3719⟩,⟨Z811,Z1600,(R u51 Z2811 51),Z3904⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4018,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1060 85),(R u101 Z1995 101),(R Z3259 u128 128)⟩,⟨⟨Z513,(R (R Z4131 u62 62) u107 107),Z513,Z513⟩,Z1226,Z2344,Z3524⟩,⟨Z715,(R u94 Z1533 94),(R Z2591 u122 122),Z3775⟩,⟨Z830,(R u37 (R u1 Z1666 1) 37),Z2863,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),Z2881⟩,⟨⟨Z267,Z4025,Z267,Z267⟩,(R u85 Z1073 85),(R u101 Z2000 101),Z3273⟩,⟨⟨Z519,Z4137,Z519,Z519⟩,Z1235,Z2369,Z3564⟩,⟨Z747,(R u94 Z1540 94),(R u51 Z2613 51),Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,Z923,(R u100 Z1855 100),(R u121 Z2935 121)⟩,⟨⟨Z400,Z4046,Z400,Z400⟩,(R u21 Z1140 21),Z2051,Z3341⟩,⟨⟨(R Z560 u107 107),(R Z4167 u62 62),(R Z560 u107 107),(R Z560 u107 107)⟩,(R Z1310 u30 30),Z2399,Z3615⟩,⟨Z776,Z1561,(R u124 Z2688 124),Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3977,(R u1 Z104 1),(R u1 Z104 1)⟩,Z967,(R u101 Z1891 101),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z455,(R Z4069 u107 107),Z455,Z455⟩,Z1180,(R (R Z2191 u41 41) u59 59),Z3437⟩,⟨(R Z615 u92 92),(R Z1388 u92 92),Z2439,Z3670⟩,⟨Z794,Z1586,Z2766,Z3883⟩⟩,⟨⟨⟨Z158,Z4000,Z158,Z158⟩,Z1014,(R u101 Z1941 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z486,Z4095,Z486,Z486⟩,Z1214,(R Z2299 u41 41),Z3505⟩,⟨Z678,(R u21 Z1462 21),(R u57 (R u51 Z2490 51) 57),Z3746⟩,⟨Z816,Z1605,(R u51 Z2823 51),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,Z883,(R u42 Z1732 42),Z2885⟩,⟨⟨Z288,Z4030,Z288,Z288⟩,(R u21 Z1080 21),Z2025,Z3318⟩,⟨⟨Z528,Z4143,Z528,Z528⟩,(R u57 Z1248 57),(R Z2377 u106 106),Z3570⟩,⟨Z753,(R u94 Z1545 94),(R (R u51 Z2619 51) u59 59),Z3789⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3960,(R u65 Z67 65),(R u65 Z67 65)⟩,Z930,(R u100 Z1863 100),(R u121 Z2939 121)⟩,⟨⟨Z404,Z4051,Z404,Z404⟩,(R u21 Z1144 21),(R (R Z2112 u106 106) u107 107),Z3372⟩,⟨Z566,(R Z1314 u30 30),Z2411,Z3619⟩,⟨Z780,Z1569,(R u100 Z2692 100),Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z985 u115 115),(R u101 Z1901 101),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u42 Z466 42),Z4074,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1189,(R (R Z2196 u41 41) u59 59),Z3447⟩,⟨Z619,(R Z1392 u92 92),Z2457,Z3708⟩,⟨Z804,Z1591,Z2794,Z3895⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4009,(R u100 Z176 100),(R u100 Z176 100)⟩,(R Z1037 u92 92),(R u37 Z1961 37),(R Z3232 u59 59)⟩,⟨⟨Z497,Z4101,Z497,Z497⟩,Z1218,(R u101 Z2322 101),Z3510⟩,⟨(R u94 Z700 94),(R u94 (R u85 Z1481 85) 94),Z2557,Z3758⟩,⟨Z820,(R Z1629 u30 30),Z2841,Z3919⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,Z898,(R u100 Z1754 100),(R Z2911 u128 128)⟩,⟨⟨(R Z323 u5 5),Z4035,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u94 (R u85 Z1107 85) 94),(R u100 Z2043 100),Z3323⟩,⟨⟨Z536,Z4154,Z536,Z536⟩,(R u121 Z1271 121),Z2385,Z3577⟩,⟨Z763,(R u94 Z1551 94),(R u51 Z2651 51),Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3965,(R u1 Z90 1),(R u1 Z90 1)⟩,Z941,(R u100 Z1868 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z411 1),Z4057,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1158 85),(R u42 (R Z2138 u41 41) 42),Z3405⟩,⟨Z589,Z1347,Z2418,Z3637⟩,⟨Z786,Z1574,(R u37 (R u21 Z2719 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,Z993,(R u37 Z1910 37),(R u57 Z3124 57)⟩,⟨⟨Z473,(R Z4083 u107 107),Z473,Z473⟩,Z1195,Z2230,Z3454⟩,⟨(R Z643 u5 5),Z1397,Z2461,Z3715⟩,⟨Z808,Z1597,Z2803,Z3901⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4015,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1044 21),(R u101 Z1985 101),(R Z3237 u59 59)⟩,⟨⟨(R Z509 u106 106),(R Z4127 u107 107),(R Z509 u106 106),(R Z509 u106 106)⟩,Z1222,(R u42 Z2336 42),Z3517⟩,⟨Z708,(R u94 Z1527 94),Z2567,Z3762⟩,⟨Z825,(R u94 Z1634 94),(R Z2858 u115 115),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,Z903,(R u51 Z1785 51),(R u57 Z2923 57)⟩,⟨⟨Z346,Z4041,Z346,Z346⟩,Z1129,Z2047,Z3331⟩,⟨⟨Z544,Z4160,Z544,Z544⟩,Z1288,Z2390,Z3608⟩,⟨Z772,Z1557,(R u124 Z2684 124),Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3972,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u51 Z946 51),(R u37 Z1879 37),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u65 Z441 65),(R Z4063 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1168 85),(R u42 (R Z2142 u41 41) 42),Z3432⟩,⟨Z598,(R Z1364 u59 59),(R Z2430 u107 107),Z3663⟩,⟨Z790,Z1582,(R u101 (R u85 Z2745 85) 101),Z3875⟩⟩,⟨⟨⟨Z147,Z3991,Z147,Z147⟩,Z1005,(R u101 Z1934 101),(R u121 Z3143 121)⟩,⟨⟨(R u42 Z477 42),Z4087,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1200,(R u124 Z2268 124),Z3467⟩,⟨(R Z668 u69 69),Z1405,(R Z2484 u128 128),Z3721⟩,⟨Z812,Z1601,(R u51 Z2812 51),(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4019,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1062 85),(R u101 Z1996 101),(R Z3260 u128 128)⟩,⟨⟨Z515,(R Z4132 u107 107),Z515,Z515⟩,Z1227,(R u42 Z2347 42),Z3525⟩,⟨(R u94 Z716 94),(R u94 Z1536 94),(R Z2593 u122 122),Z3776⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2866,Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
