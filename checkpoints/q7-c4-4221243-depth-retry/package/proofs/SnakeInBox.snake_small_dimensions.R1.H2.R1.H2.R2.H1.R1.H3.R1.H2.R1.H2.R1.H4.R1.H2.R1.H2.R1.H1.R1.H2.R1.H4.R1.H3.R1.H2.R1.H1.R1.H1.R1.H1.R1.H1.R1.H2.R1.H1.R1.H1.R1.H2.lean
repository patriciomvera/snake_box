import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (lf 106113677910173) (lf 140200551866551) (lf 15638241449)) (node (node (lf 92918464454789) (lf 100065759117336) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 1695949) (lf 1007715)) (node (node (lf 99516071190675) (lf 16107462768) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605737) (lf 1531287651155116100) (lf 3318163)) (node (node (lf 10404369013426366930962) (lf 17047249022) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437260579666835947542) (lf 123710025097375) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 123708011454617) (lf 96718788228421268288241696) (lf 13429734148749316948012)) (node (node (lf 87420906365063) (lf 98966515908636) (lf 87420906365063) (lf 87420906365063)) (lf 1044928033423917192) (lf 14832738501) (lf 2089207)) (node (node (lf 47830433718279) (lf 16912810024) (lf 47830433718279) (lf 47830433718279)) (lf 97318390276241) (lf 6510288983) (lf 3391763)) (node (node (lf 85837127663781805736230924) (lf 131956697071716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 31339772715033) (lf 106390194929471084095471648) (lf 3350935))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 55528894308389) (lf 1728707) (lf 8523735119)) (node (node (lf 7674638256168252833928) (lf 105563719991326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315234853) (lf 14966989007) (lf 139105067180253)) (node (node (lf 100615985488007) (lf 13087719478) (lf 100615985488007) (lf 100615985488007)) (lf 3959873587) (lf 9224371956933029675162) (lf 3293467)) (node (lf 88521357615255) (lf 35738222026781) (lf 107598678076773038304280644) (lf 3244363))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (lf 8412526040113556504708) (lf 15637995657) (lf 111225898279995991999184976)) (node (node (lf 29138736029715) (lf 12885426211) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 15101206735) (lf 1148555360443678910)) (node (node (lf 84628054252200188107210760) (lf 131954281152576) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33538661720085) (lf 53332690034775) (lf 3457321)) (node (lf 53328528793625) (lf 69823216705591) (lf 1612349146718289990) (lf 3473751)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954585) (lf 140200551833759) (lf 1908905)) (node (node (lf 10268844169) (lf 10201251864) (lf 10268844169) (lf 10268844169)) (lf 26940786663433) (lf 1794255) (lf 2056439)) (node (node (lf 99516071190661) (lf 17046986878) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446957) (lf 1531287651154952212) (lf 3449251)) (node (node (lf 102814874558611) (lf 1925206) (lf 102814874558611) (lf 102814874558611)) (lf 105015642742935) (lf 1008928926708908190) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (lf 303139) (lf 106115624206496) (lf 139104396091597)) (node (node (lf 113811198828687) (lf 10469687324) (lf 113811198828687) (lf 113811198828687)) (lf 876603) (lf 14832738445) (lf 2015464)) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833297) (lf 1843417) (lf 3277079)) (node (node (lf 88521223348365) (lf 16108052592) (lf 88521223348365) (lf 88521223348365)) (lf 35737953443865) (lf 123709890961569) (lf 3473729))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (lf 55528894275589) (lf 6778560517) (lf 140203907735727)) (node (node (lf 10109040946669330530323) (lf 123155906297886) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 15906250925) (lf 16040714439) (lf 139105000063196)) (node (node (lf 819742003734659206) (lf 12214689846) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550840499) (lf 6510321741) (lf 3522845)) (node (lf 122608365592727) (lf 35738221912093) (lf 130307766132963) (lf 3457359))) (node (node (node (lf 22541129293831) (lf 125353990062096) (lf 22541129293831) (lf 22541129293831)) (lf 30239321546759) (lf 14564335753) (lf 111225898279995991730552880)) (node (node (lf 3556941843) (lf 1335363) (lf 3556941843) (lf 3556941843)) (lf 12819243183) (lf 123709085573265) (lf 70927023743073)) (node (node (lf 119307817394325) (lf 1597526) (lf 119307817394325) (lf 119307817394325)) (lf 93091568007182266614972436) (lf 53332690001951) (lf 3195179)) (node (lf 18143888220177) (lf 96114251527134608856825886) (lf 1612349146315407398) (lf 3293533)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 9371810785588751483038) (lf 1007723)) (node (node (lf 86321394720901) (lf 15771828248) (lf 86321394720901) (lf 86321394720901)) (lf 57727649128457) (lf 6241787981) (lf 2056419)) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 48934106488855) (lf 3178761)) (node (node (lf 981886983818403986) (lf 125359358771296) (lf 981886983818403986) (lf 981886983818403986)) (lf 1107986125593821334) (lf 1843297) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 1351843) (lf 106115624206496) (lf 8855504637150434525356)) (node (node (lf 26939175837705) (lf 131951865233436) (lf 26939175837705) (lf 26939175837705)) (lf 1532079) (lf 5436465223) (lf 2056315)) (node (node (lf 84023517546404981246148614) (lf 125356405981236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132504104607889) (lf 1794139) (lf 3408153)) (node (node (lf 990879889489084564) (lf 17047576702) (lf 990879889489084564) (lf 990879889489084564)) (lf 8254906427) (lf 1013430876934635680) (lf 3178821))) (node (node (node (lf 4764917767) (lf 83572547584016) (lf 4764917767) (lf 4764917767)) (lf 125905692598437) (lf 1026932878448541828) (lf 1144045712696787118)) (node (node (lf 14161191059) (lf 16912728094) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 16040714383) (lf 69827243532351)) (node (node (lf 31337759301653) (lf 139650191573046) (lf 31337759301653) (lf 31337759301653)) (lf 6863008549520194945170) (lf 139103322218715) (lf 3227941)) (node (lf 8191210140627843104910) (lf 1564735) (lf 1062977070778040484) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 16912613392) (lf 22541666230281) (lf 22541666230281)) (lf 3691307015) (lf 1044949476048404616) (lf 132507057856689)) (node (node (lf 1677893637) (lf 15033172003) (lf 1677893637) (lf 1677893637)) (lf 12819226767) (lf 132506252353741) (lf 3162371)) (node (node (lf 972861642219094152) (lf 15302418532) (lf 972861642219094152) (lf 972861642219094152)) (lf 99517749035156) (lf 52232909938719) (lf 3326251)) (node (lf 53328528777233) (lf 140200686117051) (lf 7584161833) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (lf 123705863938193) (lf 35738356260913) (lf 2056427)) (node (node (lf 17043571204103) (lf 86871887822876) (lf 17043571204103) (lf 17043571204103)) (lf 89464347826477860678582280) (lf 7315628109) (lf 1126035161941164210)) (node (node (lf 17044108140551) (lf 125355600674856) (lf 17044108140551) (lf 17044108140551)) (lf 106114751783057) (lf 1540282755513507862) (lf 3211535)) (node (node (lf 51131384569883) (lf 16913268832) (lf 51131384569883) (lf 51131384569883)) (lf 31339772813353) (lf 70925010313249) (lf 3211583))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 581699) (lf 7584211023)) (node (node (lf 7674566190327676371080) (lf 10940039198) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703013) (lf 7449731143) (lf 17114833147)) (node (node (lf 87421443301511) (lf 16912908340) (lf 87421443301511) (lf 87421443301511)) (lf 1466419) (lf 14832853203) (lf 3522841)) (node (lf 34636831121431) (lf 12550824091) (lf 1876069) (lf 3227975))) (node (node (node (lf 13355786375) (lf 92368640737296) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 12027664488512300269574) (lf 70926084202545)) (node (node (lf 14161240211) (lf 12080021539) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 53331750412305) (lf 14093889002892771967038)) (node (node (lf 84626873552489231146975240) (lf 123158187999296) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33538661834773) (lf 139103322218653) (lf 3326247)) (node (lf 18144022470673) (lf 35738356211743) (lf 7449944103) (lf 3539285))) (node (node (node (lf 9731907719) (lf 10200834072) (lf 9731907719) (lf 9731907719)) (lf 100616656707719) (lf 647245) (lf 1085497268139327664)) (node (node (lf 3557007381) (lf 1925155) (lf 3557007381) (lf 3557007381)) (lf 35737416622121) (lf 132506252353681) (lf 3252619)) (node (node (lf 17044376608787) (lf 16107724912) (lf 17044376608787) (lf 17044376608787)) (lf 34638441930775) (lf 105785658228184424664121374) (lf 3375413)) (node (lf 53330676293657) (lf 106115691307167) (lf 16175145189) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (lf 123705863954589) (lf 140200551866527) (lf 1974505)) (node (node (lf 9731907717) (lf 105563317338136) (lf 9731907717) (lf 9731907717)) (lf 22542605918217) (lf 1679555) (lf 1007667)) (node (node (lf 99516339626131) (lf 2064419) (lf 99516339626131) (lf 99516339626131)) (lf 26941055115281) (lf 1531274456746983444) (lf 3326211)) (node (node (lf 10404369013426501148690) (lf 15033172054) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437233557518980268054) (lf 140202833862815) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (lf 123708011454609) (lf 96718788228421268288176160) (lf 13429720636300764741676)) (node (node (lf 113809185431687) (lf 100066027552796) (lf 113809185431687) (lf 113809185431687)) (lf 1044931881915957384) (lf 15906480325) (lf 2023607)) (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833321) (lf 5973401625) (lf 3522835)) (node (node (lf 121506840682651) (lf 16913301604) (lf 121506840682651) (lf 121506840682651)) (lf 35737953542185) (lf 106390194929471083827036192) (lf 3375425))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (lf 55528088969221) (lf 1859779) (lf 8523735087)) (node (node (lf 1204243) (lf 10603749406) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 16040730831) (lf 139105000063196)) (node (node (lf 711652314142883974) (lf 12214517814) (lf 711652314142883974) (lf 711652314142883974)) (lf 3691405331) (lf 1810525) (lf 3326235)) (node (lf 105014166282395) (lf 33539064504349) (lf 107598678076773038304280612) (lf 3260747))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 14564335813) (lf 111225898279995991999184944)) (node (node (lf 1677893651) (lf 12886237248) (lf 1677893651) (lf 1677893651)) (lf 7449468943) (lf 16174948559) (lf 1148555360443547838)) (node (node (lf 84628054252200188107194376) (lf 16913006656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93089501971846011145191444) (lf 69825498701915) (lf 3506473)) (node (lf 35736342749201) (lf 69823216672815) (lf 1612349146718289958) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 106113677910161) (lf 140200551768223) (lf 893035)) (node (node (lf 11342585993) (lf 123155503644696) (lf 11342585993) (lf 11342585993)) (lf 57727112241161) (lf 1794243) (lf 2023651)) (node (node (lf 99516339626117) (lf 98967321215016) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 12544308438262711091220) (lf 3514795)) (node (node (lf 102815008776339) (lf 16107044950) (lf 102815008776339) (lf 102815008776339)) (lf 855784546461073558) (lf 1144037465621479582) (lf 3473719))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (lf 319523) (lf 12953567408) (lf 139104396091565)) (node (node (lf 783713206245908614) (lf 123155772080156) (lf 783713206245908614) (lf 783713206245908614)) (lf 10994736881380318609442) (lf 15906480269) (lf 2015448)) (node (node (lf 47832446984199) (lf 13087703092) (lf 47832446984199) (lf 47832446984199)) (lf 106114751733905) (lf 15101272217) (lf 3293463)) (node (node (lf 121506840682645) (lf 2064491) (lf 121506840682645) (lf 121506840682645)) (lf 4228358203) (lf 1013431976714764496) (lf 3506497))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (lf 88255274378863047984037892) (lf 11953940561512599404548) (lf 132507191861423)) (node (node (lf 10134659219) (lf 125354929586206) (lf 10134659219) (lf 10134659219)) (lf 11611185293) (lf 13893165199) (lf 16980476124)) (node (node (lf 1253401) (lf 15772074038) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 6510321693) (lf 3359007)) (node (lf 7010483411371519295630) (lf 33538661785629) (lf 130307766132901) (lf 3211601))) (node (node (node (lf 22541666164743) (lf 9664552976) (lf 22541666164743) (lf 22541666164743)) (lf 3691323431) (lf 15638077577) (lf 111225898279994892218925104)) (node (node (lf 29139004497941) (lf 1597603) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 15101206733) (lf 70927023743041)) (node (node (lf 720660063086346376) (lf 15033172035) (lf 720660063086346376) (lf 720660063086346376)) (lf 93091568025198314593222676) (lf 69825498701903) (lf 3244331)) (node (lf 35736342732825) (lf 96114251522628260181950494) (lf 1908841) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 9371810785588483047582) (lf 1941739)) (node (node (lf 95118293082253) (lf 131951596797976) (lf 95118293082253) (lf 95118293082253)) (lf 89462576903014139050622984) (lf 5436448781) (lf 2056371)) (node (node (lf 17044108140563) (lf 13087604776) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783081) (lf 52232641372183) (lf 3211529)) (node (node (lf 981886983952621714) (lf 15033262176) (lf 981886983952621714) (lf 981886983952621714)) (lf 1107989974220062870) (lf 53332690051105) (lf 3178813))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (lf 1368227) (lf 12953452704) (lf 9298226494919463764140)) (node (node (lf 44533509398537) (lf 16912711708) (lf 44533509398537) (lf 44533509398537)) (lf 1532067) (lf 7449747535) (lf 8523833435)) (node (node (lf 84023517546408279781031942) (lf 12080472116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7084346957107568115856) (lf 6376104027) (lf 3424537)) (node (node (lf 990878240020267148) (lf 16913399920) (lf 990878240020267148) (lf 990878240020267148)) (lf 94905178124558541550665754) (lf 1859683) (lf 3227973))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (lf 99517145063557) (lf 1630279) (lf 1974385)) (node (node (lf 10403111059) (lf 139648580960286) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 8781650092566125265038) (lf 14093889002893577404510)) (node (node (lf 18143619768329) (lf 12885450816) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 139103053766813) (lf 3309861)) (node (lf 8191210140627843072142) (lf 35738356244535) (lf 1044961022799544484) (lf 3424597))) (node (node (node (lf 9739988966106397196292) (lf 139647641436176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 88858040197222780681601030) (lf 1044953874094915720) (lf 1085498367919587536)) (node (node (lf 3556974613) (lf 15033720928) (lf 3556974613) (lf 3556974613)) (lf 16040583343) (lf 16175079633) (lf 3187075)) (node (node (lf 972865490711134344) (lf 876611) (lf 972865490711134344) (lf 972865490711134344)) (lf 99517749035156) (lf 69825364418639) (lf 3408175)) (node (lf 53330676293661) (lf 106115691372719) (lf 62129454227497) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 123708011454621) (lf 35738356260897) (lf 1941613)) (node (node (lf 9961448981879765196806) (lf 10469269532) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 89464347826477860678565896) (lf 14027432133) (lf 958565)) (node (node (lf 30238650343447) (lf 11275165736) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 1540279456911376406) (lf 3244303)) (node (node (lf 33537319477269) (lf 139653010145376) (lf 33537319477269) (lf 33537319477269)) (lf 31339772813337) (lf 106390194929471084095537232) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 29140078370853) (lf 811075) (lf 7584210991)) (node (node (lf 7674638247921714299016) (lf 92369580261406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 7449862223) (lf 16980599003)) (node (node (lf 100615985504407) (lf 139650057355316) (lf 100615985504407) (lf 100615985504407)) (lf 3691421747) (lf 14832853147) (lf 3162395)) (node (lf 86441664369572614550798358) (lf 16845856923) (lf 55531981545509) (lf 3342663))) (node (node (node (lf 10134610055) (lf 98965710602256) (lf 10134610055) (lf 10134610055)) (lf 125906229436549) (lf 13893165191) (lf 62129856716849)) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3154436111) (lf 62128917192781) (lf 14093884496544365527102)) (node (node (lf 84628054144109948558278664) (lf 125357211287616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 29140480991253) (lf 139103053652125) (lf 3375401)) (node (lf 35736342749213) (lf 69823350956087) (lf 7047012391) (lf 3359063))) (node (node (node (lf 10268778631) (lf 10939990040) (lf 10268778631) (lf 10268778631)) (lf 819750800968704162) (lf 745549) (lf 1007733)) (node (node (lf 3556941829) (lf 1335403) (lf 3556941829) (lf 3556941829)) (lf 26941189333009) (lf 119860928987282) (lf 3260675)) (node (node (lf 50029859676187) (lf 2064451) (lf 50029859676187) (lf 50029859676187)) (lf 31339772698647) (lf 140202833862875) (lf 3391797)) (node (lf 53330676293649) (lf 140200686117039) (lf 132506789388457) (lf 3539297))))) (node (node (node (node (node (lf 548871) (lf 3506533) (lf 548871) (lf 548871)) (lf 88521357598865) (lf 105015642808479) (lf 16175145129)) (node (node (lf 10268778629) (lf 10201096216) (lf 10268778629) (lf 10268778629)) (lf 57727112241189) (lf 1794253) (lf 811059)) (node (node (lf 86321931657349) (lf 2064547) (lf 86321931657349) (lf 86321931657349)) (lf 62125695672361) (lf 1531287651155116052) (lf 3350935)) (node (node (lf 87421711769747) (lf 15301640278) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579666835849238) (lf 140202699612319) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (lf 8264866511433774596240) (lf 96718788228421268019740704) (lf 139104396091621)) (node (node (lf 96217938927759) (lf 105563585773596) (lf 96217938927759) (lf 96217938927759)) (lf 1044931881915941000) (lf 13758931085) (lf 17114783927)) (node (node (lf 47832446984211) (lf 100067638165556) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766673) (lf 53332287348761) (lf 3178773)) (node (node (lf 121506572230805) (lf 139653278580836) (lf 121506572230805) (lf 121506572230805)) (lf 35737953542169) (lf 106390194929469984315408416) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (lf 55528894341157) (lf 1613893) (lf 110621361578709332567638062)) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 14027448463) (lf 16980590828)) (node (node (lf 819742003801809042) (lf 123157516910646) (lf 819742003801809042) (lf 819742003801809042)) (lf 92484965266054652776169490) (lf 6510321755) (lf 3391773)) (node (lf 122606352326807) (lf 35738221977645) (lf 107598678058756990325784612) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 9664380944) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239724216359) (lf 14564237449) (lf 111225344864161882050265136)) (node (node (lf 29139004465171) (lf 548899) (lf 29139004465171) (lf 29139004465171)) (lf 91277957943850287122137102) (lf 14027448465) (lf 1148555359906676926)) (node (node (lf 119307280507029) (lf 139650862661696) (lf 119307280507029) (lf 119307280507029)) (lf 93091568025198314593337380) (lf 53332690001999) (lf 3522857)) (node (lf 53328528793617) (lf 69823216672799) (lf 1612345847780524070) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 123705863954577) (lf 7084410014100092207262) (lf 909419)) (node (node (lf 11342651529) (lf 125354526933016) (lf 11342651529) (lf 11342651529)) (lf 26940786647049) (lf 1053962173398220994) (lf 2023635)) (node (node (lf 702645114753925252) (lf 100066832859176) (lf 702645114753925252) (lf 702645114753925252)) (lf 62126769446953) (lf 52232775721031) (lf 3547567)) (node (node (lf 981871590655615122) (lf 2064470) (lf 981871590655615122) (lf 981871590655615122)) (lf 1107989974220161190) (lf 1144037465621381278) (lf 3506487))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (lf 417827) (lf 12953567392) (lf 139104127590605)) (node (node (lf 927837190414786694) (lf 125354795368476) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433773) (lf 8707854109071898083468) (lf 16510681304)) (node (node (lf 84022336846697872777953286) (lf 12080300084) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607913) (lf 15101272217) (lf 3326231)) (node (node (lf 121506572181645) (lf 2064619) (lf 121506572181645) (lf 121506572181645)) (lf 4094124083) (lf 1013431976714764448) (lf 3522881))) (node (node (node (lf 4764852231) (lf 3506559) (lf 4764852231) (lf 4764852231)) (lf 88255274414894044026257412) (lf 15369609413) (lf 1144046262788374702)) (node (node (lf 10403094675) (lf 10604077086) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 16040845519) (lf 2089087)) (node (node (lf 18143619768341) (lf 131953610063926) (lf 18143619768341) (lf 18143619768341)) (lf 12550856883) (lf 53332555702301) (lf 3522847)) (node (lf 8191075032088930599054) (lf 11658630518499585654812) (lf 130307497435301) (lf 3342673))) (node (node (node (lf 22541129293829) (lf 15771762704) (lf 22541129293829) (lf 22541129293829)) (lf 2751782919) (lf 1044953874766020804) (lf 132507192107241)) (node (node (lf 1946361877) (lf 704547) (lf 1946361877) (lf 1946361877)) (lf 12819226791) (lf 16174948557) (lf 70927023611969)) (node (node (lf 7969714099905612644488) (lf 15033983072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148162724) (lf 69825498701855) (lf 3260715)) (node (lf 53328528777241) (lf 106115691405495) (lf 7584161893) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 9371806279240076607646) (lf 1958123)) (node (node (lf 112710479126669) (lf 16912678936) (lf 112710479126669) (lf 112710479126669)) (lf 89464347826477860678582308) (lf 6241755205) (lf 1859795)) (node (node (lf 30238247673875) (lf 11274993704) (lf 30238247673875) (lf 30238247673875)) (lf 97318524493969) (lf 1540282755513507910) (lf 3293449)) (node (node (lf 1286173) (lf 15772418144) (lf 1286173) (lf 1286173)) (lf 9076653868811560468630) (lf 53332689952801) (lf 3277117))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (lf 1466531) (lf 1597507) (lf 1957999)) (node (node (lf 97317584773257) (lf 139648446742556) (lf 97317584773257) (lf 97317584773257)) (lf 1053944579064430754) (lf 5436465167) (lf 8523833403)) (node (node (lf 87421443301523) (lf 15772057652) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320616) (lf 6241869851) (lf 3473689)) (node (node (lf 990879889489035404) (lf 139654083887216) (lf 990879889489035404) (lf 990879889489035404)) (lf 12819325083) (lf 827491) (lf 3260741))) (node (node (node (lf 10134560903) (lf 86871082516496) (lf 10134560903) (lf 10134560903)) (lf 125906229469349) (lf 5839118407) (lf 62129856946225)) (node (node (lf 14161207443) (lf 11274616867) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 1712209) (lf 14093889002893577404478)) (node (node (lf 18143619751945) (lf 13087801408) (lf 18143619751945) (lf 18143619751945)) (lf 31339638579221) (lf 139103322218701) (lf 3227943)) (node (lf 1318945) (lf 69823350956091) (lf 1062977070777794724) (lf 3473749))) (node (node (node (lf 9740061023700435124228) (lf 85772107743256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100617059377319) (lf 1044953874766020744) (lf 1085498367919587504)) (node (node (lf 29139004465157) (lf 15301640227) (lf 29139004465157) (lf 29139004465157)) (lf 16040452239) (lf 15101206673) (lf 3195139)) (node (node (lf 972865490711117960) (lf 1925187) (lf 972865490711117960) (lf 972865490711117960)) (lf 12148048020) (lf 52232641437727) (lf 3457327)) (node (lf 35736342700049) (lf 106115691372703) (lf 1621357445551783976) (lf 3473761)))) (node (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677861009) (lf 96716463925156082222497824) (lf 62129722662989)) (node (node (lf 9961593097067841052678) (lf 10940022812) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 128104984289417) (lf 14832771277) (lf 7852564533)) (node (node (lf 47830836387863) (lf 15771959336) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849681) (lf 1540282755446259734) (lf 3260687)) (node (node (lf 85837127537679366701088780) (lf 15301697636) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35737953558569) (lf 106389051217826615441096736) (lf 3309887))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 55528357437477) (lf 1614019) (lf 69826572574799)) (node (node (lf 7674638256168252850316) (lf 98966650126366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315267629) (lf 100949364644900102929432590) (lf 16980598971)) (node (node (lf 100615582834823) (lf 105565330604086) (lf 100615582834823) (lf 100615582834823)) (lf 3959857203) (lf 14967070875) (lf 3244315)) (node (lf 86441664369572614550798350) (lf 1126004372998078618) (lf 57731139018789) (lf 3162443))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 6641602578041397330052) (lf 113263053914246) (lf 62129722499121)) (node (node (lf 1220629) (lf 12214255651) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 62128917192721) (lf 140204310388927)) (node (node (lf 84628054252200188107210772) (lf 12885778496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33538930286613) (lf 1008927827197264028) (lf 3408169)) (node (lf 53328528793629) (lf 69823350956079) (lf 6644359207) (lf 3408215))) (node (node (node (lf 11342520455) (lf 92369177608216) (lf 11342520455) (lf 11342520455)) (lf 783718705347707014) (lf 745551) (lf 958563)) (node (node (lf 83417800140907063963435012) (lf 1925283) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62125695688745) (lf 7852466197) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 2064579) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 123710025195679) (lf 3424565)) (node (lf 88521357631641) (lf 140200686117023) (lf 1908965) (lf 3375461))))) (node (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (lf 106113677910169) (lf 140200551833775) (lf 16175145129)) (node (node (lf 11342520453) (lf 13087473688) (lf 11342520453) (lf 11342520453)) (lf 31339370061863) (lf 1695939) (lf 1666398940121808946)) (node (node (lf 99516339658901) (lf 17046683683) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 1531287650886516756) (lf 3416479)) (node (node (lf 102815008792731) (lf 876630) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579116744491030) (lf 140202699514015) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (lf 1335331) (lf 96718788228420168508112928) (lf 132507057823949)) (node (node (lf 113810124972175) (lf 10469531676) (lf 113810124972175) (lf 113810124972175)) (lf 385069) (lf 15906611405) (lf 16510681304)) (node (node (lf 47830836371463) (lf 105565196386356) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607917) (lf 6510288921) (lf 3211543)) (node (node (lf 121506572230797) (lf 16107044971) (lf 121506572230797) (lf 121506572230797)) (lf 31339638497305) (lf 123710025179297) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (lf 55528357404677) (lf 6778626117) (lf 140203907735759)) (node (node (lf 1812111379) (lf 10603905054) (lf 1812111379) (lf 1812111379)) (lf 11879686285) (lf 14966972615) (lf 16980590812)) (node (node (lf 819742003801809030) (lf 125356540198966) (lf 819742003801809030) (lf 819742003801809030)) (lf 12282405043) (lf 6241869853) (lf 3440925)) (node (lf 105014032031887) (lf 35738221977629) (lf 107598678076771388835266596) (lf 3342667))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (lf 3154452519) (lf 15638143185) (lf 111225898279995991998988336)) (node (node (lf 1946329107) (lf 1597475) (lf 1946329107) (lf 1946329107)) (lf 11879702695) (lf 132506252353743) (lf 1148553160883421374)) (node (node (lf 119307817394327) (lf 704579) (lf 119307817394327) (lf 119307817394327)) (lf 93091568025198314593337364) (lf 69825498701911) (lf 3162411)) (node (lf 53330676293663) (lf 96111964126363120197550110) (lf 1612349146718060582) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 9371810785588751548574) (lf 876643)) (node (node (lf 15944059559941) (lf 10201423896) (lf 15944059559941) (lf 15944059559941)) (lf 57727112224777) (lf 5436448837) (lf 2023603)) (node (node (lf 810733704834072708) (lf 105564391079976) (lf 810733704834072708) (lf 810733704834072708)) (lf 62125695639569) (lf 52232775720983) (lf 3383707)) (node (node (lf 981886983952629915) (lf 17046683734) (lf 981886983952629915) (lf 981886983952629915)) (lf 1107989974220161174) (lf 1144036915530023070) (lf 3522871))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 811043) (lf 106115624206496) (lf 139104127590573)) (node (node (lf 927837191354310790) (lf 10469859356) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532077) (lf 1695823) (lf 1900760)) (node (node (lf 84023517438318590189256710) (lf 123157382692916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030800529) (lf 1777817) (lf 3375385)) (node (node (lf 720662262378037388) (lf 17046683755) (lf 720662262378037388) (lf 720662262378037388)) (lf 8254890043) (lf 1013431976446263456) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (lf 99517413531813) (lf 15369543813) (lf 1080995317913600174)) (node (node (lf 12013707411) (lf 131951999451166) (lf 12013707411) (lf 12013707411)) (lf 15906218125) (lf 14966972559) (lf 70927023825007)) (node (node (lf 13745439023113) (lf 16912924726) (lf 13745439023113) (lf 13745439023113)) (lf 12282388627) (lf 12839366271999406604316) (lf 3178789)) (node (lf 8191210140627843104918) (lf 11658617006051033448476) (lf 1062977070778040516) (lf 3375445))) (node (node (node (lf 22541666164741) (lf 131951059927056) (lf 22541666164741) (lf 22541666164741)) (lf 3691372583) (lf 972891882010476680) (lf 132507192107185)) (node (node (lf 29138736029701) (lf 1335382) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 14027432081) (lf 70926084087873)) (node (node (lf 972865490711134356) (lf 15301640259) (lf 972865490711134356) (lf 972865490711134356)) (lf 12148162708) (lf 69825364451415) (lf 3309867)) (node (lf 35736342732817) (lf 106115691405471) (lf 7047258153) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (lf 106113677893777) (lf 1581121) (lf 1925347)) (node (node (lf 918828892453707908) (lf 139648178307096) (lf 918828892453707908) (lf 918828892453707908)) (lf 89464347826474012186542088) (lf 7315497029) (lf 1859763)) (node (node (lf 47830433718291) (lf 123156577386536) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849705) (lf 12617996333166656798742) (lf 3326217)) (node (node (lf 51129237069845) (lf 131956428636256) (lf 51129237069845) (lf 51129237069845)) (lf 35737953558581) (lf 53332555735073) (lf 3309885))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (lf 1859747) (lf 565315) (lf 8523751535)) (node (node (lf 6493974569610265067656) (lf 10603487262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 6375989319) (lf 8255135803)) (node (node (lf 100615582834835) (lf 131953475846196) (lf 100615582834835) (lf 100615582834835)) (lf 8855234388183685070992) (lf 14967087323) (lf 3490073)) (node (node (lf 1302559) (lf 17047715966) (lf 1302559) (lf 1302559)) (lf 16845889723) (lf 1053967672365564066) (lf 3293509))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 125905424130181) (lf 5839052807) (lf 62129856913457)) (node (node (lf 12013756563) (lf 11275624488) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 62128917192783) (lf 14093889002893577273406)) (node (node (lf 31338296188949) (lf 12885606464) (lf 31338296188949) (lf 31338296188949)) (lf 33538661834789) (lf 123709890863261) (lf 3309863)) (node (lf 18144022470681) (lf 35738356211759) (lf 7449944135) (lf 3490133))) (node (node (node (lf 84122371432583) (lf 86871619387416) (lf 84122371432583) (lf 84122371432583)) (lf 96218610196615) (lf 1044953874766004360) (lf 1085498367650955440)) (node (node (lf 1946329093) (lf 15302156388) (lf 1946329093) (lf 1946329093)) (lf 1450033) (lf 16174948497) (lf 3227907)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 69825364418591) (lf 3277107)) (node (lf 53328528744465) (lf 140200686117047) (lf 16175145189) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 123705863905425) (lf 96718788228421268288241712) (lf 62129722662957)) (node (node (lf 9961593105863934074886) (lf 92369446043676) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1044931881915957412) (lf 15906513101) (lf 958517)) (node (node (lf 30238247673863) (lf 131952670539816) (lf 30238247673863) (lf 30238247673863)) (lf 106114751766697) (lf 1777753) (lf 3358995)) (node (node (lf 85837127663781805736280084) (lf 15772450916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558553) (lf 106390194929471084095537184) (lf 3326271))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 29139809902597) (lf 1630403) (lf 69826572574767)) (node (node (lf 7674638256168252850312) (lf 100066161770526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009381) (lf 14027448519) (lf 17114816699)) (node (node (lf 100615985488019) (lf 12214362166) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 16846119067) (lf 3277083)) (node (lf 86441664369572614550765582) (lf 35738222026805) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (lf 8412490009117514285188) (lf 14564253893) (lf 62129454063665)) (node (node (lf 15944596496403) (lf 12215148598) (lf 15944596496403) (lf 15944596496403)) (lf 4228243471) (lf 12396716465226540220432) (lf 1148555360443678942)) (node (node (lf 84628054252196339615170568) (lf 15772155968) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339638464533) (lf 1826911) (lf 3424553)) (node (lf 35736342749209) (lf 69823350956063) (lf 7449665575) (lf 3424599))) (node (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 819750800901554310) (lf 12175328519692063703106) (lf 958515)) (node (node (lf 86321931657363) (lf 16107044899) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446959) (lf 6241689621) (lf 3293443)) (node (node (lf 10404369013426501156891) (lf 17046683715) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437260579666835947558) (lf 140202833862863) (lf 3473717)) (node (lf 88521357631633) (lf 105015911309471) (lf 15638241449) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e622a85650a29 0x26ee03b807f0039 0xe2e1c5868f0725 0x1ccc1c9c83b0fe5) (w 0x26f61a3838e8fe7 0x26fe085825306e9 0x27061f883fb0569 0x270e03d80850039)) (q (w 0x20944e2c8410ffd 0x1c3c3ed8516938f 0xd9a4e4c1610e5e 0x272e19d869f01e6) (w 0x1e124e6c8450fb5 0x274639789cf908a 0x3cc19d815d0702 0x1ac037800893a7))) (q (q (w 0xf8c132837e93ab 0x1d3c3b5824b0556 0x1bc437b86f30df2 0x148c0ae49d78012) (w 0x18dc36a49d98246 0x273439749db8dd6 0xe024efc51913bb 0x1e3436b89e18d06)) (q (w 0x1f8c384870b1092 0x15f424647098fbe 0xcec1c049e38b02 0x42400e49e58252) (w 0x211442149e78202 0x4d409c801c93d3 0x27b6384851893d7 0x23424f7c1290aee)))) (q (q (q (w 0x27c64cc8963041e 0xad24f9c20902e5 0x5ca4fac3ef07f2 0x16d42f049f7840e) (w 0x14bc294888a93f3 0x1d16420874493f7 0x1aba4fec6b90d8d 0x280648589ff8c12)) (q (w 0x1f6c501c8450f9d 0x1a8436289b6940b 0x1d1a503c6ab0d12 0x1e92504c77d1076) (w 0x180c4da4a0b9082 0x283635586af0d42 0x283e11082071191 0x210c508c8450fdd))) (q (q (w 0x1a1a50ac5a31427 0x1df2417c70f105e 0x27fc48b477d9076 0x286641587e0942f) (w 0x273c3bc4a1b901e 0x287e204838a943b 0x28863528409071d 0x1fc4511c8410fa1)) (q (w 0x289e2fe888c944b 0x1454514ca110fb5 0x1fde3fc87f69457 0x28be2d18a2d8f56) (w 0x1074518ca0b0ef5 0x288449e4a3386c6 0x20ec3e94a3592ca 0x1f4e0d085090e8e))))) (q (q (q (q (w 0x1b1251bc5210a05 0xf6c36b4a398d72 0x1bf637e871c9477 0x226238ec8450f45) (w 0x1c9c0964a3d8426 0x29064e787a2947f 0x19fc3d3877d06d5 0x1aba3beca33083a)) (q (w 0x1a3c1b74a338c06 0x291618f82b49487 0xdfa523c6a10d51 0x10ca16dc2df05b6) (w 0x1e141bf42df865a 0x292e27985b09493 0x1a0c19e86d307d5 0xdac33f836287d7))) (q (q (w 0xdae350898e86c7 0x1ab2526c8451045 0x29463048a4f8d46 0x1caa529c6250d95) (w 0x1a4c36247018e02 0x295652084248e57 0xf0e1e583c30555 0x1f1252bc25506d9)) (q (w 0xaac23f876f0fda 0x296e35186aa94b3 0x1ab252ec34b06dd 0xcb42154a5f8c12) (w 0x298e2a186c694c3 0x1dc615587050ee1 0x22ea532c6bd0569 0x126c23a4a6783fa)))) (q (q (q (w 0x1c14396449b88e6 0x29a616282b48e5b 0x1b2a535c8410ef5 0x1e02536c55b0c52) (w 0xda4537c7d70ff2 0xe5c539c50714e3 0x1f5253ac69f0676 0x141c53bc8031056)) (q (w 0x28942d24a798b8a 0x29f613a838a94f7 0x210a200c4010569 0x28c4213471d8e3a) (w 0x2a0635086a694ff 0x1f5a285ca7b0a15 0x1a7c53947d78ff2 0x24bc110892694e7))) (q (q (w 0x260c11089569507 0x2a1e19682a4950b 0x2a2610a821312b1 0x2a2e10a81fd1191) (w 0x2a3611882330541 0xad2547c61b0d95 0xfe41f78a918592 0x2a4e422880887f3)) (q (w 0x19ca54ac6b30dad 0x1a941c84a978c4a 0x2a6e3b782aa9533 0x16ba54ec6a10d55) (w 0x210a54fc2090b06 0x14ec2d64a4d949a 0x2a8e2ac86c69543 0x1232552c4c90ca1)))))) (q (q (q (q (q (w 0x16c426385370942 0x93c1524aa78b5e 0xc8c33c4aa9863e 0x1a243634aab8c56) (w 0x22e4462801c955b 0x25a44f588c69173 0xd1c1b748c591de 0x181c19682a2955f)) (q (w 0x2ace10984329563 0x9041868a7f06c5 0x2ad6044816c94ff 0xdfa55bc08902e5) (w 0x21043ae4ab987b6 0xa5455ec77b1577 0x90418685f306ca 0x2b060828174957f))) (q (q (w 0x2b0e3af883b0f4d 0x1e3438587e30a29 0x1c2e1ed856706fe 0x21243efc83b0fbd) (w 0x28ec563c515158b 0x1c2e2b3870b0d06 0x2b260f383df0849 0x1e22565c6b90dbd)) (q (w 0xdfc3c4c8491076 0x20e437b4acd8dae 0x2b46004876b159f 0x1f02569c83b0ebd) (w 0x2b3e23f8009159e 0xd92508ca110f09 0x20e43e04ad58676 0x2b661a3837095af)))) (q (q (q (w 0xdfa56dc5670a29 0x2b7e1cb8add8676 0x1b5a570c2410b89 0x1c143814ae39426) (w 0x1c1c3e885008e07 0x2b963fb859a8e0b 0x1e34573c7f90fc5 0x29760818a5c95d3)) (q (w 0x17cc575c2410529 0x2bbe1a682b495db 0x2b7a578c10b155d 0x3e42824af387b6) (w 0x1c2a57ac69f0a96 0x8e41b4470b8dda 0x28ae515859e95ef 0x1082512ca250b3d))) (q (q (w 0x2bee1b38af99462 0xad257eca290b3d 0x2ba41c146bf8d7e 0x1ce6386873895ff) (w 0x10b2580c2010865 0x804580831f13ea 0x2c1626e85a29607 0x10b2583c0ed1141)) (q (w 0x1bdc0044b098402 0x1c3c5244b0b8df2 0x29265028ada8e1f 0x2aec3e84b0d8a0a) (w 0xbb4173842a9577 0x2c463e88504961f 0xbb4589c2e7085d 0x19dc24f8632962b))))) (q (q (q (q (w 0x1c40b046338cea 0x2c661a3836c962f 0xe4e2d283930ebd 0x1e3a3afc70d0ec9) (w 0x1e3e1bf87658e1a 0xda258dc39f1571 0x2c76079839b0676 0xaaa386c70d0f05)) (q (w 0x96458c478395a2 0x1dae3b582aa95a3 0x11fa58fc68506fd 0x20ac4144b218f82) (w 0x19ac591c7f51053 0x21043984b258b4a 0x2c9e0b1877b8ef6 0x302594c30d15d9))) (q (q (w 0xec1b74b2b83fe 0xe941cf8924965b 0x24f41cd8926965f 0x3cc1b44b31965e) (w 0xf944e94b338d3e 0x295458d4b358236 0x3cc5834a5587b6 0xd4606b8350960f)) (q (w 0x275259bc7a70849 0x174237cc6f90dee 0x111428349d58c5e 0x2cee08d83849673) (w 0x2cf60fc81ed1149 0x1cc259fc6830dad 0x15242804b419446 0x1bcc37880089687)))) (q (q (q (w 0x1bce1f28b3a8de3 0x1412383c7071621 0x1de2588c8b30a96 0x20ac3b04b45939a) (w 0x146a5a3c7350ec3 0x277609189d913ba 0x2cca5a4caff0a35 0x186435f4b4b8e1a)) (q (w 0x14145a0815c8d7f 0x8a41168b32969b 0x2d4608f8160969f 0x2d4e49e83a91219) (w 0x2d4c1cf83a1121d 0x2d56383878696a7 0x1e9c399c83b0e65 0x10945acc15d16af))) (q (q (w 0x2d761ec838496b7 0x2bf62b38afd15b5 0x1b825afc69b0a09 0x282c3e84b618d72) (w 0x282e1e883848fa3 0x1b4a5b1c54b1145 0x80458a4b658d06 0x2d9e0778162962b)) (q (w 0x248a39dc83d0e75 0x36a5b4c9150ace 0x152c5864b6b830a 0x24541d1895696db) (w 0x2db634f8b6c96df 0x2db25b8c54b1165 0x14bc3564b6d81f2 0x2dd6422875a96e7))))))) (q (q (q (q (q (q (w 0x29ec57a47858f0a 0x14bc3574a7b8a96 0x2be657c836496ef 0x2de62e18a770a09) (w 0x146a5bdc30b084d 0x2dfe1c38b7d95d2 0x2e063698a4d0cc5 0x24b25c1c7d10849)) (q (w 0xd9a5c2c87f0a46 0x29041c24b87943a 0x14a43534b89884a 0x2e363af82949717) (w 0x1ff25accb59084d 0x4ec1c74b8f908a 0xda434285c29723 0x277629189dc9727))) (q (q (w 0x2e5646f8b2d04bd 0x10cc215820f0829 0x2e5e16282ad055e 0x97a5cac36d172a) (w 0x2e5e1b7803b172e 0x17f434786a11729 0x2d4c35786ab1733 0xe841d38281124a)) (q (w 0x14a43554b9b8a52 0x2e6c5cfc6a3173b 0x178434086da9737 0x6400a81429743) (w 0x2e9656882b49747 0xdb25d3c0ed1145 0x1a2434786c50b96 0x27025d4c6af0d56)))) (q (q (q (w 0x1ae4362842d0c5e 0x10cc19289c09757 0xb141b64bad885a 0x2ebe16486c50d26) (w 0x10b45cb825913e9 0x18dc3694bb186da 0x293652686689767 0x1b6a5dac83b1091)) (q (w 0xcd25dbc519158a 0xcd61748411055e 0x2ee615682af0821 0x50e0a180cb06dd) (w 0x2c625ddc20f0859 0x1f6a596c347165a 0x28142824bbd96ea 0x160c3714a058a32))) (q (q (w 0x28d651a88c0977f 0x1ab25e0c5fd12b5 0x286c28d4bc38bfa 0x44408e8a34978b) (w 0xd2412f836c946b 0x2e5c1b64bc7855e 0x2f2e29486ae9793 0x2f3603080630721)) (q (w 0x2f3e320864314b1 0x2034331883b104d 0x14b435548278bc6 0x2f4e5cd888317a3) (w 0xdc25eac10706dd 0x2f5e08481750062 0x14724f5c20913d6 0x1a0c1c34bd98fc2))))) (q (q (q (q (w 0x20ac424878b0db6 0x2f6e406880f1076 0x2f6c2f185b51781 0x15dc30189610c6e) (w 0x27ac46083e51783 0x14b447189550222 0x4a45e04bdd8bd6 0x279a5e0c5eb07ca)) (q (w 0x8244f9816f00f6 0x249c5ee8bc11182 0x255c49e826b0732 0x1a3c35086a312ca) (w 0x14b4471895517a6 0x198a5e9cb9b1106 0x2f4c35749c7938e 0x2f4e5cd88830a5a))) (q (q (w 0x17925efc20f1761 0x1f8c34287f91022 0x1abc2c889fa8fc7 0x146c3f18b7e97c3) (w 0x2dfe4fd86aa8fc7 0x15dc5ec4be38b22 0x17f45e44bd98252 0x22041cc887f17cb)) (q (w 0x2f8c34786a10d46 0x2f8e5f0828110f6 0xf945f3c57717b5 0x5cc08889eb11a2) (w 0x16d44f385e300f6 0x17f412f89a306e2 0x1a3c5eb85eb12fa 0x13ac2d849e78a5a)))) (q (q (q (w 0x4a45f349eb8aaa 0xb243184be787ca 0x17f449c86c513d6 0x2fa63298689126a) (w 0x2e5c1628ba913cd 0x10cc5f4836d0462 0x1a3c110852d0c6e 0x178a4f3c6a30d42)) (q (w 0x180c4d94b9797b6 0xdb41188bc897b7 0xa045ed8be99752 0x1a8c350868f0a5a) (w 0x2f6c301893697b7 0x2f6e135828113ce 0x26345f5cba91791 0xa045ed88ef125a))) (q (q (w 0x1a8c350868f0a5a 0x29de53b85c097b7 0x2f6c49d890917c9 0x2f8c5f082810732) (w 0x1a8c350868f1736 0x11fc0bd819e97b7 0x20e43b787c10786 0x76437f86f70fda)) (q (w 0x224061885d0012 0x111c224846f1386 0x228c07c8509088a 0x278c2a18559117e) (w 0x99c26a85af0b62 0x1f542f18665124a 0x202c4128747172a 0x200c420883b1056)))))) (q (q (q (q (q (w 0x250414087ff1002 0x252446e894b11be 0x253431b89470b6a 0x170c11089eb12a2) (w 0x2f2449282410b6a 0x30e4a3828111be 0x30c0bdc61b0d89 0x1a3c350852d0d12)) (q (w 0x2f24492869d0d46 0x17f43018947129e 0x250c46f845508ae 0xa0421c845317b6) (w 0x2e6c5f18be10bd6 0x30e35186a10d1e 0x1a740eccbc91249 0x7621e1c5b911be))) (q (q (w 0x7662dc88df0502 0x170a332cbb51019 0x202442287fd02f6 0x180c4a686370bc2) (w 0xf0c0ec8241129e 0x2f842f582810b6a 0x30c34786891736 0x1a8c350895117a6)) (q (w 0xf0e501884283b3 0x76437bc5fd128d 0x7663518b9b17c2 0x279c4778beb1259) (w 0x1a8c350868f0a5a 0x2f645d888d08e8f 0x263449c8905135a 0x179c407882b0e8e)))) (q (q (q (w 0x1a3c11085eb0c6e 0x26da3a3c6a30d42 0x1dbe49d890917d6 0x1a8c350868f17d1) (w 0x10cc19389f48f83 0x2f6445e87ff885a 0x16d42f2880f1056 0x24b449b85f71262)) (q (w 0x17ac3e088db126a 0x2006415880e8f83 0x23442da8bd90bca 0x26b42fb8bdf1346) (w 0x263449c89b3120a 0x17ac3b787470f82 0x1a8434782210a5a 0x76413583990d46))) (q (q (w 0x2f8c5f082810186 0x2022061cbd31736 0x21456041d996ea 0x25441cc893a8e8f) (w 0x14b406186aa8edf 0x30e5e98b9b17c6 0x5ba3e0c82b1005 0xdd2401c173005e)) (q (w 0x4044dd4809820e 0x87e10f817302de 0x10b4219832513e9 0x24d6349836e9087) (w 0xb2421949bb8d8e 0x129c2d486311387 0x17924f1c6c50d8e 0xfb415a49e788a6))))) (q (q (q (q (w 0xef60c383bc9407 0xe32560cac50a31 0xdd2562c6a507ee 0x1b12017c02f0062) (w 0x1b144d64b758c4a 0xad430cc6190c26 0x1f6e5c787da935b 0xd24534c2e914d1)) (q (w 0x2e3e219836f06ea 0xdc25cac69706d9 0x1c0c0044bb18d2e 0x2ed61e8842c8e07) (w 0x2c4e1f98b130719 0x296a5e4c4170185 0xc3c4394bd38a5a 0x8842194bdb936a))) (q (q (w 0x2f265e48bdf85ee 0x10025f1c0a1017d 0x96c1b84401880e 0x2fa6177838c97cb) (w 0x1a9435c84070dc2 0x26f4176839097d7 0x1c7436c42ed868e 0x2fb617682b48e3b)) (q (w 0x2f725f7c5b50bc5 0x255c4b2893d050e 0x2c0a442878186 0x15543184bdd801a) (w 0x1b143638ba9059a 0x1aac347836d0d12 0x180c5f9c94f17e3 0x2f24143839d1296)))) (q (q (q (w 0x1a8c350868f0d5e 0x180c4b042878d56 0x30c10f885f061e 0xa1c3578bc912aa) (w 0x1a8c4a58bf2843f 0x87c1ce86030d56 0xf441c5421f8d5e 0x2f2636c828784c6)) (q (w 0x21ba5f9c6370cc5 0x1eb25fac30d0616 0x10044de47ad8f5e 0x2fe601b81b497ef) (w 0x87a5fbc6a517ed 0xc3c449421f8a5a 0x1a944de4bfb90a2 0x286428c4bfd87ee))) (q (q (w 0xc3c4d9480f901e 0x34434c4a1990e2 0x2ffe5a9888281a3 0x5160a380130289) (w 0x180c0a3c9fb0d5d 0x1644219822317f6 0x180c4a64c0185ee 0x10cc111885d061e)) (q (w 0x2f2a601c2f70d52 0x30041d08c031732 0xa040618b9f17fe 0x17c1c64b99843e) (w 0x300e33286d89803 0x2202602c6b10d8d 0xea410f839d173e 0x20ec406421f9732)))))))) (q (q (q (q (q (q (q (w 0x8c411a836c901b 0x16b210fc21f1733 0xc3c4b04c078abe 0x1d363d7874c9813) (w 0x249c605c2f70865 0xe7406185911506 0x303610f8bd3124a 0xe8c0618bdf1279)) (q (w 0x2f7e606839917a6 0x24dc606c5291465 0x2f7c5cd887e981f 0x30345fd421f843e) (w 0xe8c44180c30446 0x10cc5ef821f074e 0xe8c44180c305ee 0x30e10f8bdf074e))) (q (q (w 0x1afa10fc45308dd 0x88e37386e30c92 0x112c23f8ad70f65 0x2344094894e8f67) (w 0xad420186e295af 0x184c3624b9b8d7e 0x10b41b78b8f0d26 0x1b9434486e6971f)) (q (w 0xd1c1a581488dcb 0xdc165825e8293 0x8cc13d46e78462 0x194630a865084f7) (w 0x193a21fc43f08b9 0x1854326445d8c2a 0x110e22185b68c9b 0x1142220c44109f5)))) (q (q (q (w 0x8cc13f4451887a 0x9f6119827c84ff 0x97a27dc6130c61 0x8c412e425f8462) (w 0x986118826084bb 0x26f22dbc6151549 0xee41a846138d46 0x185635186a886a3)) (q (w 0x188a318c23114d1 0x182c31046238c16 0x9ce11582728c43 0x112a1a2c22d0689) (w 0x10e422c444b886e 0x1916306864488b3 0x932125c2290495 0xe6c4e5424d8452))) (q (q (w 0x26f634f8b1c8c9f 0x2e424e5c52115b5 0xe8c5944a698d46 0x2c760948b5c954b) (w 0x2a9a500c52f1401 0x14845864aa7887a 0x2ca61cd8b34961b 0x2f1a51ac1231469)) (q (w 0x148453d42b38566 0x210e105884294f7 0x29524e9c39b13a5 0xe8c53f4a55873e) (w 0x2afe1d18abe94ff 0xfaa59ac60d179d 0x8a44eb43eb8676 0x1bfe37f800893af))))) (q (q (q (q (w 0x2237ac6f50011 0x1c7c06440098df6 0x1c7e39080c88df7 0xaaa064c7230191) (w 0x1da415547218ece 0xaae3b682aa8e47 0xb923b3c77505c9 0x1ddc1a242e58ee6)) (q (w 0xece3c883b2868b 0x11fa3b4c7bd08fd 0x1f0c23f476d8f7e 0x1dd63e2847e8ee7) (w 0x12f223fc7c708fd 0x20c434344bd8f92 0x1e4641986868eef 0x1a1a3dec8370d0d))) (q (q (w 0x21143a54687906a 0x1bee42286fa8e97 0xeca38fc8410e3d 0x21043bb43b39082) (w 0x1d9e41587668eef 0x1e4225ec82b0979 0x1fe439b47919076 0x1d263d787488e6f)) (q (w 0x1c82064c7af0191 0x20f43b44721907a 0x1bd641f86f48ed3 0x1db2391c83f0e45) (w 0x20e43a8476d907e 0x1d5641c87548ea3 0x20523d7c8390f71 0x207c3da47b9903e)))) (q (q (q (w 0x2640f80088f6b 0x1dca155c81f0555 0x1fb438a4773903e 0x1d063f687408e2b) (w 0x1fa23dbc7ed0f6d 0x1fb437f47bf8fda 0x1dd63f687748dff 0x1d0a3cfc7a10f3d)) (q (w 0x1e843ac47438f42 0x1c5e3d087168eb3 0x72243c4870039 0x239c00e443d887a) (w 0x10d621a801c8f43 0x72241c4830039 0x244c00e448b8916 0x1f164b8801c8f87))) (q (q (w 0x723e3c9550039 0x260400e47c992fa 0x1fb64bc801c8fd3 0x723fcc9690039) (w 0x221c00e48159282 0x20ae4b6801c903f 0x72418c92b0039 0x6c246401d90c6)) (q (w 0x20ce475848c8037 0x1232008c0110919 0x23f44194017802e 0x110e11b8442891b) (w 0x1e821a8c23506a1 0x23a421a47a1844e 0x1f0e46b87c2886b 0x1f1a3e2c8f70f89)))))) (q (q (q (q (q (w 0x24143e447c791c6 0x1fa648487e88f93 0x1fe23f6c9010fd9 0x237c40a47f991de) (w 0x207e43d881e902b 0x20c2415c8f31055 0x215c00e483191b6 0x20ce2908b6c803b)) (q (w 0x2e4a41ac69d157d 0x290420e48378482 0x1e0a41cc3d913ca 0x8fc41dc33f067a) (w 0xe0241ec36306ce 0xe0241fc3d90252 0x2f245f748418eca 0xd2c1b848458c6e))) (q (q (w 0xbcc206485784aa 0x218e35c8acb0dc6 0x1f4a443c637126d 0x23e34d8449011e) (w 0x5e619f81790df5 0x1f4e1e383971071 0xe5c19d8b8713c9 0xc94501483987b2)) (q (w 0x239e219842d0632 0xd24475c03b06d9 0xba415a82b38566 0x2e3c219842d175e) (w 0x244e5a0850291fb 0x152c076892b82c6 0x25563af829a9283 0x156c4b4c2cd09f5)))) (q (q (q (w 0x25c6253896892db 0x1a3c36286c706da 0x288c28349798d12 0x1b1c1648a6492fb) (w 0x9b43c149818d96 0x1ae43714a0384ce 0xec166825e94cb 0x1b1c349836d06de)) (q (w 0xacc1b74abf8d96 0xc6415a42b38692 0x4545854319864a 0x18dc13585e2864b) (w 0x158c54a4b5d8b6a 0x135c26d847e952b 0x198630e866096db 0xef25c3c26b17dd))) (q (q (w 0xdf414c4b918692 0x150c6024b9382c2 0x198a5e3c59b0dae 0xa525e4c60b0c1a) (w 0xc625e7c22b0452 0x252e42e894b11be 0x2e4e3af87391725 0x2f7e09980090e51)) (q (w 0x1c0a602c5930a09 0x58407880e3023e 0x38c0ae4c1182c6 0x1ac3814c13822a) (w 0x304c6088c1580de 0x15242b5847e9823 0x30445b685a50b46 0x284c2cf4c138a4e))))) (q (q (q (q (w 0x305e2a28563152a 0x19a430e863d08fd 0x4541c04c198cd6 0x9943b887030682) (w 0xa64121823d04d2 0xd0c1c04c1b8536 0x306a60fc115183b 0xe3a60acc1f182a)) (q (w 0x15142804c1b87ea 0x15142b1859e9843 0x30962a18a8e9847 0x22fa613c61b1471) (w 0x234a614c95107fa 0x30a661483f507ee 0x44e071811302b9 0x167c615c7070fe1))) (q (q (w 0x2d32617c543185b 0x29c05e4c318236 0xf3c15587949867 0x2a545b68c18879f) (w 0x129404b4795982a 0x217c0ff88a4894b 0x45406f815c9833 0x2e4c37c876a81bf)) (q (w 0xf2421283d307ae 0x1d7c5e787ad084e 0x179206fc73901be 0x15b436c46f984d6) (w 0x129c3634b9387ca 0x5c00d87c6986b 0x2440604c378022 0x30ee341837e9873)))) (q (q (q (w 0x1fa261ec2690705 0x30fe4d88011002e 0x20e04880830181 0x14125f1c07917c5) (w 0x18dc2f04c418a86 0x136c2d24c438b6a 0x1ac08c8160988b 0x8bc2e188f48233)) (q (w 0x47c1924c478452 0x31263a681ba864b 0xeac1f482ab0f35 0xb5416b86d48f37) (w 0x313621b85009897 0x1882627c62b1381 0x1da63058769102e 0xb541698c3b1895))) (q (q (w 0x314e1f0837e98a3 0x314a62ac2bd0c41 0x10245324c538682 0xb54169838498af) (w 0x316e02885e498b3 0x317616b82d317dd 0x317e03780f102c5 0x12dc25dc4bb0bc1)) (q (w 0x318e01d825e98c3 0x137a62dc04f18b5 0x2c2a23dc47d08f6 0x27d223ecb2101c6) (w 0x1a4c3634c658c56 0x1dc440d4c6786e6 0x1b4a634c60b18aa 0x26ba635c6110c1a))))))) (q (q (q (q (q (q (w 0x1702636c9ab13fa 0x27f44834c6f8932 0x13dc2384c719206 0x31d630d86c298e7) (w 0x97a63bc03f0879 0x1ac5a84c798c56 0x31ee071850496a3 0x4400d80170f89)) (q (w 0x90c037829a8f8b 0x31fe3b0829898fb 0x58c640cb470535 0x32161e886d69907) (w 0x30da63bc23118ed 0x123c3824c3792be 0x2534198885c990f 0x322e35a86d49913))) (q (q (w 0x28e2646c6471595 0xacc15a4c8f8c56 0x10bc63286789923 0xbe41808a9a98cb) (w 0x32564fe898c9927 0x6c00880170ff1 0xfd42154c979312 0x32645d78c629933)) (q (w 0x2ea631caaf1632 0x2b0c14c4c99815e 0x1d941c24ac3884a 0xf5435a86d69937) (w 0x1e9c2104c9d94b2 0x124c0ce4c9f8e66 0x124e5ab8162833b 0x10925abc9e90db1)))) (q (q (q (w 0x1af4364471d8e3a 0xf0437f8c929943 0x1eb43b28421183e 0x1bc03585050fb2) (w 0x2e1a651c0ed0d36 0x1a0c51d4ca59806 0x28ee4e789e90702 0x1bca111c9c10445)) (q (w 0x58439789cf04d6 0x82c6324ca78236 0x1792632c33109ee 0x16d42f78b870972) (w 0x1eec22c4ca984d6 0x32b61e8842a9957 0x1b2a4f3ca9313cd 0x97c16680dd185e))) (q (q (w 0xd1c58c8b2d06de 0x32be35e86c4985f 0x1d9421282890de5 0x274460f4cb18f5a) (w 0x11fc5858c111967 0x2e0c2824cb59642 0x2e0e34d80ed1946 0x328e58c8b2d04bd)) (q (w 0xa5a249c4930849 0x18ac3624cb7968e 0x317c5854cb9856a 0x328a089c1190226) (w 0x31da08cc6131772 0x1d944094bb9802e 0x15ac2b1877498ef 0x5844e883849977))))) (q (q (q (q (w 0x15ac2b18b2093a3 0x2c2c65981608ac7 0xd045664cb3864a 0x32cc2b1876b0d6a) (w 0x274408f8449088e 0x11242238cb493a3 0x152c0768c2c9967 0x1c3e387875a996b)) (q (w 0x26c64d8801b187d 0x1b625abcb570fdd 0x28b42cf4c3f909e 0x2d1c0b04a2d884a) (w 0x3745574cbd8532 0x1b1c2a18704997f 0x9f41c847058d72 0xc9c18d82b49983))) (q (q (w 0xc9e64789c08637 0x1672661c1ab0219 0x1a6c3824cc58fe2 0x26a4421886e8e0b) (w 0x267c4218868998f 0xdcc37381ae9993 0x6c00b87ec9997 0x273c1c04ccd9352)) (q (w 0x32c43fd4ccf8f46 0xf942b68ca70b3e 0x126c2288472994f 0x28ee1ed8a3a8937) (w 0x1a6259bc733166d 0x185c2214cb18886 0x11d4019846c8887 0x185e228846c8067)))) (q (q (q (w 0xe12604c30b1811 0x9ac5614cd1939e 0x23ae475836e99a7 0x258c66ac6ef1365) (w 0x3366179845c99af 0x2fba61acc351471 0x31dc1c24cdb8c6a 0x2d0e5118b4299bb)) (q (w 0x284e2cf8a130da5 0x1ce43fb8c231825 0x304e29388131022 0x337e324840b0dc1) (w 0x2c62670c5431929 0x1ae465186c5059a 0x15b41ef871c99c7 0x339e40687a699cb))) (q (q (w 0xf44131842517de 0xd1c35186130722 0x4fc59687f899d3 0x33944638ce90282) (w 0x262c18686ef0c6e 0x7e44c285eb0c06 0xa04671898f12ae 0x33a64a1898d0c2a)) (q (w 0x19dc60882f7166d 0x12bc271864b08fe 0x1aec3158c97056a 0x29b436386cb0d7a) (w 0x15144c788a907b6 0x150c64a854b0a92 0x259c47688ef1312 0x1a62608c1f9130e)))))) (q (q (q (q (q (w 0x110c1a489fd0a72 0x19243238cb9192e 0x13dc33c86770c52 0x262417b830b10ca) (w 0x325635c86a111de 0x2b2c1e8855f1459 0x14e464b4a2d96c2 0xd244fe8c350d32)) (q (w 0x19243238cb90886 0x1a8435c8c95145a 0x32e229cc8ef1312 0x154c1a48c970c96) (w 0x262463383730d82 0x1fe264ac62911de 0x97c64a810317c6 0x18ac27b81ff0106))) (q (q (w 0x27441348cb297c7 0x32d42b58b831282 0x19e433b8be31152 0xbe4180886509ee) (w 0x23b414082f70616 0x261434d898712ce 0x329c46383db182e 0x26346088539131e)) (q (w 0x25064ab81f919d2 0x16945858c870ac5 0x307c62f8b510b3e 0x1eac4e787330fee) (w 0x10943d187a50f4e 0x14e44c783db1282 0x259c4768c110d36 0x255c0fc8985130e)))) (q (q (q (w 0x14e6293898d19d2 0x97c05a803f08e1 0x30c406e83731996 0xccc4638349076a) (w 0xba42c384c71972 0x191c5b086771596 0x1b1c2a98c9709c6 0x1ae4477898914da)) (q (w 0x1a9c34d851f191e 0x16142ae40b5930a 0x337c5cd89fd186a 0x22a40768c31118e) (w 0x147c34d8ce1016a 0x263c35386b9191e 0x164429c86ed06d6 0x261447789890502))) (q (q (w 0x2634674895703f2 0xf4c1eb83ce816b 0x1eb406f8425084e 0x28b431a8663105a) (w 0x186c27d8543056e 0x147c51c8c350d8e 0xd4c35086b90d4e 0x7e44c3896711da)) (q (w 0x26142f9898d19d2 0x2d44c586ef061a 0x20a43ca40df92ae 0x1ea44e789e915a6) (w 0xf6c21287a30f4e 0xc3437780df131e 0x23b405a898b0be6 0x7e44c2898712ce))))) (q (q (q (q (w 0x209a05acce912ae 0x9ac2da830d184e 0x179460a8caa81bf 0x1ac4e78a9315a6) (w 0x109456187a30f4e 0x18d431c8b6107a2 0x16d418686a101be 0x339c21240df84d6)) (q (w 0x37c4c783db16ba 0x180c4c5830d0dde 0x33a44c680b50bd6 0x259c476895703f2) (w 0x219205ac985130e 0x31e41b640df9086 0x1a2434786c511d6 0x14e630186a88667))) (q (q (w 0x1e56140898d0666 0x7840fb80df118d 0x1ba434d8c2e81bf 0x231c4c7851f0ada) (w 0x318c67186ab03aa 0xa04351898d11fa 0x2d44c288ef1312 0x37a416c7951316)) (q (w 0x30c206fc8ef1312 0xff406e88c70d36 0x2ebc166842b06ea 0x1ae451c8c3509f6) (w 0x1aac28f8543130a 0x304c5ae494192f2 0x2afc4a0898f0dd2 0x20b44a1898d01be)))) (q (q (q (w 0x2d43ca898b0be6 0x23b44b38987130a 0x31842d140b58502 0x1e56029845881bf) (w 0x20b640287d70a01 0x25061eb826f06fd 0x1bfc19282710705 0x17824c4ca9b0ed6)) (q (w 0x37e06f84b30962 0x30405080910f8d 0xb405e40c1817e 0x3c4281402d817e) (w 0x18d42f149d18892 0x35606a8440945b 0x14625c1c5691229 0x2dd41994be38252))) (q (q (w 0x304e088838a9823 0x305648f85f70665 0x1abc60a865317e1 0x16ba617c91d0a5a) (w 0x2482618c58109c2 0x442be85ad0aa2 0x30c421f846f09d6 0x1f0c0428175007a)) (q (w 0x14b448e81350272 0x73417880ac98c3 0x2b6244857d039e 0x211a0e7cc310035) (w 0x27ac4904c638eee 0x1f0c06680ad039e 0x5bc0b9807b0112 0x14ac48e8c611006))))))))) (q (q (q (q (q (q (q (q (w 0x1a8422e86e0815b 0x318652d890c839f 0x14ac216890f072e 0x1aac617892098f3) (w 0x30be63c890b0a56 0x104a63cc08902e9 0xddc54e840f0562 0x2b46178c61082e)) (q (w 0x16c057440f8a56 0x25a057c4cf05e2 0xb1c01a84a9035a 0x5cc05780b9017e) (w 0x2242d785b102ea 0x10fa01ac52b09ea 0xcdc2194097898e 0x296c20a40af855e))) (q (q (w 0x14ac60680af153a 0xba42194035806a 0x30bc207890f006a 0x4240ba4035815a) (w 0x2fc449040ad810a 0xe5c48580af981a 0x243c52d891d121a 0xd629580350442)) (q (w 0x1b0a0d6c4410d31 0xfdc21642c78c4a 0x103e42686d885e3 0x2a72209c03f04bd) (w 0x28a428c44a98a5a 0x2462267c59f098f 0x21242fe880d17de 0x28a631b85eb0db2)))) (q (q (q (w 0x2d84215866f1471 0x30be54e8b688cdf 0x2c0421683f90d89 0x247c3748a2887f3) (w 0x28141bd83790c06 0xfe444f80f90a96 0x248435586af0d12 0x81c6178a9d1246)) (q (w 0x243c34f88d7123a 0xd448b8521072e 0x28a652d890d122a 0x19c448f86e917e5) (w 0x248c2f582f70c36 0x1abc55986890d8a 0x227c49086ab153a 0x1f84511882915ea))) (q (q (w 0x4a42b485190fba 0x24542908a291176 0xe5c4878035122e 0x1aaa01aca5b121a) (w 0x2c92514c36f0d1e 0x30be1888bf389ba 0x318635586a11245 0x1dc102813902e5)) (q (w 0x325631b86d8990f 0x1f0a653c3df0ada 0x2c8c2d24cab826a 0x30544904cb38cd2) (w 0x1aac54e89230dd2 0xccc4bc4c158d5e 0x32d63558ba90667 0xd601a890b1242))))) (q (q (q (q (w 0x32e60b7805502e9 0x112a5d8cbb10ba5 0x247a3d8c6f10f62 0x1ad452c4ccb89ba) (w 0x1b6436b84b90c7e 0x33864e689e90a2a 0x1b5a01ac52f0069 0xff42164ce98cf6)) (q (w 0x22ea676c20719d7 0x2eb41fe885903ca 0x75446b891d085a 0x33c6573840e99df) (w 0x33ce0f385690b45 0x2fa267ac5f70d51 0x146448a4be985e6 0x105c5578b5299ef))) (q (q (w 0xd443e83a51216 0x105c5968b5299f3 0xd443e83a51216 0x32c1768cc099f7) (w 0x1a8c67c8cfb0f86 0x242c20b8b53068e 0x33ee01a887d074a 0xf444918ce91859)) (q (w 0x235c48e861317ee 0x2fde2cf87ef13d2 0x9645fb811119ed 0x2fde2cf87ef139a) (w 0x288c5fb8b5f1231 0x149c0fc859f0fe2 0x105c5a98b1901ba 0xd443e83a51216)))) (q (q (q (w 0x1a8c600861297ef 0x13542384c01868e 0x329c42687f70b46 0x172c31285cd123e) (w 0xedc1ff86c91176 0xbb41c882b500ae 0x10044918347179a 0x173648e88d704b2)) (q (w 0x247c31a85f7152d 0x168c65386d909aa 0x273457387ef109a 0x50448a88bb0a32) (w 0x100449185cd0222 0x2fdc2a18abf04b2 0x1a8c0fc88d7123a 0x2c642938c0107a2))) (q (q (w 0x105c5a983a51216 0x33ec01a887d1242 0x131c2d145cd99f2 0x247c2fb8ce2898f) (w 0x1bbc35489231242 0x242c35185cd0dda 0x21f420b83a516a6 0x133422e45cd806a)) (q (w 0x2d843378a6517d6 0x27f25e6c6a507ee 0x7160e285890a6e 0xe2c5fbc2ef08b9) (w 0x2994266866f038a 0x1a944908b6105e2 0x1734487859107ee 0xb2418c8336838b)))))) (q (q (q (q (q (w 0x24745b0842b05d6 0x119c64c4cf791ae 0x434244800b005e 0x23f40d5855d044a) (w 0x18bc5d782cf06ea 0xfec1fe89c1059a 0x24741a4834b19ee 0xfee4fe803511ae)) (q (w 0xfec1b685cb12d1 0x248435c8a39186a 0x1a843548c150b22 0x25a6193866e88cf) (w 0x242c35084671242 0x24740e2890d0736 0x243c01a887d11ae 0x54438341c58b9a))) (q (q (w 0x5462cf84cf0fe2 0x21f2233c05f04f9 0x198a60ac0350a4e 0x2d84215863505ee) (w 0x242c1fd836c9933 0x270448682cd0736 0x247448f8c9907ee 0x17ac01a887d11ae)) (q (w 0x313c33743fb8c36 0x167c3fa882907f6 0x28e44fe8c350a86 0x247435086ab0d52) (w 0x1ae40e2859111ae 0x243c60a892119de 0x2b8c2cf41c58b9a 0x2b8e34486c487f7)))) (q (q (q (w 0x1462627c62519ea 0x24544868c998246 0x17f43544cef8d46 0xd443e8cef19ef) (w 0xd4677887c99f3 0x211448f4cef939a 0x444091890d0c06 0x17ac01a887d0a32)) (q (w 0x2454422c1c51246 0x33bc3548cf91232 0x1fbc4e68a9313d2 0x27a44224cef8b3e) (w 0x10aa422c9cd1526 0x286c2f04cf98592 0x10ca28bc51719f7 0x216267ec2170632))) (q (q (w 0x1af467e86031996 0x227c3f785a30d8e 0x245448c854b108a 0x247455686a90bfa) (w 0x150c2e6890f11ae 0x1792422c92119de 0x14e448f4aad9436 0x21140e289230dd2)) (q (w 0xe6c608890a9997 0x332c34486a3121a 0x21143748921123e 0x714491803510fa) (w 0x7dc4218858838b 0x30540e281e11176 0x247446b803510fa 0x2e0c0e2c5cd121e))))) (q (q (q (q (w 0x21163508a648b9b 0x1b943718be90d7d 0x9f41c646e58802 0x173445d84091802) (w 0x235c48e86e5055a 0x242c1a381c50abe 0x2d4c48786a3074a 0x7145b4803510fa)) (q (w 0x82c18c84288b9b 0x1b965b481c48633 0x22ec1fe8a651241 0x7142af89150ad2) (w 0x71637286a10b9a 0x146a2e6c9fd1241 0x14a454e46e5939a 0x2fa629489169707))) (q (q (w 0xb345f64c11838a 0x1b1c36586890d7a 0xfb43184bed9632 0x332e6088a5a982b) (w 0x71448b891d015d 0x305458c40af9822 0xe6c665890c838b 0xd443e80af1216)) (q (w 0x2be33286d4806b 0xdba48eca770a0d 0xffc5d24c1181ba 0x16d42f685c2974b) (w 0x332e27985ae982b 0xdfa677c5330a09 0x146a67fc22b045a 0xed43184d018246)))) (q (q (q (w 0x572681c433085a 0x8842d649139226 0x341e075815c9a0b 0x34261cf81f902b9) (w 0x25ea685c5eb0d51 0x343629d853f0d8e 0x343e079869f0a0d 0x34462bb87090a39)) (q (w 0x1aa2689c9ff1221 0x152c2814d158c12 0x8242d64d1781da 0x10e42918d009a33) (w 0x34662968d189a37 0x1bb42a581f30b3d 0x341268ec5210ace 0x29bc1b34d058a5a))) (q (q (w 0x34864e68ada9a3f 0x348e2b481dd099d 0x31243f24d258252 0x4a421c8d109893) (w 0x10e4624851c9a23 0x6c00884349893 0x25d424e84e71a4f 0x34a607c8366893b)) (q (w 0x229a695c2cd04b9 0x10e437c4d2d830a 0x340c1ba4d2f8876 0x96c1a584349a07) (w 0x185a12dc37506de 0x18bc51c46178066 0x34ce35c8aa29a63 0x230a420c8410fc9))))))) (q (q (q (q (q (q (w 0x161c0084d2d9a5a 0xabc1588b9b186a 0x25d44748191031a 0x312269ac6b90d42) (w 0x5d269bc1290ad2 0x1f4421041c18382 0x3e41e3869f0a12 0x24a23e8c437072e)) (q (w 0x1f463e88d3991d6 0x7cc4bf83db0dda 0x254c4538d350a96 0xa0c05980749a77) (w 0x4bc07989bd1256 0xaac54d87290e2a 0x16941e28c510ada 0x2b7c1c086b50b3e))) (q (q (w 0x20bc3f88421084a 0x1eb43b2870d13d2 0x14043ec87cf1446 0x25cc472843915fa) (w 0x10dc00380050006 0xe5c19d83db0876 0x14844b340038d3e 0x27344e540038006)) (q (w 0x147c28089670f9e 0x5b2002c4370872 0x41403f80050382 0x7ec461888510c2) (w 0xc0ea81e703f2 0x254c47589290d3e 0x2a4c69740039a76 0x10dc29085010f9e)))) (q (q (q (w 0x10dc57040058bd6 0x17f44b740078876 0x14043ea87c1000e 0x2ce2f5869f086e) (w 0x1aaa097cb8d100d 0x1ca635081c18a5e 0x3cc472c9dd12cd 0xe7c0fc88eb1252)) (q (w 0xc4bf8729110a 0xad2001c9530872 0x230c0c38cdf191e 0x23a407989130236) (w 0x1ae4350843712ea 0xe7c0fc85271a72 0x25fc4bb8729110a 0x254c00186ed0dde))) (q (q (w 0x1ac441740039a76 0x272c4b349738876 0x1ae44bf87770fba 0x10ec21c86c70d62) (w 0x2b7e49f869f0676 0x24a2570c6b919bd 0xc2a188eb15be 0xe49f8d0d086a)) (q (w 0x16c42c0849f0021 0x2b7e2968d19093f 0xdca24fc49f0b59 0x141c49480dd17f2) (w 0x288c1c0867f0676 0x346c3f287dd0eca 0x127c28f89670246 0x80c56f8885073e))))) (q (q (q (q (w 0x25fc35e83db0326 0x15644fe86cb0d8e 0x244a24fc43712ea 0x48c1cf81eb01da) (w 0x147c2968967110a 0x7bc3e84913886e 0x13a44bb88610dd6 0x16041ed85af093a)) (q (w 0x239224ec5431226 0x824442839f01da 0x1554008849d03aa 0x34d41dd897f0d8e) (w 0x127c4538191031a 0x25d421c800312d6 0x254c21a8d0d127e 0x244434d80048007))) (q (q (w 0x26fc354896712de 0x42c363854304b6 0x1a3c3498aa312d6 0xc1a883b90322) (w 0xe21a8d0d127e 0x1b1c08581a31a05 0x2ca002c69306a2 0x1a2435586a90a3e)) (q (w 0x64c58183f91222 0x150c0d1842d076a 0x2602059c97511d2 0x804580842d05d2) (w 0x2cc36386bd0326 0x141a059c97511d2 0x1a7c07989730f9e 0x24a212dc33b086e)))) (q (q (q (w 0x25d400288eb0166 0x1600184351a1a 0x1572059c4e90b5d 0x201a1dcc4a71776) (w 0xee436243f98e1a 0x6341dd83b50d8e 0x343400180050322 0x1621c88e48007)) (q (w 0xe6c0c8c36f1251 0x1607681d7000a 0x1444282210859 0x62446188a70aba) (w 0x35c06683b50316 0x8840b74005894e 0xba454841898a5a 0x25d4474842d0866))) (q (q (w 0x63c107855c8317 0x14253818b0346 0x1b12002c6c70d8a 0x2ad20c5c6c7094e) (w 0xe5c0c8418f840a 0x1a842c386e28773 0xf6c1ec897f1186 0x180c540443587a2)) (q (w 0x1a843128cb0893b 0x1bbc362897f12ee 0x110a24fc9750dda 0x28e434c86a70b92) (w 0x10e457e897f0d42 0x79c0f98d2c8b93 0x148424f85c90fa3 0x3662a180d701b2)))))) (q (q (q (q (q (w 0x230c43085810165 0x2ce0ea81db03de 0x67a0f7c0ed13b9 0x1a7c07c83671412) (w 0xdbc494833b078e 0x25ac2ac88a70166 0xee40bb854301b2 0x2ce36380cd01ae)) (q (w 0x230c0c2855d0d8d 0x5dc4b587d11a6e 0x25d40c5801b086a 0x156448988a681b3) (w 0x2cc06c86c70a86 0x254c4b3818b0036 0xd9a002c975000a 0x3e4059c82f0ef2))) (q (q (w 0x10ec19d83c70d3e 0x16c206cc3b90322 0x218444284f90a5a 0x7540f181df12ee) (w 0x15dc6888c490dd6 0x6142ac88c30252 0xee40bb80d9114e 0x259c1ed80cd01ae)) (q (w 0x230c68889668317 0x364453419192fe 0x25ac3768191030a 0x3341dc83db0316) (w 0x24a206cc97f01ae 0x62e21c836f1066 0x624442852304b5 0x1ae44bf818b12d6)))) (q (q (q (w 0x229c4b3836f1252 0x1ae406c895301a6 0x34e06680d70d62 0xcec08d839b0701) (w 0x1f7434f877681b3 0x259c09485770a3a 0xcec06981851186 0x1ae44bf836f1252)) (q (w 0x10ec21c80050d62 0x1422002c0d7019a 0x1d7414d40cd8a86 0x288c2938d1681a7) (w 0x1400140d78f4a 0x5ba001cd0d127e 0xc2c21240058426 0x64629686ae8317))) (q (q (w 0x18dc4ed86650bc1 0x31220cfc43b0872 0x14720f1c3e50aee 0x36212dc4390246) (w 0xc4bd40d987ca 0xee610685ae8007 0x25ea0cfc5f1033d 0xf644a944358ab2)) (q (w 0x4a40ea821b1892 0x13e610185ac893f 0x25aa284c4371a1d 0x17dc35745c98a52) (w 0x1f462af85aa8ccb 0x14f426084f1002d 0x73a278c5ad0b62 0x163c15883bb076a))))) (q (q (q (q (w 0x13c429e84c10326 0x73e00985ad0b62 0x157c29e849f0319 0x1b8a1dac8c302ee) (w 0xeee35086df19b2 0x14fc1dd81e312fd 0x13ac27084f3002e 0x73c0ea83b50b56)) (q (w 0x25ac009817712ea 0x259c46181290b92 0x14ec21a818c82ef 0x5de4b5801302ee) (w 0x2ae20c6cc0d17e1 0x1a0c40981cf8eca 0x10e431b819f0bd2 0x67e1ed826b0876))) (q (q (w 0x1aba0f1c9750319 0x14f455043b58b92 0x30c44f58017086b 0x67c488449f841e) (w 0xed4301860912ee 0x24a424f8953072e 0x5dc4ba897b03c6 0x24fc001896b0b92)) (q (w 0xed661883ba83c7 0x211435381c30c06 0x25ec2c186a10d72 0x17240bb81e312fe) (w 0x5de49f800312d6 0x70e21c85251a01 0xeec13d845b00c9 0x211435c840b038e)))) (q (q (q (w 0x145456d855f12fe 0x221409c807b0872 0x24fc4b381770386 0x204457385210006) (w 0x180c30489111a5e 0x259c4bd86af0bd6 0x1aba001c177127e 0x1f844008d2f0bd6)) (q (w 0x4a421c85690a3a 0x259c00188c31a26 0xdba001c177127e 0x1a2434786c7034a) (w 0x3132032c6090d52 0x25bc33f8a530a86 0x17c42f78b4912ee 0x24441358d2f0742))) (q (q (w 0x25ec49488a700ca 0x288c40085091a2e 0x48c68087dd0fc2 0xc28f852f110a) (w 0x24fc4b384370872 0xcbc33b400382ee 0x5de2978a5e80cb 0x10820d2c33b0eed)) (q (w 0x5c69341c783be 0x9ee3128cae83c7 0x15020f1c97503c5 0x347c283449f8aa2) (w 0x14ee1ed841e89e3 0x14f62c0857d03c5 0x16ac29fc55512f5 0x16c4104858e8b93)))))))) (q (q (q (q (q (q (q (w 0x172454e84850902 0x48c42045e98a7e 0x2a744bf48e584b6 0x83c54e858e91d3) (w 0xf6c47289668b1f 0xf6447248eb8abe 0x25fc2c189671186 0x157c2c7895311d6)) (q (w 0x163c29f85b08b1f 0x17a444284850902 0x150c2918c4c8a7f 0x27fc03889108b1f) (w 0x2724453821910c2 0x48c21c852303de 0x288c2c785b103aa 0x17a4442825b0fba))) (q (q (w 0x157c29f867f12ce 0x8641d08d128433 0x24fc2e485e9110a 0x96e1ed83808433) (w 0x16ba1dcc5830771 0x2f64461820f0a7a 0x10e4061819f12a6 0x178440089671a26)) (q (w 0x10ec21c88e90c6e 0x1abc2f58219127e 0x67c6068976833f 0x86627081e2833f) (w 0x862001c0030a82 0x1a2434680030aa2 0xe0cf897b0d56 0x1d9410cc26b0709)))) (q (q (q (w 0x4a41f2851d0fca 0x15ec2be897f1186 0x157c260896703c6 0x24fc21c80c30006) (w 0x67c2758d13033e 0x34bc48840038a52 0x17ac49f88010c12 0x1e34e8006833f)) (q (w 0x14bc0f1c3330d55 0x24a44b381c3110a 0x25ec40589c5000e 0x17f4488896f1a5e) (w 0xc4b5893f0c12 0x67e0cf87e10bd6 0x19ec6268a6312f5 0x2b9c511884d0da6))) (q (q (w 0x24fc0e185250fba 0x25ac37485670d12 0x1a844bf86370006 0x221221dc19f0d52) (w 0x67c21d851d96ee 0x10ee1868668833f 0x199a0cfc19f12cd 0x2a4c2f2453d9052)) (q (w 0x15063b28c3e8a7f 0x2dd22bdca150db1 0x1bb4384458f8d72 0x1aa22e4c56707b6) (w 0x14e44bb45e99486 0x37451b4709833e 0x24a4363836f0a86 0x1c24344868f0a12))))) (q (q (q (q (w 0x14943ee8a2312f6 0x25ac49f84370386 0x180c28e89670006 0x1aa2001c19f12ee) (w 0x130c33a419f8c0a 0x192c33a41c38cf2 0x1c260f984208a3b 0x173a430c5690b3d)) (q (w 0x1a5634a85d31a56 0x5ca453c4f308ed 0x109a461c13d00f6 0x296c00148e58f5a) (w 0x23ae31b871c91d3 0x31d2474c52f11d1 0x702489c5c10a86 0x1a8c5e1493f8d46))) (q (q (w 0x2340b949738a5e 0x27262bf8c8c92eb 0x282635284090729 0x114251bc0870541) (w 0xce23680330946 0x2e42251c0f313b1 0x3143c144038806 0xdfc4a0838307a6)) (q (w 0x9541a4836c94bf 0x2a8622a89ca9523 0x1142522c3131489 0x14cc23f4ab5807a) (w 0x1ba45824adf8932 0x2c1601f825c9607 0x256a5c6c0dd1485 0x150c12a85050d36)))) (q (q (q (w 0x1f7451186c706da 0x25945c685670a32 0x1a8c3508b3117fe 0x52c28f86890d1e) (w 0x2e464ab852912b2 0x17842f282dd04e5 0xe941cb888085bb 0x2f6633f83809777)) (q (w 0x1c0a5f8cca10569 0x207a5fcc0e901f6 0x224400880170036 0x13842758016987f) (w 0x31364e68c989893 0xdd463ac1ab0865 0x26a40088ccc991b 0x32660eb8d069353))) (q (q (w 0x1b1241dc83b06cd 0x30f41254ca18d22 0x1dac37f87510256 0x134422e47519536) (w 0x48c47642f585ea 0x2f3c3ad89cf0706 0x17ac30188ff061a 0x21e4268c22d0456)) (q (w 0x2b9c28c4c3d8a5e 0x8b429085670d0e 0x32fc0ae4caf845e 0x14643f2873903f2) (w 0x2812658c5270ace 0x2abc36380dd0a86 0x159c65786b11206 0x212436b4caf8a4e)))))) (q (q (q (q (q (w 0x1b2435887918f22 0x150c4818b19059a 0x23840fc86ed185a 0x2abc1fa82b501ba) (w 0xbb445b83d107fe 0x32bc088811d0c26 0x89c116869b0a4e 0x159c351822f11f2)) (q (w 0x22da657c8f511da 0x47430982ed174a 0x1a8c47c82270222 0xa8a5d2ccaf1962) (w 0x15602a8caf8c12 0x1aaa658c6a31a29 0x33663518ccd8a3e 0x4dc3d0810917c9))) (q (q (w 0x2f3a5f2c347027a 0x10943d38ad30be2 0x21e40ef8ad38752 0x23fc375830d17ca) (w 0x2d25f2c6a319ea 0xdba5d2c3a9174a 0x4f409b87a10212 0x2e744788ba510f2)) (q (w 0x241c65888d517ca 0x101420388e1116e 0x1a8c1a383f305da 0x32c4159440787a2) (w 0x1e840a084170822 0x2cb41a3836f0196 0x2afa208c6cd080e 0x10cc08680550356)))) (q (q (q (w 0xe2420888e1038a 0xdbc06587a1027a 0x15647c8b2d068e 0xdb4200824f19c5) (w 0x7161a3822711f2 0x1e8422183b701a1 0x89c1278279056a 0xe26351834711f2)) (q (w 0x241c02a839104fa 0x2cb41b786a3038a 0x10461a3840706da 0x10cc5f681691985) (w 0x1a8c47c82270d56 0x2f961a3836f165a 0xd1c1b78b2d0219 0x30b42b388ec9a07))) (q (q (w 0x152c34d86ab0a3e 0x2f4c47886ed03e6 0x23d406e889b1a06 0x10440098be511c2) (w 0xe441c48c91058a 0xdb4351890700aa 0x23e4203836f165a 0x23d60e28347044e)) (q (w 0x2e94478855917d9 0x238447a810710f2 0xb14208801317ca 0xe441c488d51922) (w 0x1a8c0e2890700aa 0x101c1b6836f165a 0x1561a3822711f2 0xea40ef863719c9))))) (q (q (q (q (w 0x41c551887911e2 0xffc45b83b706de 0xc3420089070dd6 0x96415a83ed11c2) (w 0x101c1b6825511aa 0x23fc1a3822711f2 0x716351805519ea 0x25cc1868ad310f1)) (q (w 0x1bac0e2889b03b6 0xfb448388b711c2 0xad420088d507fe 0x33d412c825511fe) (w 0xf44203836d00aa 0x1a8c1a388f9044e 0x32c59687a080ab 0xdbc02a86131802))) (q (q (w 0x327c0ae4055868e 0xe265e285e4838b 0xea4038830b0925 0x2fc0d480ba876f) (w 0x15602a89028353 0x58a203c6370bc5 0xc345e7441180e2 0x1e8640085e28927)) (q (w 0x180c47f48b78f16 0x8bc11585e30c6e 0x13ec36248f58bd6 0x14a40c64ad38aaa) (w 0x48c1c1418d91f2 0x18dc53088fe974b 0x2c6c2f18b9107a2 0x1d944008383070e)))) (q (q (q (w 0x159c28c87e50fc2 0x23b43508123120e 0x18244ff86a90a3e 0x2374117822d0456) (w 0x2f160c688f100aa 0x2ebc196825509f5 0x10ac362836d094e 0x2c6c5c883d10d8e)) (q (w 0x1f943b28383070e 0x23b42b381230a32 0x1a3c350851f120e 0x17ac35486af0d12) (w 0x2374116822b178a 0xe1e0c688f100aa 0x21e45c8c60916ed 0x2bfc28c4387870e))) (q (q (w 0x21e41d0812315ff 0x241c47685670a5e 0x1abc354851f0d42 0x27525e2c22d0456) (w 0x2f1446e4be584b2 0x23540c688f100aa 0x7542d24bc5870e 0x238463888fd0a86)) (q (w 0x23d4268865b0cb2 0x17f430188ff0bc6 0x1d8440087f7179e 0x48c1c1878b0f1a) (w 0x8b411583a10a4a 0x23c411788f9044e 0x17ac1c388d5031a 0x15602a88dd178a))))))) (q (q (q (q (q (q (w 0x241c3508c3d0d55 0x636116822b1572 0x21e429785fd03c5 0x23b45e2838700aa) (w 0x78e60185e280ab 0x101a1c3c39d0925 0x240a203c22f0456 0x784430405580aa)) (q (w 0x1a8420389068927 0x196657988e089a3 0x8b4115839b1749 0xa8a47ac05511b2) (w 0x287447a4ba58656 0x15446c8229137a 0x14ae2958a4a91eb 0x12ae25582cf09f5))) (q (q (w 0x311a525c5491889 0x23543ea85ff0f82 0x1a7c07983a70a0a 0x2f162f5805511b2) (w 0x186c5e2852f10f1 0x1aac36386c50a86 0x101a5e2c6a30d52 0x1ae43bb89071016)) (q (w 0x1a7c117822d0d62 0x101e2f5805511b2 0x21e462383f9169d 0x236434f852f0bfa) (w 0x17ac35186ab00aa 0x101c362861b178a 0x1a8c354860311fe 0xbdc21543f99206)))) (q (q (q (w 0x1d7c67f8bcf07a2 0x15446c83990eca 0x201c0bd8c46978b 0x18242fe88d5178a) (w 0x17ac30188ff080e 0x240c02a88d90d3e 0x2fb647a887916ee 0x2bca1fcc3f911ba)) (q (w 0x1ae43bb89070f0e 0x8bc116822b0d62 0x11b2117c05511b2 0x2f1c222845309aa) (w 0x23c4280870b0ace 0x226c36385590a86 0x1fdc427836901f2 0x1e343b28a6b1446))) (q (q (w 0x241c57983db0f0e 0x8ac29786a70d42 0x21e41cb8229045a 0xfe4470822f11ea) (w 0x240c02a88d90d3e 0x1e2c3b083868453 0x17ac301818d11fe 0x15446c83970452)) (q (w 0x23520c6c3f911c2 0x23d443c818d1722 0x63430a88dc831b 0x2d3c0e088788453) (w 0xc345e7875d14d6 0x8a42f5860311fe 0x1a8c65888d50746 0xfe4470818d11ba))))) (q (q (q (q (w 0x19620c6c05511b2 0x13444098765178a 0x17ac47f890711aa 0x1abc6068a9d13fe) (w 0x15446c822b0d56 0x23c443c8bd311ba 0x15628f85210a46 0x180c48386eb11fd)) (q (w 0x2fb43578a9d11c2 0x21e402a818d0a5a 0x1a8429c422991ea 0x1bbc48388ff0457) (w 0x6345f688e10dda 0x8a611488f100aa 0xb241758cfd066d 0x21141a685370aba))) (q (q (w 0x1b1461a8b610856 0x241c1fb8bcd0d8e 0x1bbc374840711c2 0x1644354860311fe) (w 0x32c435188f9044e 0x1540c6822911ba 0x2e7447840559206 0x8a446e86a300aa)) (q (w 0x636386881280ab 0x1dda113c4c10b61 0xd341de42298d66 0x8be5378504845b) (w 0x19d433c84c30ca1 0xef60338296870f 0x221202ac05511d9 0x128455a43f991d2)))) (q (q (q (w 0x134628483f8880f 0x2b7a284c6a10dc5 0x3940bc46598c16 0x21e62f88b5c82f3) (w 0x1f4a442c5ed1885 0xe845a847d383b6 0x23563758ca69137 0x128a46cc6b91869)) (q (w 0x1a7c4be44a38736 0x238647b8cc891bb 0x3392474c901198d 0x7d41db48ed83ce) (w 0x20de34e8836876f 0x3292047c0f7011d 0x7fc06048f18bde 0x131e2b384c68183))) (q (q (w 0x162e2c584890b19 0x2e1a2c6c6a119e9 0x1bb447648f58bde 0x131e37684c691db) (w 0xf6239803d0935 0x23de00580131985 0x23e62a2854908fd 0x16d4120869d0b89)) (q (w 0x240e00d8bb891ff 0x12ae36584ab0369 0xeac0628c5b0f05 0xa541b4836505aa) (w 0x1d7c3868add0706 0x154135833b0eca 0xa5415d83648f07 0xcec3af870d0f06)))))) (q (q (q (q (q (w 0x1c3c14a478384d6 0x9ac2f78c5d05c2 0x31437f470f91ea 0x17141c1802918b6) (w 0x29ac4e289cf06d2 0xcec34e875d0eb6 0x9042da83770006 0x241e02a826b0bde)) (q (w 0x1c343c1802106d1 0x1e0e1bb80030676 0x170c24b865518a9 0xa543c188070b8a) (w 0x1c8440b8907052e 0x9ac2f7869d1536 0x90419d870f0b6a 0x1c3e02a88f50c1a))) (q (q (w 0x1ef2483c4970ed1 0xaf438789070d6e 0x201c2e285c30caa 0xddc001869d0f06) (w 0xa5447a860d1952 0x16d413585ef052e 0x1dac30f86448cab 0x1e0e02a881d0c1a)) (q (w 0x1ec240ec24906d1 0xca433c47b180aa 0x2b845cd43298c56 0x259446086a1191e) (w 0x238c2af85670ad2 0x9ac1c1490792be 0x9544878bff12bf 0x11144ad86250baa)))) (q (q (q (w 0x2814281867f0d36 0x1f7451187e50eca 0x24f444181230a32 0x2b7e34486a8956b) (w 0x2d462a18b4f8d8e 0x14a44ac8907156a 0x180c30a851f0a5e 0x80c0c94b5d92ae)) (q (w 0x97c0d981b5001a 0x14b45144b878dce 0x2ee62ac88a49453 0x2f1635d85530d8d) (w 0x294c344819f157d 0x241c55a4bc78d8e 0x290c4ab80dd020e 0x185435486af0a3e))) (q (q (w 0x150c2ac89590c06 0x273428c4907978e 0x180c5ae86ae956b 0x220c48388a501da) (w 0x1852483c60316ee 0x1a9462b4b5d8c0a 0x277e4ef815c978f 0xb5458fcb1f0bc5)) (q (w 0x23d448b42d585ae 0x267c3e24bcd928a 0x4c005810e8f8b 0x45c22a8ace821f) (w 0x267e02a85190a2a 0x15e63b687eb0af1 0x1fae09283430705 0x154378872501f9))))) (q (w 0x1c9615c824c81fb 0x2b3e2b68569131d 0x2b3c463856711a5 0x4400d801c959f) (w 0x436c86d002e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,7969862720892540469396),(3,13134550210372281212969),(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(22,7674638256168252850309),(23,12147826821),(25,8744801651410700206278),(26,11274756136),(30,8560316189676816998536),(42,35),(50,8892402627796626907281),(65,7674638256169058181253),(71,30528771416412520993398789),(75,14966907014),(86,972877036053012613),(87,13245338775502938030142),(89,302092432050233696536049893396),(90,68915449876284992429301785),(96,4219216619733235869011128433573952),(97,15099961385),(100,15975105562108967944211),(102,1531345377126023188),(104,9224480046619869487251),(105,125732122414916735919751176),(106,14631461015),(107,1445708811263516697),(108,11437553313092724842521),(111,7261974186584418511328205823664160),(126,163423802254450952530827460612),(135,98966516703367),(137,65968618583412868917040702894438080537),(140,628942455813065196065067876502),(151,107900466575600955592851492),(161,6678523082288150012038),(162,100066162573463),(163,15570042904),(164,815249949449183366),(168,21270000932261458332952082124017762329),(187,16510165145),(188,15237249312708716838931),(189,16980590701),(196,1013416029299327124),(197,792320313167227027617246085137),(198,2941237),(199,7969709596305985274001),(200,15571099801),(206,703177750596666467320108105748),(207,16510754985),(210,15385134060406556778549),(212,62870636581021727692275848),(214,9224480046622554079378),(224,2015385),(225,1085497268139319472),(226,21269432945554720984623190829835665428),(227,792320313167227029817275965465),(231,130870905739043096184111142),(236,2941225),(241,316951037510582239310199111718),(247,26296719373020321737318425),(268,11437260579666835873814),(271,972891881875767367),(273,631423777865834847792350462114),(275,8302039256846978113696),(276,15385156578404693925938),(277,2089201),(278,9224227823600595624093),(279,1391676062706630676),(293,10773348923201055662084),(294,10773348927599370608644),(301,93696436785893249061896214),(302,810742502202318980),(303,1026915284316102788),(304,1026919682631049348),(313,10846928735012546469894),(317,139104396026043),(318,95668787273862),(319,100067236438150),(323,100615380787239),(341,14794766160564486242338),(345,125356876406952),(355,1139548160853319900),(362,886458763716527409739390640166),(365,11437233557518980341775),(366,886453928013438110653714071558),(367,132504104542368),(370,125732343802867218601263118),(374,1107986125795221654),(376,140200686051488),(378,16108085391),(396,70729281746454453261951121),(397,8892384591956164354210),(402,119988322814686348131360772),(403,77078356138430072930951330),(404,9335137996364538290321),(409,1139546510713069736),(410,76775644847480476873851038),(418,14757656497436332810258),(424,100067639189659),(433,11363464596172608667668),(437,16576921686),(451,9372031486712591286446),(452,31435687268183406276821014),(453,104465886920854),(457,89767464909768833163198496),(473,126035017979635242799349786),(474,631424986754720441879003136159),(475,316939248823444847516824272913),(476,9408852906269245431953),(477,1148555360040894670),(478,89465565527763905669283876),(481,3137877),(487,262461726587306266396180365340),(501,63477086921929593147719996805176737822),(508,548888),(509,2596462902913208890840510437507104),(512,9408893424920318804130),(513,9408965480315199152285),(515,125359158239381),(519,15790989457674050715710),(520,693273020434064477219409002513),(521,1026929028479910053),(538,1013430327178428571),(541,911162558709727164256689332265),(542,887298196832829572),(543,13826056326),(544,14631461010),(545,1868003),(549,1459221259950268420),(552,125358017388676),(556,1468220762757849094),(558,131957436039342),(563,95668787273879),(573,1513271053555212304),(574,17614096554156082120528953502209196036),(575,15053020595190753755202),(577,923326993851793540),(579,932334193106534532),(581,986377388634980484),(582,119860593524899),(585,871548476862218111512295497753),(589,8560316189676816892036),(590,17114734808),(591,76473782476094126723580058),(593,10330568524685056933913),(594,887303695062114436),(596,17114603673),(597,76473413554722347943174292),(605,13208337185019731238982),(606,128452427041132916653998094),(611,314466089676631058707153944598),(615,316941969976585270539126571030),(616,186922882850869),(632,287228687991267186410464362516),(636,8302034753247350349981),(637,1080994217999302828),(644,140204511576254),(645,2596435660676373745414097042931732),(651,272378244330078866032745299990),(654,8892393620597305114799),(661,1085491220019675289),(668,2015473),(669,792320315454636805756142673968),(670,128453091209504457738551344),(671,1860043827285901350),(672,11474451344426015637566),(689,119688342092277903713206338),(700,2555846082366163931527589801771038),(701,2596462899286431431994423353262112),(709,139653010940062),(710,17114734821),(711,140204713058533),(731,139654017376430),(740,849265253923603832262216835094),(742,140202497867816),(756,15570739348),(777,104465887043734),(778,1900727),(779,8560316189677488537798),(780,235),(784,1639371844329504812),(785,1639370194458083372),(792,1053947328648847525),(793,623994626362167588914137006252),(802,13503584177088541343790),(806,139654084812974),(807,1387141674270367769),(808,139654017433774),(810,7261835529137998185228618292338724),(812,15053034108739421585474),(816,911162558709727164258098741325),(818,16175112408),(823,9408979023553701093566),(835,1927607718509297714),(842,70126147096801536703266948),(863,1148555905367113890),(882,1860035030454681622),(883,125355601207437),(888,14351864145614343290884),(889,93696436745360301518741529),(890,14499438098204019703812),(891,128105319268406),(892,13208337185018053320745),(893,15237235799160585879571),(894,3285263),(895,14942159955973048942596),(896,3318039),(897,15089733908562725355524),(898,15385733114473745154116),(899,1878064822462644244),(900,792320314347832162433349648413),(901,2576106206630961587893010451324966),(902,3547445),(903,886395595645352090584001904681),(906,3318025),(907,3350793),(910,2596462899286320620911296640319520),(911,15384809751750262292499),(912,14352044302795457003554),(913,14499618255385133416482),(914,10773348927599706152964),(916,2089113),(917,16980476083),(918,3350807),(921,3449113),(923,3514649),(924,3547417),(925,3186971),(928,3318043),(929,3350811),(930,3416349),(931,972865490979594373),(932,3547421),(933,3383583),(934,3547423),(936,1900373798425918812705989290977632890515336705685357477892),(938,3252519),(940,3350823),(943,3547433),(944,3481897),(946,3547447),(947,128452426897000134244352014),(948,33853944744784538091667500),(949,14610298719827390726178),(950,14499618272979467206722),(951,9371765743541136334889),(952,15089914065743839068194),(953,14794766178158820032578),(954,14942340130748496445506),(955,1878068122608222258),(957,2531609),(958,1318510146938183532983522861252628),(961,980486596373007170792585642030),(962,2548009),(964,3137847),(967,15975159621799385645094),(968,316951037953358140274756796466),(970,1468220762757849127),(973,2555846072693576652367855465283614),(975,3350847),(976,1914090321752113190),(982,3547457),(983,3252551),(984,30225949706249592599789572),(985,262473514794756239832709087236),(986,3285317),(987,3318085),(988,3285353),(990,1945622117018779698),(991,3318109),(992,3481957),(993,756685010740740136),(994,1026940575633997924),(995,864771401797632064),(996,138548264091780),(1000,1013430876934635615),(1001,26296534901074886576562205),(1003,3514709),(1005,2924887),(1007,3449175),(1009,257518127749439373908791050262),(1012,1143994578694602878),(1013,11437373169657520111635),(1014,1080944183911415920),(1017,2892057),(1019,3514721),(1020,80273342496854),(1023,8892384591954553602207),(1024,3481959),(1025,972865490711134341),(1028,99516809453721),(1030,3449191),(1031,1616843949178806294),(1034,819735405523927094),(1038,762606126775057607192802918405),(1039,684627416702812184),(1043,316946806270231605805400326182),(1044,3481969),(1045,1008886589873487968),(1046,1607848844820414532),(1047,1860053724098740274),(1048,810728206269186100),(1049,4685909891719534911517),(1050,279804976653788186214161260582),(1051,7221300422609028972431230869250068),(1052,287228385649131817761157406740),(1053,28135200106132086874089517689335148245979349696516),(1054,28135200106132086874089517689335148249828580032518),(1055,93694961046367352297766943),(1056,12654745688531666354198),(1057,1053948426549715089),(1058,140204712902846),(1067,1031423831812767891),(1072,871548476862218111512295505951),(1073,631425893670432554441829171358),(1078,981897982155816976),(1084,13208440776057900425257),(1090,1612358493171130438),(1091,1080962875139153972),(1101,84628054247701536751951879),(1107,8892375602351109079176),(1115,1400679964231876646),(1116,711649014467035166),(1121,972878135564640391),(1122,689133764974657566),(1130,14093884491595690549279),(1132,17114833101),(1134,1878049427688955924),(1136,1026926828583682064),(1138,130870942632533442693562400),(1139,8633945521840339550353),(1140,1080970024112226320),(1141,2596462900193014985622268521349152),(1142,38387453493345594139607071),(1144,316951037510568726310146203689),(1146,1612349146516611113),(1147,995384038536683655),(1148,15053020599040051101762),(1150,626468390451434466762393141408),(1151,13134550210372348321833),(1153,8634058124478226407589),(1155,1139543209762267200),(1161,7221164292122016912313637610954820),(1166,287234733948715503540240941076),(1173,227807566105550905620778090504),(1178,16845807764),(1183,1499289),(1184,11437274090465718059055),(1189,7121280982050014674960),(1194,130870057148278909912252424),(1199,11437233557518980292630),(1204,77078356160951922109980834),(1206,76473413595259146729726109),(1208,1080994217999442085),(1209,15369429145),(1210,972870438983245974),(1212,1139546511518761141),(1214,1878064822194044948),(1216,9335106464567996563618),(1220,28317776252625949069271216343440862218175268405252),(1231,465523892125557326703118934011255638245380),(1236,1080983771162443888),(1238,102266259734690),(1240,1144034165945630846),(1244,1540284404780949583),(1245,139102986346644),(1246,1387138925356941337),(1247,99517144998021),(1248,9408893426020367302818),(1249,130305081319584),(1250,3416421),(1251,107901352276055761768742960),(1252,9408979023553701355727),(1253,1540300898059345990),(1254,3383639),(1255,3383607),(1256,12544240884268300181509),(1257,26598655675514100539138070),(1258,9335097462319832473764),(1259,231981141728482844655400983932343267865469223761395716),(1260,84628017358724685541613588),(1261,14093884496544566616126),(1262,26296719373020321737285652),(1263,232759326963668701521337565204),(1264,11437535302542707580950),(1265,626473226597619456475192303809),(1266,93694961032856553415680031),(1267,1860096054491103270),(1268,3383679),(1269,1139534415280054432),(1270,2596462894450396080603087229083670),(1271,316951036698848919079554048031),(1272,1134995623226376222),(1273,8302007698110253547656),(1274,8633945526239057166495),(1275,7969862721992052097160),(1276,1612349146718314566),(1277,14563409944),(1278,17114833116),(1279,1769641),(1280,98966314582056),(1281,2150098843603310617694332275277828),(1282,35062317171089653530542100),(1283,15839461502),(1284,9408663734191356371094),(1285,11437841544018766643222),(1286,14496546928),(1287,869283249036984350),(1288,2892087),(1289,2596462902913688519698325548236832),(1290,115759370031484459931009056),(1291,123159798612008),(1292,1135039057156775977),(1293,2941271),(1294,2548021),(1295,1148518521434792086),(1296,1148518522240098454),(1297,3416405),(1298,103065648925530853865095200),(1299,128103306002456),(1300,123707206082708),(1301,316941969976585270539126882336),(1302,1612420065218281510),(1303,97021019827457707723063328),(1304,2629941),(1305,1974488),(1306,58035006949893827085934615),(1307,1044928033423917189),(1308,17114833132),(1309,1022577162761848144025352593430),(1310,7121168378863580069916),(1311,118476722705714804257079302),(1312,2629943),(1313,16577372308),(1314,8633945523490613698722),(1315,2089192),(1316,12581251468754810495046),(1317,106390195001530327132381216),(1318,115759370103550851135701040),(1319,15571026103),(1320,14497013929),(1321,139104396026076),(1322,2596462885684466236647276879806489),(1323,125906229543081),(1324,2150158270771006118241827568320546),(1325,1769655),(1326,12147990675),(1327,28317776252627112143767528144755839051460142743556),(1328,132504104714409),(1329,16980590685),(1330,1148557009710989502),(1331,6198831174628346757150),(1332,855784546461016217),(1333,3416373),(1334,139104395829405),(1335,2793781),(1336,103065206019002957306298388),(1337,26598877040946585889177620),(1338,26598877081480082248466452),(1339,103065206253218178899132484),(1340,287233524912201908171026235412),(1341,38689205287875584846987293),(1342,855784546259771542),(1343,2596428234244067602451461721817108),(1344,17114661080),(1345,6641553030194527731764),(1346,725163659089330240),(1347,8892375584755768656008),(1348,725165861937872960),(1349,725165861937872926),(1350,127554691555464),(1351,16980344941),(1352,125906632220841),(1353,3383655),(1354,14093889002891899527230),(1355,9335137999664684245200),(1356,1148518522240155798),(1357,14905446625006743552034),(1358,2089176),(1359,9408852906269245431961),(1360,1540300898059345999),(1361,139104999973021),(1362,89464680070542517336350758),(1363,70730462455180858096132256),(1364,8560158544446727987336),(1365,9335137996364538290345),(1366,1544791853369966630),(1367,12282405012),(1368,1085473624411127944),(1369,106114684526745),(1370,1860038329056813078),(1371,972865490711134353),(1372,93696436785893249061896230),(1373,2793769),(1374,2531625),(1375,1139536064815734952),(1376,1724930340235698198),(1377,21269757464108379263739997547835686920),(1378,1148524020133937318),(1379,1724930340235698246),(1380,792320315454780923692997541919),(1381,1148557009711120606),(1382,2596462902913098066241086680350758),(1383,139648580722783),(1384,125906363785389),(1385,76473782543651420071764140),(1386,93091568025198314727579684),(1387,1135007172259405847),(1388,100617461989524),(1389,12618144956902229598278),(1390,11437260579666835972134),(1391,2056424),(1392,9408979023553700946079),(1393,16980566252),(1394,129662016957052695708631120),(1395,3514711),(1396,2810167),(1397,732891939054749636707565772838),(1398,732894659137843769623208861734),(1399,8633900483645847994530),(1400,100617461932165),(1401,11437553318590417379366),(1402,1531277205525930013),(1403,93093376058319117262143508),(1404,21270000853023623231395072899421601824),(1405,21270000853023623231395072899421569044),(1406,316951037030912844700194488352),(1407,232759326963668714167399137302),(1408,106114684543133),(1409,871548175221081539510446325777),(1410,887308094182588581),(1411,98966515687445),(1412,106115624067229),(1413,14647012050793696116740),(1414,38387674854289324141756436),(1415,12953444519),(1416,102767992528881949518528532),(1417,9076667379610442653856),(1418,869290946558419101),(1419,693273020434064477219409018897),(1420,12282405028),(1421,93696436785892698970439705),(1422,93694961046367352297668639),(1423,886458763938104515254779568166),(1424,14610298737421724516418),(1425,3023201),(1426,21269940112270350741253668589885849632),(1427,93392766444406249623814152),(1428,38386641647448567889256473),(1429,62870636590033324993511560),(1430,12282404997),(1431,819754092590473241),(1432,864791196093325337),(1433,11363446580124630417433),(1434,314470320990737138911151489058),(1435,84931761487178633566355488),(1436,1531332182986653716),(1437,93694038668630719277031449),(1438,864776896871931929),(1439,14093889002891697963059),(1440,2793753),(1441,15385107028362761183300),(1442,2810165),(1443,2433305),(1444,217903743633599948705191215126),(1445,15975132598552018321433),(1446,287229897654938536393492840468),(1447,16980443356),(1448,16980443229),(1449,864791195288018969),(1450,1400683261961371668),(1451,13023977846617617973310),(1452,21269432945554116374103402128552935444),(1453,21269432945554720837013209443140288532),(1454,16174735529),(1455,1531279404817907732),(1456,1148557009711120574),(1457,819740900598718518),(1458,14093889002892771967027),(1459,693273020434118520414937350149),(1460,1144006670839177256),(1461,63475173286816934754680979),(1462,123314603042287727034376258),(1463,864783493203697717),(1464,138548934877277),(1465,16510681241),(1466,139105000104165),(1467,1900697),(1468,2353026940507877405003854154858516),(1469,792320313167218020417991344145),(1470,1400667868462891030),(1471,16509567000),(1472,2596462902913799258717260348112944),(1473,2089185),(1474,98966247776308),(1475,37887561966790434609303714521077227668),(1476,2596309380212937400788363063328790),(1477,16510681313),(1478,16577372181),(1479,9334921795541790883988),(1480,1384601),(1481,115457138711697588155244575),(1482,15235195044),(1483,2576138397908092222693037859717142),(1484,1482915),(1485,631423777607526361175199858847),(1486,2015457),(1487,1843383),(1488,945894393560854487196217425982),(1489,89620802109591),(1490,8560158537849188262024),(1491,819740897712480277),(1492,139103590613173),(1493,77078356106902126760050848),(1494,9408893426018421047441),(1495,139100369068205),(1496,8560320682280187363476),(1497,14093889002893577429086),(1498,12953321535),(1499,314473646274691918979630874646),(1500,9335065932722111774748),(1501,819738699427684405),(1502,2810153),(1503,9408965512753745215647),(1504,576938091432193553381248516127),(1505,16510656728),(1506,16980336797),(1507,1148557008100057247),(1508,13577380161132121882672),(1509,1900769),(1510,108207125816601831556292704),(1512,16510623897),(1513,15100993689),(1514,99517748977817),(1515,7969808689242353901701),(1516,11437508280944943357974),(1517,9372026932528314458153),(1518,100066162565253),(1519,1744450650320982405170890815881220),(1520,15571099672),(1521,12617996333166656675871),(1522,9335097462319832539309),(1523,108505778278851482113851423),(1524,119308286689320),(1525,1148557005482770607),(1527,1612349146718314534),(1528,76473266007791356970631330),(1529,21269940112270350741253668587738234897),(1530,1080943079768596521),(1531,131957436039335),(1532,15089733919009159684102),(1533,8855121781692070961176),(1534,1148524020133961878),(1536,104465887043719),(1538,102762974748769977029107732),(1539,1013430876934242399),(1540,1080969466973855761),(1541,12953321521),(1542,1974497),(1543,123707138637876),(1544,12148162581),(1545,104465886920727),(1546,13134604260167631282212),(1547,38690312137562053356797984),(1548,7084274891259944075280),(1549,9076667379610442522774),(1550,11437260579666835718163),(1551,11437260579666835742739),(1552,12544308441011691651140),(1553,106390195064580722116984864),(1554,16979435613),(1555,17114833005),(1556,869299739899117598),(1557,1589834446310932500),(1558,316947712484917913868308840468),(1559,21269940112270350741253668588879085585),(1560,1013428677307007135),(1561,62871780364728738858016908),(1563,981897982156210240),(1564,62870636594536924620849285),(1565,11437535302542707580966),(1567,981897982155882520),(1568,1531345377126187028),(1572,1053966022494265479),(1573,14093889002893576904751),(1574,15237433991633413005337),(1575,16980517093),(1576,945879886487989134596308869167),(1577,11437553315291949621286),(1578,1639371844329504817),(1580,11437233557518913232918),(1581,1612345847780139015),(1583,84628054252205136379322373),(1584,118758531121192),(1585,1724945735277625394),(1586,626470506293155368230098034833),(1587,1139531664151838868),(1588,277331514832676015145776152610),(1589,1720445434923409502),(1590,14764982379),(1591,881448370657337264750505599044),(1593,8892375587506359509128),(1594,995401632333406357),(1595,2941239),(1596,972865490711117969),(1597,12544308438262710738963),(1598,732891939054749633958316810245),(1599,128452205509049651562856456),(1600,84930876002923001273417736),(1601,17281748935912820717339926705188536328),(1602,14094172730220193202270),(1603,972864940955279495),(1604,7121262964898364047376),(1605,14093889002892771704891),(1606,8154330174825319137437),(1607,140204713058477),(1609,122105418783587037975224354),(1610,14093889002892973293630),(1611,119860593524822),(1612,693273020434118519865450110998),(1613,15975159621799385546774),(1614,34894779011849069705544278768967055766617581781026),(1616,16980476131),(1617,1026921332502528168),(1620,1612344197237891113),(1621,50780751177563630084325416),(1622,12953452607),(1623,96768366002312),(1624,1499305),(1625,21269940117222110898395189689482346528),(1626,139102717911208),(1627,84930876002919152781393928),(1628,972865490711117959),(1629,122408425186410819356295234),(1630,17281748935912820717348933904443293704),(1631,12282404885),(1632,74355690216367074399404166),(1634,125731864331660682236395552),(1637,1085491220154351776),(1638,2015321),(1639,11843088949288446083094),(1640,15237289858851003482134),(1641,21269757464108379263771526593719304200),(1642,1135039056150536257),(1643,1135039060378656865),(1644,1499225),(1645,1612420065218306086),(1646,13245041498890371907606),(1647,9408965512754818834591),(1648,309054983652793200045744556647204850575296833337524258),(1649,9408979013654204031144),(1651,2941249),(1652,14093889002893241729086),(1653,140200685863071),(1654,140200685854873),(1655,12544308439912180023316),(1656,12655042965143426940990),(1657,871548476862200096563560718367),(1658,16510755045),(1659,2015461),(1660,130305081458861),(1661,1544795152307732550),(1662,8633945523489606967441),(1664,12617969311017995788313),(1666,1013431976714576025),(1668,693275741697858329887904022548),(1669,2015337),(1674,2015401),(1678,12987079838376353341469),(1680,15237582615368985927750),(1681,316941969902780279292264947734),(1682,316941969902780279293875576861),(1684,93091568025198314593337373),(1688,140204712960173),(1689,140204712927389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f2113c2270b59 0x2f3e09181250256 0x2efa5f6c3f50715 0x271441b4bff87fa) (w 0x2eca61ac70d1807 0x333c20f4c3d942a 0x1b62621c3db0676 0x187c52c4a4d949a)) (q (w 0x1542e285c3092e 0xf940948384988b 0x1acc2b786d2988f 0x4742b8851898af) (w 0x15bc2b98a5898bb 0x12442cf4c7180aa 0x15459a4c918b46 0x20f602a883c966b))) (q (q (w 0x1bc2501c0551405 0x15400446f180aa 0x1bd602a86f48013 0x2c2a381c0550e05) (w 0x15437f4b0b80aa 0x2a6e02a8a9a8dff 0x1daa3b8c0550ee1 0x154390476b80aa)) (q (w 0x1c8e02a87228e43 0x2f7a155c0550555 0x15464e4bdf80aa 0x296602a8a58993b) (w 0xf3a649c0551925 0x15408943cf80aa 0x11f602a847c8227 0x1e6a634c05518d1)))) (q (q (q (w 0x154192479b80aa 0x262602a8988864b 0x297a64fc05519c1 0x15441d4a5f80aa) (w 0x2fe602a8bf89077 0x162202ac0550ea1 0xf7c0e347518a6e 0x1f2c18384de838f)) (q (w 0x16823b6c76d14b2 0x196c31e877111f2 0xb5c30686ed0612 0x1f2e28f86ae8cb7) (w 0x14bc5dd4ca58c12 0x19ec57d86af0c2a 0x18243768b3f0dae 0x79c57d83a3006a))) (q (q (w 0x15b436b867b167e 0xd92653c3df0dda 0x330e1d281c71462 0x6ec0de80490e05) (w 0x39607a819701ca 0x1260dd80490379 0x65e5fc80f58302 0x11fc3a180e501d2)) (q (w 0x167c2d18c910966 0x1fdc3d1874b0c1a 0xe8c01a40e58f56 0x33264ff8914998f) (w 0x1d5c1394ccf8a3e 0x316c670c6ff0eaf 0x12c6704ce5818a 0x33940dd81bf018e))))) (q (q (q (q (w 0x31c0dd404b8bb2 0x8ec66740c7818a 0x1cfc32182aa999f 0x338630680490302) (w 0x339658586430ed5 0x18342b68ccf19c2 0x11fc3a18196999f 0x148407c8cce832f)) (q (w 0x2a5436b86b5004e 0x1d2c06386ed0db2 0xfe41ef856d03ce 0xd7c21087a301e6) (w 0x329c1ef86ed03ce 0x60409881ba818f 0x2c2c37a873d0e4e 0x3294663413187f2))) (q (q (w 0x2cfc0f380c715f2 0x1bb42b686d70cf6 0x12cc0cb40c787be 0x1d343f785a31922) (w 0x3e430687e5139a 0x12cc47c419781d2 0x1d2c3f7859f0b46 0xfe43068bf90262)) (q (w 0x4c607d80e901f2 0x6ee2d18c910ed9 0x316c2f2804d037d 0x140402584470bea) (w 0x1d0c3dc877311f2 0x2a4c02481810e7e 0x1fc43f7874d1446 0x18340f381bb0ff6)))) (q (q (q (w 0x1854440404985ae 0x4c432080488097 0x3a407c86810cf6 0x1b5c35a83f901f6) (w 0x15b436c81e7152a 0x6f2024c3df0dda 0x1d340c08307013e 0x1fec38d873d0ed6)) (q (w 0x12e402881bb1616 0x18340248adb0a32 0x3ec07480f905ae 0x1b5c35a83f9032e) (w 0x15b40f386d9152a 0x1bfa024c3df0dda 0x2a6c3a6874101ea 0x12432d83090ff6))) (q (q (w 0x79c07c80e901f6 0x1b5c35a8a950c1a 0xf7c36c82d707f2 0x39421186ed0ada) (w 0x2be41fc83970746 0x1b6459f81e71986 0x1b5c35a867b152a 0x329c1ef86ed0ada)) (q (w 0x288c2684049818e 0xd7c21087a501ca 0x1ad465380c70092 0x1b640f38a950dae) (w 0x126376856d07be 0x1361d280f315f5 0x245204fc0f31101 0xa92063c9850482)))))) (q (q (q (q (q (w 0x250a072c609011a 0x23423a84531396 0x168c26a852f0c12 0x14844a140f58ada) (w 0x21243ef8bbb01ea 0x331c1cb884d0fee 0x12442787ad0842 0x3d637681e707be)) (q (w 0x1eb42108609198d 0x79c1ef8049109e 0x12607a86150dda 0x1af41c882750569) (w 0x6ca07ac6890d26 0x3401d80370326 0x18dc2f681e2806f 0x1bc438841318b6a))) (q (q (w 0x207412080750327 0x1bfc3a9419786d2 0xa3401181bb8496 0x3cc34f8b33032e) (w 0x1aa435089508047 0x1d5413941978c2a 0x1a8456542738ed6 0xad62b986d8851b)) (q (w 0xb5e2b385211859 0xd7e2b085451859 0x3b4211c12313bd 0x266c37789b48967) (w 0x1bac37689968beb 0x5c41545f58bea 0x196e4ca801b0022 0x13b631484ed0ce5)))) (q (q (q (w 0x12c4388c70308fd 0xa422380c500a2 0x140428a85190b36 0x288c3ef87f70a0a) (w 0x1a6c4238849109a 0x154c61f471b8ace 0xd2c40f47278ab6 0x30fa017c36d005e)) (q (w 0x2d843aac537099a 0x28e44fe84a70446 0x323c448887b064e 0x1d5453242238d42) (w 0x28e44fe84a716c2 0xe0c34285e2864f 0xc9a3aac7651526 0x169c2ae43278d42))) (q (q (w 0x1aac29b8433191a 0x27f425386a11596 0xc9c4e082cd0592 0x169e51c889110f6) (w 0x1aac64689e30ab9 0x88c4fe84a70d72 0x34c451c82cd0592 0x1b74448887b1382)) (q (w 0xdd2111c3270b4e 0x148434d8a0501ba 0x88c2a8888b0ad2 0x22044fe85430252) (w 0x21dc51c82cd07ee 0x2704698888d07fa 0x2224448887b064e 0x1b2c35d855c8447))))) (q (q (q (q (w 0x9041b443278d8a 0x1b76043881e8b4f 0x1db61518031053d 0x6ea3dcc5230a31) (w 0x6ee1b28367004e 0x277a448c6f5147d 0x2c824cac1df023a 0x2bba4f1c5650ac2)) (q (w 0x1a8c1c5838f04ea 0x1a7c1e38d28947f 0x2be61d080b495df 0xcec1cd81230701) (w 0x5cc06581749777 0x330e1358adc994f 0x57a59dc26b1675 0x17f45e54ccf8e72))) (q (q (w 0xf84161870e9797 0x29ac19d8cc306ca 0x170c3ad8a93139e 0x16d4120875d138a) (w 0x119c1c7470f8bde 0x4bc2e14467871a 0x33863878294825f 0xd925b2cb6506cd)) (q (w 0x90419d829b157a 0x2c142e74cff8d3a 0x30c01a4d038ba2 0x3436030843e9a0f) (w 0x170a687c3d714b1 0xdb2688c2bf0586 0xf143b84d138696 0x28c420f4d17877e)))) (q (q (q (w 0x90434e8ce09463 0x280a670c5ef04d6 0x1eea68cc33d067e 0x1ca22cc4590e06) (w 0x4ac28d41938326 0x7e421247bb88ae 0x9ac1ce870a9a37 0x347e347836c8e17)) (q (w 0x349e33f867b1599 0x2962694ca030529 0xe7c2114d2b8c76 0x34be0ec8bee9a5b) (w 0x172428c4d3595d6 0x159c29281230b93 0x34e6224899e9a6f 0x1a0c5d94d3b8a0e))) (q (q (w 0x1fec3418b4a9a7b 0x2d2e293859f1426 0x172269fc61d1649 0xe7c69b45c98ace) (w 0x15b40f08c3c9a6f 0xde01b825e9a83 0x350e30f861d14b1 0x2eca6a2ca9310f1)) (q (w 0x1a741b24ac7958e 0xf6c6694d478482 0x3526192876a99a7 0x57a6a5c56f0a29) (w 0x17126a6c11701c6 0x11fa6a7c2430892 0x1dc45b64d518ae6 0x45c09087029aa7))))))) (q (q (q (q (q (q (w 0x355e26b8a589aab 0x1c0a6acc54914b1 0xf5454d4d5b80a6 0x15643654d5d87ba) (w 0x358634085e29abf 0x2f8a6b1c6371766 0x135c47c4be38ad2 0xb6417085e29acb)) (q (w 0xb8613486fe85b3 0x2bd20c5c1fb0315 0x8f454d4d679446 0x35ae2c18bc69ad3) (w 0x146a0cdc19b083d 0x35b66aa870308ae 0x140215acd5d0569 0x20ba637c44718de))) (q (q (w 0xaa630882a9068a 0xd164cf84550975 0x2c8225dc1f500e9 0x2458582a9068a) (w 0x153a154ca93139a 0x10fa1a2c7730fce 0x11c405f84cb0142 0x1fac30687108143)) (q (w 0x2592265c26b11ea 0x256449e88c11ad6 0x35be6aa88f88ee7 0x3026b8c053052d) (w 0x1b4a060c7c700f2 0x86c4644d738d62 0xc3414c4d758402 0xa5c39282989aef)))) (q (q (q (w 0x35e601287b08e4b 0x57c25b80250f65 0x12543dc8cef0a36 0x2a926bdc5050a0e) (w 0x35ac49d4d7d9406 0x249445e8939125e 0x36061e383629aff 0x35fa6c1c5df0db1)) (q (w 0x24cc08e8d551aa2 0xf1412283629aff 0x361e20d8b3e9b0b 0xf9a25dc0470975) (w 0x1ec3e4479f8f3e 0x18942fc86789b13 0x362e0838aae8bf3 0x363622a826714b1))) (q (q (w 0x363e45a8d8b12a1 0x225a1f3c26707cd 0x88e43f88950446 0xa1e6b182871929) (w 0x253a6c8c70311f1 0xe3a6c9c9b717fa 0x321634486b1190a 0x365601080270535)) (q (w 0x365e308860f105d 0x2e3a6c7cd8f112d 0xbec3b54b8f9732 0x8ec1e283629b33) (w 0x12e4359847e9b37 0x188225cc6d90dae 0x90441b83630586 0x36761fa842c8c43))))) (q (q (q (q (w 0x90419d823b13ad 0xf3415d82949b3f 0x168a1e6c3db06fa 0x35ac4654da18962) (w 0x368e4a38991134a 0x153c3f387b50895 0x85429547b5892a 0xfdc47184008fcf)) (q (w 0xbf43b54da58c32 0x126431142fd860a 0xc0e1818d988c47 0x36664c885591159) (w 0x34a61e283bf1a51 0xa5a5dccbb912b1 0x1dac18182d30326 0x280c14a83f91616))) (q (q (w 0x1adc41742d387f2 0x12543d846b78ed6 0x26c26d3c5050a0e 0xec44174da98afa) (w 0xdf420f43b186fe 0x36b65ba89369b57 0x25426d7cb751299 0x36ce49d8db1955e)) (q (w 0x1f9a6dac6bb1361 0x11c6b847e78ab2 0x13c02182969ae3 0x20626b8cd710a36) (w 0x125c33548199616 0x29926dbcb6d08fe 0x20ba352c6a507ee 0x2f1c460435786ae)))) (q (q (q (w 0x19c14c4db9927a 0x8ec1e583629b77 0x36f619e82d28797 0x179a6a8c56f1aa1) (w 0x4f43e445e784d6 0x249435289269b7f 0x1a442e74dc19276 0x1b46368882e9b87)) (q (w 0x1b4460ec1251839 0x9414b46d18686 0x37163f587030056 0x270212ec62f04b9) (w 0x186455349c18c32 0x27d630c89f4954f 0x2eaa319c6190c65 0x18643ff4bab8c32))) (q (q (w 0x18c630c86308fff 0x210a200c6190801 0x18645cd48438c32 0x4630c80109737) (w 0x239a47ec61911f9 0x18645d648e78c32 0x260630c8980975b 0x6a00bc619002d)) (q (w 0x1864632401b8c32 0x25a630c896898cb 0xc6218dc6190635 0x186467e43198c32) (w 0x291630c8a4499fb 0x2fc2624c6191891 0x18644814bf18c32 0x28fe30c8a3e9207)))))) (q (q (q (q (q (w 0xc0a07ac61901e9 0x2c2c0c9828918a6 0xd041d8430387f2 0xb06160824c8763) (w 0x18661fc80c51121 0x1f22160c2c10529 0x8844554c53826a 0x444184dc78426)) (q (w 0x372e0a0838a9b93 0x23f26e6c3d71535 0x30c461b4dcf9732 0x37462a885550412) (w 0x374e008801b1029 0x6c3e44c499892 0x35a637f8d689bab 0x375e27584e11361))) (q (q (w 0x37664b082011161 0x3064105820110a5 0x376e31a86769833 0x35d4455820f1131) (w 0x6c00b8dc89aeb 0x2a0c07c8dc69b93 0x30a458488be9b8f 0x27d452284289613)) (q (w 0x22d412783490402 0x374076837506de 0x20a433144299212 0x4400d87c29bbb) (w 0x28f61038a3c8f87 0x260454886bd15a5 0xb7c1898baf148a 0x337c5cd4ad38866)))) (q (q (q (w 0x37862da85c29bbf 0x22f204fc09f1249 0x146a6f1c87701e6 0x18045d84047808e) (w 0x356c28d4bb184aa 0xf640948b1d183a 0x375228dc57908fe 0x107a2bcc011002e)) (q (w 0x6ee1b281bb0572 0x356e1df83c51535 0x375644580f3125d 0x379611a823106e1) (w 0x16ba6f3c5b50b89 0x18bc3624de989ea 0x224c07989369bd7 0x21d407c887e9bdb))) (q (q (w 0x3cc4464def960e 0x8144294df19262 0x84442a4df383fa 0x22e26f9cdf31132) (w 0x227a007c019001e 0x181c151401994ce 0x2e8c1c8432f865e 0x4144154a678466)) (q (w 0xc8c4d64ba381fe 0x47464c4323862e 0x28f40fe88c09933 0x24c0c389ac9beb) (w 0x22fa0d8c1b50362 0x35ac45d4df7841e 0x243a6b5c921121a 0x1a96490890d0d4a))))) (q (q (q (q (w 0x26b26fcc2551631 0x220a1ffc40507fe 0x2ff451a4dfb8446 0x37f607d8618946b) (w 0x24e2504c3391411 0x13342c44d939b26 0x30da2c4ca6516c2 0x18a43624dff8aa6)) (q (w 0x16142c38c369c03 0x227c6c5890a9c07 0x2540da4e05921a 0x2e9e5d38880836b) (w 0x28d608883471469 0x8d41198a9911bd 0x40c085881e9533 0x1f4238410b90ea))) (q (q (w 0x36fe6df894e903f 0xd92703c02b1b4d 0x1f0a704c3c5048a 0x382e4f587c3802e) (w 0x26b26e9c0171ba5 0x11243884e0d87da 0x3554258847e9c1f 0x3c42d18c231922)) (q (w 0x53621c8567029a 0x358a258cd39128d 0x37dc4a24e1186fa 0x372e13c8dca9bef) (w 0x2de62a1861b16f1 0x2a443008a450549 0xc7c4fa4a4584aa 0xfce1f98e0c9c27)))) (q (q (q (w 0x383609f81411055 0x385607180f10e05 0x31ba53ec40514f9 0x385e4e28a230b6a) (w 0x11545d986b30689 0x15f42c08dc89c33 0x312e625841e9c37 0x370a70ec63f0cc5)) (q (w 0xb1c2fd8e1f8c4a 0x8cc5f6800e9c43 0x15f461f400f802a 0xac2dd87b0802b) (w 0x2fb62838369092a 0x2b661188ad911b5 0x2e2a711c5ff0c29 0x14a44ff4e258c12))) (q (q (w 0x38a62ff8a469c4f 0x19a2715c44508e1 0x137465946699646 0x22d407688969647) (w 0x22ac076888a9c5b 0x14640a685149c5f 0x65a0a6cae70fee 0x3b443b4e318c12)) (q (w 0xcac2194e339132 0x38de24a83449c6b 0x30ae68e854b1855 0x24e251bc609146d) (w 0x358a71cc54313fa 0x1f845738801109a 0x25d629789749c77 0x275271eca011709)))))))) (q (q (q (q (q (q (q (w 0x22c1974e3f84a2 0x26b435f8402865f 0x141c5a089d88807 0x2d065568d008d7f) (w 0x39062b481e7099d 0x390213bc2770545 0x111c1a24e438252 0x271463784b89c8b)) (q (w 0x1fc434087031446 0x1c6c57e86d701ee 0x30ac68e8c170ace 0x391e0f9854b07b6) (w 0x288c39b8ae71af5 0x1742724c7870f1a 0x26b2725c6250bf6 0x27544d64e4d8c5e))) (q (q (w 0x2b4e1108ad293ab 0xb9c5488b9513a9 0x18044eac2a1054a 0x2052300c255011a) (w 0x18144a64a91826a 0x393e30286ae972b 0x26e423f87bb0e05 0x21c442188d09ca3)) (q (w 0x238647088ca9ca7 0x291c4db4e5592b6 0x396658589e29caf 0x9fa72dc45108ed) (w 0xdc4173803d00c6 0x23430480e50542 0x18e0bb868f0a5e 0x126c24084bf1cb5)))) (q (q (q (w 0x12fe4bc8bd081cb 0x396e46c84fb1471 0x20b634d882d0b89 0x275612a8a8d13a9) (w 0x152c40088851161 0x397656d8afd0fc2 0xe0248ec69b1239 0x12ec6804e5f8f0e)) (q (w 0x1cdc573815d02be 0x1f9225dc39f0246 0x7ac35f4ccf999e 0x2a8a730c0ed073e) (w 0x1b443814935926a 0x1cbc22b847f139e 0x27745a685330ae6 0xe7c0f5842313b2))) (q (q (w 0x273428d46d18246 0x1cbc22a8547139e 0x276421189dd169a 0x146e091839f03d6) (w 0x1f8a731c9fd1349 0x322a732c45704e2 0x1a0c36a4c6398c6 0x2252733c9e90702)) (q (w 0x13fc38d4e699722 0x27143bb85c50d66 0xce44498c95108e 0xdd41b7819f0472) (w 0x159c34d80dd1486 0x207a735c3db0b6a 0x42c22dc45b09c6 0x2f145218451187e))))) (q (q (q (q (w 0x26fc304819f14da 0x494728481f90ea 0x141c28c85450892 0x288c70b87df0a0a) (w 0x224c64a88471092 0xf6c7358c2b103e 0x39ae2b3888d0d36 0xb7c2a181d51859)) (q (w 0x290c4bc86c701ba 0x39ac44186a90d12 0x223434d86090ace 0x39b652388969cd7) (w 0x22044458e691cd6 0x18245c88cb10006 0x93c4d64e6b9c4e 0xd261b783750692))) (q (q (w 0x1c0c25d878d183d 0x17244cc4e6f873e 0x9da738c123073e 0xd2c18987c900fa) (w 0x22cc1b789bf0692 0x9de06e80ed1bca 0x2ac4319826319b5 0xc4e4d18609065a)) (q (w 0x98c62282390541 0x18dc28b8d6308aa 0x32541f183e10b6a 0x1f455483131366) (w 0x22cc4df8a5d0f92 0x9dc502854b0a8a 0x21344d189630d36 0x1f8457389c51002)))) (q (q (q (w 0x26642b387b90fba 0xc4a781231ce2 0x39ac71386091962 0x39c64e68e5099b7) (w 0x35b422b82711559 0x39ce0f084ce955b 0x25942148acf11a6 0x182466d8e568853)) (q (w 0x1e1c70b847e99b7 0xce402083811c2a 0xdbc41585730ade 0x1a6c4df8a5d13da) (w 0x38bc091839f07b6 0x37400189451322 0x1bfc3ab8d629ceb 0xb440cf8041129a))) (q (q (w 0x29741a48a43102a 0xc1408ba7137e 0x17221a4c0dd1bca 0x20441a48123073e) (w 0x39d42b3814d109a 0x24721a4c0e301e2 0x1b4224cc4470932 0x12641a28e610892)) (q (w 0x1d5e4c8869b0b6a 0x340434185df0da9 0x27344f483850702 0x14143ec87cf0eca) (w 0x27b42b9856f0eae 0x48c1cf83db0d36 0x1d5e00189451322 0x11c43ac845305b9)))))) (q (q (q (q (q (w 0x37c22284d511f2 0x20043f785070b46 0x1f743f089cd1446 0x1da46ae8c9e85bb) (w 0x29e448e87cf048e 0x267c3ba84490a0e 0x159c2a482dd1542 0x16d40fc869b06be)) (q (w 0x10403e8c2d048f 0x228c4df8a5d102a 0xa044a3869b1856 0x7e42b386090006) (w 0x1d5c2b381f91a5a 0x3742f442dd8692 0xf4c0bf43498c12 0x2c2c73783430df6))) (q (q (w 0x26fc52e87e90082 0x22d44f187430e2e 0x152c2a4844911f2 0xd7c2b485650e5e) (w 0x108c6848b4d0d7e 0x48c1cf81f90692 0x26944a8899b0d36 0x291c001828105ba)) (q (w 0x3745bc40418c12 0x1b1436382dd8472 0x1a2468f8a430b6a 0x17a64c8869b0d52) (w 0xb7c2a181d505ad 0x1aa434489790d8e 0xb5e4a3893d0d36 0x124c34d81f71ca9)))) (q (q (q (w 0x1f745118505099e 0x2d443dc89cd0fde 0x159c1a482d70246 0x27d421542d78c12) (w 0xcb41278acf0693 0x25e468f8429140a 0x48c5a786a90a86 0x254448489650d36)) (q (w 0x1042f482d7134a 0x389c7358cdb148e 0x1063048b911962 0xb5e12a8d1f1c49) (w 0x10a631d826f0bc5 0x395a37dc08b10e1 0x253c091839f0b92 0xb5c30488951332))) (q (q (w 0x297403e87c88e87 0x258c4598a45137e 0x1bea3abc54b120a 0x258c2678a4503ee) (w 0x395c0918567120a 0x22544cc8757129e 0x2e4465882d70e86 0xba16bc0410c12)) (q (w 0x344c415402f84aa 0x215c21e46fb84aa 0x228a3a1cde51762 0x22d23abc8150206) (w 0xe7c2e487e90206 0x2052081c7570246 0x297400e47579a26 0x1d660f681f710a6))))) (q (q (q (q (w 0x133c2b38d130fd1 0x2d443ab81230eb2 0x22c713802f0df6 0x2754523807d010e) (w 0x1824020825505ae 0x222a16bcb911962 0x148c29087579c4e 0xb5e5c882d716a3)) (q (w 0x2ab253bca770a01 0xff42844aad8b6a 0x15a473943fd917a 0x2de616b89388a13) (w 0x336e16b8b9110fd 0x244e34d89130a01 0x7dc493884310b5 0x142426788bd03f2))) (q (q (w 0x236c0cf868914c6 0x1722689c1230ace 0x249409189271662 0x11fc70a8a049663) (w 0x315c22a845714c6 0x221c3448e17110a 0x213468989370d52 0x1f743f08ae71002)) (q (w 0x291c49d85670f72 0xc498869b0c12 0x48c713892f16f2 0x32c416b892519b6) (w 0x34b63298dac9a27 0x166c5028e1516d9 0x315c33d827114c6 0x24dc4438bb31ac6)))) (q (q (q (w 0x1fbc42686891a5a 0x273457386a91002 0x24ec2b387b90fc2 0x48c68985ff148e) (w 0x2de4713892f19b6 0x32c416b89250006 0xb5e14082d71c7a 0x39bc029878d0709)) (q (w 0x1c5c0f581ef0976 0x112427f847f068a 0x14e0918523088e 0x109225dc0250a0d) (w 0x156427c4b7985fe 0x20044268ba089f3 0x190428a87e115ce 0x393a320c4550ae6))) (q (q (w 0x389c4a24ba18a5a 0x65a689ccb119b7 0x65e37786ed172a 0x1a6c45f811d1409) (w 0x93c4a3888113ea 0x150c5ba80dd02d2 0x10ac3448a431a3e 0x393c0cf82df169e)) (q (w 0x159c4a68605065a 0x24f446f85210dd2 0x32c4718894f032e 0x26620b4c2d71a26) (w 0x182472b41979c4e 0x34b62978e4e972b 0x290c68f82dd0d89 0xb7634d86890d8e))))))) (q (q (q (q (q (q (w 0xb72029c56f00a5 0x95472542dd8b6a 0x3956713899a9c7b 0x111c28d4e6b948e) (w 0x148c54e88968a37 0x18245234e6f8a3e 0x39d612a8d1e9ce7 0x389c30486a90bd2)) (q (w 0x65e0cb8b9116a2 0x39aa2f4ca471335 0x2aa41894e6b8c12 0x28142cc815b00ce) (w 0x9dc29089a30d36 0x258c37489b30c0a 0x20043f287390dda 0x9de2b387b90fc2))) (q (q (w 0x9542e984651489 0x2e4444a812304ee 0x181435486af0d16 0x1ba44d9890512c6) (w 0x65c0b482d70dda 0x26dc350819e84ef 0x9de13b8b948627 0x89421f808b18e5)) (q (w 0x101c2ae89f50912 0x6ac253862b11ee 0x1b145cc8a4316ea 0x2d3c34484330856) (w 0x18140cf8907065a 0x31ce73a89789553 0x2e4455486090d52 0x269273bc5910dda)))) (q (q (q (w 0x1a2c29082dd1c7a 0x18243548a4718e6 0xb5c0cb82771cee 0x157c2b483fc832f) (w 0xb760cb893884ef 0x24ec3768e27125d 0x65c16b8605148e 0x9fe587827e87fb)) (q (w 0x8e414f82a500ae 0x2714362861b0b86 0x21fc09187b90fba 0x389c49785670a5e) (w 0x2494498869b0b6a 0x1aa4344832d16ba 0x249c523893b1c9e 0x65c30282dd07fa))) (q (q (w 0x19e423185ce98e7 0x1a2c63986251cef 0x249c19686a91c9e 0x65c16e860507fa) (w 0x1ba4739893a85bb 0xff649b8e27125e 0x31ce2a885551b91 0x1b14216862f13e9)) (q (w 0x65c16e83fc9cf3 0xd6c2e242dd85ae 0x288c4e287770a0e 0x92453a435b8d3e) (w 0x20ec1ee8c4a87fb 0x1c341b18d850492 0x23743d288470fb2 0x3872124c69f0a0e))))) (q (q (q (q (w 0x4e462945c585fe 0x29e41ab87ce9077 0x145a1abc69f0a0e 0x6ea53ac57308aa) (w 0x35ea0ddc7ad0e1a 0x1e044e687370fae 0x314e3278c4b8ef2 0x314a51fc3ff147d)) (q (w 0x1a2c2e94c538246 0x39ee12b844f1af7 0x30ba548c1391521 0x3e46154e7d83f6) (w 0x29bc5774e7f8d3e 0x29be19d839715ea 0x1cbc51189cd1a75 0x91c03381630e62))) (q (q (w 0x1a7c1af82810a92 0xe942b389df0242 0x30b40fc82dd01e6 0x29ac6c28a58848f) (w 0xd9a69dc3d307ae 0x5043e44e819896 0x18f452c4e83827e 0x7dc26e85a49d0b)) (q (w 0x200442682869d0f 0x2892744c7e115ce 0x289657a854b03da 0x2812278c69f09e1) (w 0x7c453d4e8b8222 0x332e2948cca94f7 0x1c1a746c1df02b9 0x314a747c7870a86)))) (q (q (q (w 0xed2629c0f30d3e 0xf644e943b58b06 0x2a044db4e9183be 0x1a7c2b382469d27) (w 0x91e0fc82dd01e6 0x34ea74ac5691329 0x1cc422384b70ac2 0x1afc4ee842313a6)) (q (w 0x32c44a781230946 0xe94079897b0d3e 0x258c73481f905ba 0x356269dce271332) (w 0x15841e283bf07ae 0x314c4e98b4d096e 0x253c09189dd0846 0x7e469d89a31c46))) (q (q (w 0x258c73480f3074a 0x1a7c713899912f6 0x44428c4d3b85ba 0x34140c489cd0abe) (w 0x17042a180dd0ffa 0x6262da8a77123a 0x128c2e0c1d50865 0xcec34f882f0e5e)) (q (w 0x35665c8888c9a0b 0x27ec6ac85ff0d5d 0x3a6671389909d2f 0x277c0fb81e11ca5) (w 0x3cc48281230736 0x3a6e658894e9ca7 0x389c4cc85671ca6 0x2e5469d82dd1cd2)))))) (q (q (q (q (q (w 0x115c22a8710972b 0x2e542918e688e23 0x12d41718c9c972b 0x1d3442681bf0db2) (w 0x146424887e515ce 0x305c2b384c71c82 0x3112248c3df03ce 0x1ad42148a9b048a)) (q (w 0x27143bb88010eea 0x1f743f085490a8a 0x1a7c28c8a0514ea 0x18dc2da833b0ace) (w 0x20743598e50896b 0x1c3470b87770fbe 0x213c423884906f6 0x159c34f8c950262))) (q (q (w 0x12d409285b50676 0x369c0158506896b 0x1a7c5358a2306d2 0x29d65748518898f) (w 0x1092574c569107e 0x1c42622c1fb0622 0x350c48e84470892 0x4a4574491d8b6a)) (q (w 0x42a487b295d3 0x288c26385070a0a 0x1cec3a74d3b8d3e 0xefc125854502fe) (w 0x4092871f078a 0x131c1b383690a0a 0xcec34f8a6b1446 0x1412125ca6f072e)))) (q (q (q (w 0x288c57785071c8a 0x383a39dc69f14d6 0xac3da474f888e 0x2bbc1b485070a0a) (w 0xe043c38a6b1446 0x211a015c33b0d3e 0x190464a847f0452 0x11241fe42298b6a)) (q (w 0xc8418a89ac87fb 0x1f3c2ef8d20862b 0x1a7c38d85010db2 0x177c32088f88bbf) (w 0x4ac5fc83db15e6 0x12e22efc2dd0b92 0x213c28089cb0a92 0x1e343b28a2315ce))) (q (q (w 0xf0c610471b8f0e 0x1a7c38d85df152a 0x17240958bf907b6 0x190423f43c385ba) (w 0x1c6e42085188bbf 0x21060fd8a2f1889 0x38242da826f0d6d 0x1f3c3b2870d06fe)) (q (w 0x21021bfc33b0fb2 0x360c4e546b789ba 0x1d9457989cd13d2 0x1a7c28387d90f9e) (w 0xdfc282484187b6 0x28be5b685a286ff 0xf1420d877106be 0xd5c1244c218d3e))))) (q (q (q (q (w 0xcfc3a786850d06 0x1dac30e85c49a43 0x20743818b0b08fe 0x1f641e283bf0e1a) (w 0x1d3c34f850709e2 0x1f74023815e8b8b 0x1412023c1210e62 0x35723a7c5071c6e)) (q (w 0x292c72c4e098dfe 0x14142248d6e9c1f 0xbfc3354e418a0e 0x18f43df82b48cd7) (w 0x171215ace370a9e 0x153e690873b104a 0x36145f68d5d0f21 0x141c22486ff0a0a))) (q (q (w 0xf145b245c58d3e 0x125471b82b50c7a 0x7ac511884d0a0e 0x277c62587dd15ce) (w 0x3cc34f87b9140a 0x35bc2cf42b5874a 0x288c38687f1103a 0x3cc34f8e410fb2)) (q (w 0x272a3c8c1f9074a 0x19ac54d47bf9b42 0x141c37f83bf0b7e 0x361440e83671666) (w 0x1fd43868a231052 0x135c2d187fb0fe2 0xe94079869f0f22 0x16fe090811703f2)))) (q (q (q (w 0x19ae09081171af1 0x15bc1ed873b1cbd 0x1e461cb833b0ae6 0x2d9613884571691) (w 0x96e19d839704b5 0x124602483c50921 0x2c0a5f6c6ef185d 0x1d2c0de41e583ca)) (q (w 0x2b920c0c1810f46 0x2a540fd884d08f6 0x111c27f85df182e 0x1f341ed86ed0786) (w 0x211a0dec2dd17f2 0x8a664a82291c2e 0x12d20dac55b0369 0x33ec4dc43c387b6))) (q (q (w 0x151447c87110c72 0xf4c6e6447b8a92 0x15bc1ed802a8bbf 0x1bac64a402b872e) (w 0xc8c0e1474b87be 0x70e2fd862504f6 0x2a542cd84db193d 0x30be2bb899495cb)) (q (w 0x6840588d5d0839 0x1c343a481631b0a 0x1f6437f87ad0e72 0x3cc34f8505011e) (w 0x23e0f583c7074a 0x18f426b8a150da5 0xd7c2df86831a42 0x277c090869f0dda))))))))) (q (q (q (q (q (q (q (q (w 0x3cc1d281f90ace 0x237470383628163 0x1b0a0d0ca6b1446 0x1d26316844d1b86) (w 0x38da0d0c69f0341 0x1c343274a15896e 0x1ee438d841b0fca 0xcec1d280f30846)) (q (w 0x1dec2514cfb8246 0xcec1d281eb15de 0x1dc41e2864e9a43 0x23e41e983d714d6) (w 0x15944e98b4d0e62 0x2d326b7c1f91a12 0xa926bcc54b03da 0x38dc4be4dc38116))) (q (q (w 0x25f60ae8b4d0e62 0x48c015c7910055 0x329c09c87e88f23 0x14bc046874712ea) (w 0x7ec581497583fa 0x137418886691b9b 0x12d426388469c0f 0xf6c1cb833b192a)) (q (w 0xefc4a08a9a9c6f 0x213c0dd8765078a 0x3082722cc950452 0x13e443b4e5387ba) (w 0x16ba72ccdd510ea 0x2e4472c4e5f8a5a 0x157c2b3857713f6 0x3e40798b9506a6)))) (q (q (q (w 0x389c6ea4e5985ba 0x3a7616e83531722 0x3a7e0e1872714a5 0x172409581bd1ab2) (w 0x21d45ae8881072e 0x2e545c8887b1126 0xb7407983f901f2 0x39120dece9d1cb2)) (q (w 0x17240958bf90dfe 0x220419d839707b6 0x6f45c886090c2a 0xfe472c8e9d0dda) (w 0xa0407980e901f6 0x294a0dec2dd0d3e 0x2d744bb4e458a86 0x27ec7274e598006))) (q (q (w 0x265a74ecb911126 0x336c5ae86a31c4a 0x38943c88cfa9c4b 0x39640de82dd1d3a) (w 0x38965c888808f23 0x2d7435181771125 0x240c7254e9d9c4a 0xb1c71086910d76)) (q (w 0x91c4a381c30e92 0x39643028b5d11be 0x3a740fc8c2d0a86 0x1e442b386ed172a) (w 0x91e16e869f037a 0x91e1238cb11299 0x111c47c837f08fd 0xff442087031616))))) (q (q (q (q (w 0xf6c37685670d3e 0xe5c2e481250256 0x2bcc6c1851486ff 0x92c3c387dd108e) (w 0x6f4140864106fe 0xf6c37685671cb2 0x1724095833b15d2 0x91c16e83970f22)) (q (w 0x1b94397815c848f 0x13c2372c12108ae 0xf743418273078a 0x358c64a8bb307aa) (w 0x141c3e78a9313d2 0x38923c8c6eb0d3e 0x27a469e4d839962 0x58c398872f098e))) (q (q (w 0x1e4421b80b10cd6 0x30b408b81210a92 0x360c1d281f913be 0x1a7c1408d130ace) (w 0x91c37581bd05ba 0x4942a78e968f23 0x15bc01581230256 0x91c37581bd0ae6)) (q (w 0xddc00182dd072e 0x1acc39d4d3d8f22 0x1c3451184c70b8a 0x3254320884f108e) (w 0x34f438d812b024a 0xcec12386eb037a 0xc1ed82dd072e 0x38da2e2c79106ee)))) (q (q (q (w 0x159c2e4812b024a 0xddc1cb80030b8a 0x6f412386eb0f22 0x1ac4489424785ba) (w 0xd6e51189c506b6 0x17164c884a91119 0x2d3239dc11d1d19 0x161c6e9479194c6)) (q (w 0x91c7184d3d8b0a 0x38de07c88b49c43 0x2dfa72ccb91112d 0x39625bfce590d42) (w 0x298c2824e59848e 0x3a5e2c38b9a9d1b 0x1b1c36287270c56 0x337e43d86b919be))) (q (q (w 0xbd404581ff016d 0x161c73e8acb10a2 0x1c9c30d82c9059e 0x1b1c3628e5b0a86) (w 0x337c44986ef0d72 0x6140d64cdf8d42 0x18bc74b41ad86a2 0x1ae436386c50e4e)) (q (w 0x1c9c3a4435190f6 0x21142c28587187e 0xd4635083510816 0x21d443b860919be) (w 0x29bc5748e591722 0xcec1238b9516fe 0x2dfe16e8e21072e 0x33ec2af852909f1)))))) (q (q (q (q (q (w 0x3a444698d21116a 0x1a7c6b74cdf8246 0x3cc1bb8003072e 0x266a6b7c12319f6) (w 0x340266fcd6f19be 0x141c2828cef142a 0x1e1c3c68a2315ce 0x1a8453283d11776)) (q (w 0x34842af8d6f19be 0xc5bf80f319f6 0x1a7c1238e2106ee 0x37fa123cb9505ba) (w 0x392c4804a158ab6 0x2b045c94b7f8462 0x10b25cac5670252 0x21dc1008cef93ea))) (q (q (w 0x224c31b86e9172a 0x2dd26ffc87b16ea 0x384436c4e218d12 0x388444986370dd2) (w 0x28143e78a9313d2 0x21d46f7854b15ea 0x1a7c1a98e3f1bfe 0x38462b3868b0d12)) (q (w 0xa7a72cc5c11859 0x178c131837b15ee 0x1a7c1968e590d9e 0x10a448e437b8676) (w 0x1acc35a837b1126 0x4943868a93105e 0x28143ec87cf08aa 0x37bc2a58af51066)))) (q (q (q (w 0xfe434f835310ea 0x16d42b382dd0676 0x11c403e86dc86f7 0x68c0d585b701b6) (w 0x10cc33b814505e6 0xcb42718b010856 0x2e54580887681b7 0x13ec31b86e9063e)) (q (w 0x29dc22280db1126 0x150c393855b0c36 0x16d41bd86c70d8a 0x1a343478e111ab2) (w 0x291c35488970d12 0x1a7c5c888830c12 0x5166c1837705ba 0x5160a289fb13fd))) (q (q (w 0x19c11c86090541 0xe0c0af89bd04c6 0x1f943b287390e1a 0x48c19d80f30a32) (w 0x39cc45a41a38736 0xc7e709842c8543 0x2b3c1bdc2011602 0x2592367ce731212)) (q (w 0x159c15086cf1ce6 0x48c1cd8d790346 0xd22367c0f30d3e 0x253445f8aab065a) (w 0x167430a84d511be 0x1ba408e87f10c12 0x28940f68a051446 0x3cc34f854b15ea))))) (q (q (q (q (w 0x32c445143498ace 0x247665888be8dbb 0x24741bd800f11bd 0x3452007c111023a) (w 0x28142a186c70d12 0x1a7c1a486dd001e 0x24f2007c56701e6 0x3e367800f1962)) (q (w 0x35ca1a4c6cf1c62 0x26f415f86c7166a 0x2b9c386884d0c9e 0x150c2a285490fca) (w 0x281428c859907c2 0x1a7c2b384230e36 0x281236ec33b01e6 0x3cc34f891d94c6))) (q (q (w 0x2eec2c98b549557 0x157c37183d113a6 0x1a7c35c86a11556 0x210c4334af781e6) (w 0x3cc34f8b4d03d2 0x22ac53188f30736 0x2d562bb81231192 0xc7e107831f0865)) (q (w 0x23cc464837b16a9 0x1abc35486890a52 0xb745aac6090aee 0x384471389589c23) (w 0xb740a281a30692 0xb740a283491cd6 0x32c665889448347 0x5141a481a31a25)))) (q (q (q (w 0x754618414585ba 0x15542a88b4d186e 0x3a3c36341a38a86 0x2ed425a4d139776) (w 0x1ba45ca88bb040e 0x21465544b58c6e 0x3740ba816f1972 0x2e5445d8207096a)) (q (w 0x247c48c86370dd2 0x14bc35786030bfa 0x195225ac3f910fa 0xda43bc8cab9526) (w 0xcec34f82410e1e 0x8fc6cf4e118732 0x10ac17b82951b3f 0x1d7466183d107c2))) (q (q (w 0x49409584c70f0e 0x38441cc826b0676 0x195463b83029c27 0x904670870f052e) (w 0x1c3e1cc826b0676 0x37bc2978a3d02dd 0x37ac6ff4a3d81ba 0x223451386a90d12)) (q (w 0xa643c28cc298ef 0xbdc216806707a2 0x31dc559821302d6 0x3e407d870f147a) (w 0x4a40958e1301ba 0xe6457f8111024a 0xfe42b384b504d6 0x12d619d869f06a6))))))) (q (q (q (q (q (q (w 0x29646a184470311 0x1acc35a8d1108aa 0x1f041b388850852 0x1f543868a93105e) (w 0x3e428287d90f9e 0x150c2ac85b5113e 0x2f2c48f86c71232 0xd443e8917181a)) (q (w 0x1a2419d869f07f2 0x62625a89fb0d56 0xf8415c823f13ad 0x19c6618299052e) (w 0x131c0b987870eba 0x494094812b141e 0xe64135833b0222 0x12543d942b99c22))) (q (q (w 0x131c28285070002 0x1e1c22a856f1446 0x2d941c18b4915fe 0xfe47088a270572) (w 0x9ac4fd833b0d3e 0x4ac5b242b98732 0x1d8460582988f67 0x44403383830f16)) (q (w 0x289c6e3816f02ea 0x3ec07487b30e1e 0x9ac1cc82b901ba 0x12d44fd86af0312) (w 0xcec34f8353028a 0xae673c88ba8313 0x12d621682e91301 0xd92507ca710a09)))) (q (q (q (w 0x330c1f08d9f079a 0xcec3b2875f0e1a 0xc0c3eb84ba879b 0xda414a82970f02) (w 0x1d7466183e11b3e 0x1a7c1fc84c70f0e 0xc0e708826b0676 0x1f1c34a868f16d5)) (q (w 0x17f403d80850d4e 0x14bc4ad844502da 0x2a8447c870f0a02 0x23046fa87d90fca) (w 0x2bfc0888129079a 0x220c34f83530ace 0x22945fc80dd04d6 0x3ec378879301f2))) (q (q (w 0x243c1cc87b307f2 0x30da34ac0e90676 0x4a4460857d09d6 0x89c2d8855f15fe) (w 0x2ee4544852d0b5a 0x3e4452869512b2 0x220c135833b0732 0x1a560a28189121e)) (q (w 0x159c57f81250605 0x9ac19d83990f66 0x141c0cc87b48de3 0x288c38f83670a0a) (w 0x2bfc3c3856f14d6 0x1a7c00081250fd6 0x384437883030676 0xe643d9826b0d2a))))) (q (q (q (q (w 0x51419d8189121e 0x66635987108313 0x145c3ee8e170eee 0x284a34ac5b50a32) (w 0x20b40dc84470332 0x37f45fc88f90452 0x3a2456d8aa108ae 0x1a7c1fc86950222)) (q (w 0x16d42b380e901f6 0xb4a0ccc6e90c6e 0x271460a861f06aa 0x213c42384570ebe) (w 0x1a0c19e8bb3158e 0x224c12086e90332 0x1a7c2b38603144e 0x66607480fb1102))) (q (q (w 0x15640dcc4b50865 0x6646ea821b8436 0x1aa443d83531bde 0xa1a0ccc8810d46) (w 0x2a4c4f485190222 0x1c445634287939a 0x30521aac683067e 0x1ff42828543151e)) (q (w 0x90437482870f9e 0x159c3018a271126 0x27ec35186a90d3e 0x220435186ab0332) (w 0x134c00d419990fa 0x154c2ad864d0b16 0x11ac04488150156 0x12ac1748a9108c2)))) (q (q (q (w 0x143a381751972 0x84c2978603085a 0x24fc5bb88a31566 0x16443668b770bfa) (w 0x11866d789468157 0x12d64a385f71299 0x5140c480ab0331 0x228a2c5c0f901ba)) (q (w 0x1a2435189451546 0x3e42c581c10c9b 0x162e0a281890332 0x26040b985431d15) (w 0x14bc40a82e900f6 0x84c08280ff085a 0x24fc46f88a31566 0x3632055c5670156))) (q (q (w 0x315c36986958d6a 0x187c31b86e91ac6 0x180c2e18447129a 0x1a7c486824111fe) (w 0x1f0449f85b50ace 0x1f3c3ea8a9313d2 0x5140558af51066 0x1bda055cb770d3e)) (q (w 0xfe45bb80ab127e 0x162c0a281890332 0x1b144e184fa8157 0x30342fe89eb0b17) (w 0x1a2435189450442 0x2ac4fd8b770d56 0x2ae0c481450332 0x2ac441893f1279)))))) (q (q (q (q (q (w 0x1d7c65540ab8312 0x9042e188070ffa 0x16220c4c33b0b6a 0x22341a88d311382) (w 0x2a8c350887b144e 0x6664fe85530d72 0x75426e85690b39 0x10cc3fb885110ee)) (q (w 0xb244028cfd1602 0x224c72d85c3055e 0x90452386030b6a 0x21ec34f81990b72) (w 0x27f42a18a390c36 0xd4c6f78aa31116 0x34c44e041998d72 0x6660cc887c8de3))) (q (q (w 0x14143bbc54313f9 0x30523dac69f0f27 0x224c3ea87c1184e 0x289c30187b50482) (w 0x225c0cc869f148e 0x666055814510fa 0xb242fe855b09f5 0x281c35786c70ce2)) (q (w 0x1a8445a852f1566 0xeea338c1c10d12 0x122429b86df0cda 0x28e446c89fd0aba) (w 0x186c0c4466d8d72 0x26943e3c6c50dbf 0x1dbc29786af0bfa 0x1a84351892312a2)))) (q (q (q (w 0x1a7c1a981c10d12 0x66605581450332 0x29923b7c9cf0761 0x133635c86e1099a) (w 0x664441872912c9 0x180c4b840ab8156 0x1a4c35486c50bfa 0x26ec1ba836f1486)) (q (w 0x105240ac87f0333 0xb24219842b040e 0x180c27d82ad055e 0x14bc25386af0bfa) (w 0x1c42419c6c70d8a 0x23fe3748adb18ae 0x70434486a31065 0x2ac06e88151067))) (q (q (w 0x150c3748c2c92e3 0x23f455f889303aa 0x17f430185670d36 0x1aac35489fb144e) (w 0x7545f9498190f6 0x210c73c885117f6 0x18dc3748b9510ee 0x150c30d89fb1126)) (q (w 0x1b144408ba916ea 0x1a2435183330d8e 0x88c43e887f1302 0x351449b422390f6) (w 0x1abc28286030f9e 0x242c492852f0d36 0x150c35183331262 0x2ea24c0c6890d8e))))) (q (q (q (q (w 0x17f435749bb8a5e 0xcca503c52f1387 0x20cc11149bb9376 0x88e055814512e2) (w 0xdd41b785cb0e55 0x23f42d48abe8b97 0x19c40ca866c8e57 0x1a84355852d0d9a)) (q (w 0x1ca46fd4671948e 0x88e05582230d9a 0x159c47f81250a31 0x374436348338c6e) (w 0x23046a7883312b2 0x271470b8ae71096 0x202c40888011782 0x18dc49e88f504d6))) (q (q (w 0x1a24351869b0b6a 0x1aac357895b12ca 0x243c2978a07153a 0x249c4838961028a) (w 0xfe405582231106 0x88e1f289ee8157 0x2b9c4258d4f1065 0x204440089c51c2e)) (q (w 0x16d434d88791016 0x16662cc8a049067 0x1a7c2b381230846 0x7dc58b497181e6) (w 0x4740f089de93df 0x21346b986c6947b 0x14645028ae70a86 0x20dc32e859a94e3)))) (q (q (q (w 0x1c343e087f10536 0x1f643ea8a230ebe 0x1ba45a5850502a6 0x197612080f30d3e) (w 0x1b4c4278c35108d 0x1b1c36586b10c36 0x159c538865d0a86 0x1976079869f0dd2)) (q (w 0x216a544cd791141 0x1f9410b873913de 0x48c25985191142 0x24da259c1d5124a) (w 0x25c6374894d12e2 0x141c14185bb1231 0x1c34511815f137a 0x1f7457386870e72))) (q (q (w 0x146457f86b10fca 0x1a7c091833b1556 0xc36e45bb81e6 0x1a1e1bb81230736) (w 0x1a7c2b3859913bd 0x2714310459981e6 0x1f0431046dd94d6 0x39043ec87d50e1a)) (q (w 0x206c36e87dd1542 0x29e422384491aaa 0x3cc34f85b50482 0x1b761d385990dd2) (w 0x19e2548c1f70821 0x217464484b509ee 0x14143ec87391522 0x251c3128a530a86)))))))) (q (q (q (q (q (q (w 0xd4c37489710dba 0xe9c00180f30d3e 0x12c428344b5921a 0x48451189cd14a6) (w 0x1cc439785430a92 0x2a441af8c2d13be 0xc632885d03ee 0x28f445f88df121a)) (q (w 0x1fce3f98a908963 0x2db24b8c1f71606 0x166c13386b50f3e 0x358c5d98c9518ae) (w 0x288c54989e90fe2 0x18dc2b385050f9e 0x252c4fa842e8f3f 0x1b1c36586bd0c5e))) (q (q (w 0x251c4b8879f0a86 0xc34f86370cba 0x2894451820111be 0x3cc1d38a3d117e) (w 0x180c258442f8ace 0xe9c25a842f129a 0x1a7c2b38145121a 0x2ac217c68701e6)) (q (w 0x247c36e89a08963 0x367225ac6e912ee 0x2cca36ec8cf1bb2 0x2384224824106aa) (w 0x141428385490a8a 0xa1c3bc87cf09a2 0x3cc51e869f12e2 0x8046ce48e18ace)))) (q (q (q (w 0x1b74470889f1176 0x12d451280f3147a 0xe9c01a44b58ace 0x17f430184b50dbb) (w 0x2ac0a284b10d52 0xcc427b8dda8963 0x27bc301885b0bc6 0x2ad457f872f0d0a)) (q (w 0x233a25ac12304d6 0x27bc3b288e9188e 0x2ad428c872f0fca 0x1ba44a6826b0246) (w 0x1e843f048e18ace 0x48c57f85190d0a 0x1e86492888704d6 0x16d46a78c6f11fd))) (q (q (w 0x27344f486370d36 0x253437b8a23138a 0x48c08b87f10fde 0x7542a184cf0b3e) (w 0x1aa42fe8dcf157e 0x14e400188e10f42 0x75458148e18ace 0x210c3f7842d10b2)) (q (w 0x27b445d89cd07a2 0x48c3748b950a32 0x235c486891f0c6e 0x23862b3853911c2) (w 0x1ba40ea854302a1 0x25346e78abf0d36 0x249430185fd0dee 0x238401a86a90742))))) (q (q (q (q (w 0x1c4444241518ace 0x38c426881118ae 0x23863748567029a 0x23a613e80cb0721) (w 0x6ac47b82ad021a 0x23f46518b2d157e 0x23de5cc8347155e 0x4440908e89133d)) (q (w 0x2384282854514e2 0x1f3c3fe8c6f1a9e 0x1a6c2da86e9050e 0x24a44438931126e) (w 0x180c2fe88f71216 0x159c25881510d52 0x546055814b028a 0x26f2258c68514f1))) (q (q (w 0x1e1c7248a6b0482 0x1a7c0918bbb11ff 0x333c28c494b81e6 0x2c5e724895e9543) (w 0x3cc34f81230676 0x25145e0ce1116cb 0x21725f9c00301e6 0x1c4229846f09ea)) (q (w 0x145e550851700ce 0x11bc2be8017087d 0x1c442e84f50b5e 0xbf221fcc3100ce) (w 0x1c3414d8b33067a 0x14c46e942fd8ebe 0x10fc17e87e5133e 0x37dc45f89eb1862)))) (q (q (q (w 0x48408b811d1616 0x111422384490a2e 0x9042da863714f2 0x1a7c2dd86f7129a) (w 0x2fcc294800301e6 0xbf62fe86030dba 0x312221fc0f31c21 0x16b42d78c310aa2)) (q (w 0x37dc45f89eb0a2f 0x157c2bb8bc117f7 0x3cc29486a705fa 0xbf636e8bf30006) (w 0x16b45e0c5510f85 0x22ec1078c3113d6 0x17f42dd855f0aee 0x243436e85290d4e))) (q (q (w 0x219a17ec2fd122e 0x277c03881d511ce 0x309e47980f31542 0x98c599818d17dd) (w 0xfd41c7838b0672 0x636088811d1192 0x57a61ac20b11cd 0x219c038830f1902)) (q (w 0x309c2bb88c9186a 0x264431b8241031a 0x180c2fe88f3132e 0x1aa435580f30a52) (w 0x1aac5f482fd0dba 0x3b43798d74831b 0x150c4098b4d0eca 0x2afc43c869b03aa)))))) (q (q (q (q (q (w 0x17f44cb899111fa 0x1aa429c812304d6 0x2e7449788f3128a 0x1cac35542fd831a) (w 0xbf45ce8916984f 0x341c1d0894485fb 0xbf617e80351893 0x1aa449785fd11ed)) (q (w 0x63417e8b9d18cb 0x2ac0a5814502a2 0x544351842e82a3 0x203c25a418d8156) (w 0x159c49287a10246 0x281433f8afe85fb 0x2172217c12304d6 0x253445f89711086))) (q (q (w 0x3745ba8a3d085e 0x1b1c1b783330a86 0x1a3c34482fd1732 0x284a17ec5670d46) (w 0x1e7c73c867b03aa 0x237c2b38003117e 0x2dd44a686370dd2 0x12d408e8508896b)) (q (w 0x150c5ba894d0dd2 0x24945c686c70666 0x2ac0a282fd0742 0x6340a886a30d12) (w 0xae60ea82b885fb 0xccc06e89df147a 0x235c486836f0246 0x63417e890b006a)))) (q (q (q (w 0x1a2405581450ace 0x6360a886a30d1e 0x1b7417ec43f16c9 0x20143eb8e8c887f) (w 0x16d4362861b0b86 0xc21f89470482 0x22fa25ac0f30d3e 0x374a284cdf71862)) (q (w 0x14245fd87a18afa 0x75c4ef4509917e 0x1422407c11d0aee 0x203c6fb852913d6) (w 0x12d42dc8b650c9a 0x1a8c001868917e6 0x1b74079818d02a2 0x1b1a25ac1450156))) (q (q (w 0x14264f58c311782 0x2aac2bb88bb0a52 0x15dc45d820f0246 0x245c48681231556) (w 0x1a240558145096a 0x12d60c681510d46 0x13842af81d50b5d 0x31cc583842f169a)) (q (w 0x48c3638aa30a86 0x31cc2d64aab8a52 0x2e364f58e1b1862 0x2aaa5e0c20f0a52) (w 0xccc49789310d36 0x32dc4ec4aab8d12 0x39e443381d500e2 0x10bc2bb88c91086))))) (q (q (q (q (w 0xdb42a180dd0472 0x24bc13586c706de 0xf9438d4bf391e6 0x2f2c5f94bfb8aee) (w 0x2aae34786891556 0x2ea42d48e79117d 0x1b1c19980ed101e 0x2494326894511be)) (q (w 0x1a2405581451556 0x12d40c681510d46 0x1a8c05581451892 0x22ea555c18d02a2) (w 0x227c06e8e79101e 0xdbc1998ba90b52 0x235c48b86c71546 0x12d4555890b006a))) (q (q (w 0x544344868f031a 0x128a0a8c0ab028a 0x1e0439b87d7180a 0x2bdc4d28241137a) (w 0x3cc34f81230b76 0x1f0441b418d8dba 0x128e3ec87d50e1a 0x1ae4362861b0f26)) (q (w 0x12d634f8951128e 0x1e4e1c68b0f08cd 0x22d251ec5691479 0x44458a8aab9af2) (w 0x234c1c6838f08ce 0x1a4c35c8a3d1852 0x2c3e36e80f30d3e 0x128c21583f71349)))) (q (w 0x186c27d85050592 0x1b1c3628543094e 0x180c5878b158d3e 0x5440c684b50d52) (w 0x51405586dd01e6 0x96b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,7969862720892540469396),(3,13134550210372281212969),(4,1805979735667294212),(7,5131868091844124913270946689097753),(8,119860593524869),(10,68010305529033449633153048),(11,119860593524871),(12,6198831172421740118044),(13,119860593524883),(14,657604719426961424),(17,3434404604424254153563074486997713356115222534),(21,1416241615782932043631107450749210249950052372),(22,7674638256168252850309),(23,69217681655484112213950488),(25,8744801651410700206278),(26,11274756136),(27,4624934149143186556485144841273501),(30,8560316189676816998536),(32,564555368043046983271384285271),(35,125731532258722362635223047),(36,4685909879624235917343),(37,127553549811736),(38,2596435651003860257737006890876953),(41,6378185216848137531824739544412514285349609876363106245214233),(42,231979223440663917566649083371293077455485437705601028),(49,8412535052260882022553),(50,8892402627796626907281),(65,7674638256169058181253),(71,11601851323298928179294388378028403746622759116806),(75,14966907014),(79,819754098428919829),(80,574467049602952806670441521288),(85,76468469268791667322257432),(86,972877036053012613),(87,13245338775502938030142),(88,1416251145350923398515126279126540893527908377),(89,302092432050233696536049893396),(90,68915449876284992429301785),(96,4219216619733235869011128433541184),(97,15099961385),(99,1026913079789002789),(100,15975105562108967944211),(102,1531345377126023188),(104,9224480046619869487251),(105,125732122414916735919751176),(106,14631461015),(107,1445708811263516697),(108,11437553313092724842521),(109,190087381387208846970102475620555251518120415355666456),(111,7261974186584418511328205823664160),(114,8560316189677420871812),(122,76473819180403598646591638),(126,163423802254450952530827460612),(129,2832442395853313397648931940276266453512192025),(133,6678405983748827086872),(135,98966516703367),(137,8052809885670516225224695043317785),(140,628942455813065196065067876502),(151,19275996696640531701629421660118761508),(152,38690312209625145355517990),(161,6678523082288150012038),(162,76470793567560950140821568),(163,15570042904),(164,815249949449183366),(166,71282447736864191190079033402181492757),(168,626455995235149258419874750528),(180,54710128814497624928731188),(187,16510165145),(188,15237249312708716838931),(189,16980590701),(192,436969416320105756062311413913323630116878),(196,287234733948715480448282042409),(197,792320314347832162433081090065),(198,344403641729626398750391552729718290980889),(199,7969709596305985274001),(200,15571099801),(201,19948161548430509430849540),(203,6678482521300979605556),(204,16980025492),(205,6490688005465923810244328287346709),(206,703177750596666467320108105748),(207,16510754985),(208,69288037739146501446265427068549480454),(209,23112503774975242497811327511532610316962795536404),(210,15385134060406556778549),(212,62870636581021727692275848),(214,5071211535724598421478847825551515),(216,544746211536186300568700092561),(218,9334975827192111595665),(220,1139531664957128864),(221,324020760296389846006423735119481955235769413093441542),(222,418462120584409463764223008789),(224,2015385),(225,9335137994715203707042),(226,21269432945554720984623190829835665428),(227,792320315454636805756142477337),(231,130870905739043096184111142),(236,2941225),(241,316951037510582239310199111718),(242,871548175221081539510446317585),(247,26296719373020321737318425),(268,11437260579666835873814),(269,1139534413736198301),(271,972891881875767367),(273,38690312097027455539666975),(275,1013430876934627488),(276,305313539461230173126864094630308302589052386602893362),(277,2089201),(278,9224227823600595624093),(279,1391676062706630676),(291,6235476935654840655937),(292,95792573333854121306540887696920554527947447270014982),(293,38091501592240765474851433886927994557349373313030),(294,10773348927599370608644),(301,11437553318590417379350),(302,76473302878739515617616004),(303,1026915284316102788),(304,1026919682631049348),(313,262460819745340580137078677510),(315,631424985020523768239476105268),(317,139104396026043),(318,95668787273862),(319,106115087261830),(323,8377088291052830543897622483763287),(326,140204713033950),(336,92919202562076),(340,2531769444516546252675979575209085394022471273033167323140),(341,1806001728584532012),(345,125356876406952),(346,784732759928838289384750348237709295458202949330028142614),(348,5132068668961639680239876801044510),(352,402942841467277458721411719379899694497796),(355,1139548160853319900),(361,3300654586387247166479297016593097832565620740),(362,886458763716527409739390640166),(363,6235576015947228176436),(364,1612345847780466735),(365,11437233557518980341775),(366,761166618121920564),(367,132504104542368),(368,122406174453919455710953476),(370,125732343802867218601263118),(374,1107986125795221654),(376,140200686051488),(378,16108085391),(382,21103644586407270045438871606302941209),(385,1416241617112017983310963361415345700379705350),(393,138554639720574),(394,837766848812695697),(396,7121298998646541639825),(397,1085473625552068770),(399,1013416030373167263),(401,1085469776657326242),(402,14647012062339038109700),(403,1139540463130869916),(404,9335137996364538290321),(407,132502493905041),(409,1139546510713069736),(410,76775644847480476873851038),(418,262472305979671133941301526556),(420,626448740573345852081501020185),(424,631425893153955227431465058328),(426,11693429349792574066176660350508370931960926068740),(427,2474711493702668054280732106203156),(429,1032518461159475459337096822837),(431,316947712484904400870336364564),(433,11363464596172608667668),(437,16576921686),(445,869287647687991453),(447,1416241616613740105815887617381304423477059604),(451,9372031486712591286446),(452,31435687268183406276821014),(453,104465886920854),(457,89767464909768833163198496),(472,1022632168480830251131166187558),(473,126035017979635242799349786),(474,77078245453457084787196063),(475,316939248823444847516824272913),(476,9408852906269245431953),(477,1148555360040894670),(478,89465565527763905669283876),(481,95792573233500768411877325111372928599170975896346644),(485,93089354384378223936118804),(486,2654518747654589377954160628185559935149635255850749804550),(487,32038784983802034472189980),(499,787349210123166680657995030558),(501,63477086921929593147719996805176737822),(505,869299743725289634),(508,548888),(509,2596462902913208890840510437507104),(510,30528623864990575448195077),(511,860288145685758111),(512,1148522920622260386),(513,77075699505508196780597405),(515,125359158239381),(519,15790989457674050715710),(520,693273020434064477219409002513),(521,1026929028479910053),(529,232759326963668714166191071252),(532,13208377720715113586735),(535,1906774310310063547044108819439636),(538,1013430327178428571),(541,911162558709727164256689332265),(542,887298196832829572),(543,27916364039972784999686666328253734937),(544,14631461010),(545,1868003),(549,1459221259950268420),(552,125358017388676),(556,25994783133581884581265412),(557,8892375592454162030727),(558,131957436039342),(560,9335178501266950881334),(563,9076653868811560534184),(573,4549505845744475942473254645193309917385211908),(574,2150158270771006118223683948429316),(575,15053020595190753755202),(577,923326993851793540),(579,932334193106534532),(581,986377388634980484),(582,119860593524899),(584,174245675508129183787006637917866738049046),(585,871548476862218111512295497753),(588,31435797993687144550998036),(589,8560316189676816892036),(590,17114734808),(591,76473782476094126723580058),(593,844307751627136604152753627156),(594,887303695062114436),(596,17114603673),(597,76473413554722347943174292),(600,287233524912156861178495402004),(601,2152269667132219189655173834442209622663438361),(602,2821379143350086678250647451129367164984139817),(604,67798375982450341819159346552366448702),(605,12544308436059123949573),(606,128452427041132916653998094),(607,9335133490567028580505),(611,69288037739146501298677962030723514374),(613,32704555888273756857168882846982243626494988435460),(614,1148557009710866622),(615,316941969976585270539126571030),(616,186922882850869),(630,1139543212849692877),(632,26598877058962633867542548),(636,9335065933273478979741),(637,1080994217999302828),(644,626473226044136036480901701672),(645,2596435660676373745414097042931732),(651,5132006769844903939268511184183350),(653,772464563785227007231534654835895321871940247899477278724),(654,8892393620597305114799),(661,1085491220019675289),(668,2015473),(669,792320315454636805756142673968),(670,128453091209504457738551344),(671,1860043827285901350),(672,11474451344426015637566),(679,52662524062409058805745018711818064234440193885613666254475902982),(689,119688342092277903713206338),(700,138553096519884),(701,2596462899286431431994423353262112),(708,77078356160942575187378334),(709,76473782543651418662248608),(710,17114734821),(711,140204713058533),(716,2616745304960742115734707624943638),(723,762606126775057607192803090452),(731,139654017376430),(733,42041460172063863265107075336849760281),(735,784722283245672635756459728065849640284118805704601706519),(736,12953452577),(738,1148543256016715800),(740,314466089676631050460212944918),(741,1139538814198784148),(742,140202497867816),(751,14905446628856175190060),(755,13208364209914352427049),(756,127558382239840),(762,1144046261780881473),(764,1139543212245516464),(768,9335083925128846000281),(777,104465887043734),(778,1900727),(779,8560316189677488537798),(780,16321605477540953281576964),(784,495510283129958319488329958179777225760788),(785,1639370194458222636),(792,105015844151461),(793,76171219038349435975631020),(800,4685941417467823382590),(802,13503584177088541343790),(806,1139546501853659164),(807,1387141674270367769),(808,139654017433774),(810,7261835529137998185228618292338724),(812,15053034108739421585474),(813,1008926177124515936),(814,23111410891440917931492174001541803687234737872921),(816,911162558709727164258098741325),(818,16175112408),(820,106692426456441132325404720),(821,247614304797868557028076740617),(822,9408979023553164476572),(823,9408979023553701093566),(824,140204712665241),(835,626436046852239898474562625561),(842,172883881426430206012029431506029322248231),(850,9408839369072419717160),(859,2596428233036211820100495746727953),(863,2352977417767153582150290294120468),(871,418453052976602993001916440601),(872,95043279534748181232662125113079434413124022480044036),(878,92362802372633),(879,586818641307416736232219516969),(882,26599578017209840302194695),(883,125355601207437),(888,9408979014204631015586),(889,93696436745360301518741529),(890,1769950938648330244),(891,128105319268406),(892,13208337185018053320745),(893,69219268129526992411328608),(894,3285263),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,15385733114473745154116),(899,1878064822462644244),(900,792320314347832162433349648413),(901,314466089676631053209595994153),(902,3547445),(903,1416255228739326449763992827036602632985690116),(904,262470492369517728869279481860),(906,3318025),(907,3350793),(909,232759326963695736315254816790),(910,2596462899286320620911296640319520),(911,15384809751750262292499),(912,1751958533056086060),(913,1769972931565568044),(914,49187358565167906968323662714765377540),(915,9335047910074916995096),(916,2089113),(917,626466576952132673365372895394),(918,3350807),(921,3449113),(923,3514649),(924,3547417),(925,693273021577870709375000322068),(928,3318043),(929,8449424030210194456708),(930,3416349),(931,972865490979594373),(932,1139538264443289805),(933,14093884491595489222687),(934,3547423),(935,56494542842845254061162640242181898260),(936,1008928926910234782),(938,1072180899670766629892294754326),(939,92918933880856),(940,54709206603410122851229721),(943,3547433),(944,3481897),(946,3547447),(947,128452426897000134244352014),(948,33853944744784538091667500),(949,1783483730447679532),(950,1044931881915957381),(951,124825870961220765738262566),(952,1842030525603495980),(953,76471642207855933670211614),(954,14942340130748496445506),(955,17114832989),(957,2531609),(958,1318510146938183532983522861252628),(961,980486596373007170792585642030),(962,2548009),(964,3137847),(967,15975159621799385645094),(968,5132068634805610955396496081731604),(969,9076667383459068919976),(970,1468220762757849127),(973,311992928795602618697247981598),(975,6428530771582549255459599134985291257548861133579596811452436),(976,68010305529033451176714294),(982,3547457),(983,3252551),(984,30225949706249592599789572),(985,3247018800930479292423),(986,12544934527121601503252),(987,3318085),(988,1540282755445891094),(989,1540279456911253511),(990,1945622117018779698),(991,58492968715571784309974352511724281888),(992,3481957),(993,981897982156013608),(994,1026940575633997924),(995,5132068634806201453882034172108841),(996,138548264091780),(997,1900633),(1000,1013430876934635615),(1001,26296534901074886576562205),(1003,3514709),(1005,2924887),(1007,3449175),(1009,257518127749439373908791050262),(1011,1139543211976663193),(1012,1143994578694602878),(1013,11437373169657520111635),(1014,1080944183911415920),(1017,874014987433483309929948413969),(1019,3514721),(1020,80273342496854),(1023,1085473623941316767),(1024,3481959),(1025,972865490711134341),(1028,99516809453721),(1030,3449191),(1031,314463369556503799115192410132),(1034,1139494278540984344),(1036,1643850149081956356),(1038,762606126775057607192802918405),(1039,626470506071564742569775824920),(1043,316946806270231605805400326182),(1044,3481969),(1045,1008886589873487968),(1046,31435797993686594795110436),(1047,1860053724098740274),(1048,810728206269186100),(1049,172882219891470141420303500869939073835049),(1050,279804976653788186214161260582),(1051,7221300422609028972431230869250068),(1052,287228385649131817761157406740),(1053,1134994527540666500),(1054,3434472669205577010997255577311419464090288134),(1055,93694961046367352297766943),(1056,174245675325580069713905900827891470868500),(1057,106113745019025),(1058,140204712902846),(1067,1031423831812767891),(1072,871548476862218111512295505951),(1073,631425893670432554441829171358),(1078,981897982155816976),(1084,13208440776057900425257),(1090,1612358493171130438),(1091,1080962875139153972),(1096,163424406791147737239764647940),(1101,84628054247701536751951879),(1107,8892375602351109079176),(1115,1400679964231876646),(1116,711649014467035166),(1121,972878135564640391),(1122,689133764974657566),(1130,14093884491595690549279),(1132,17114833101),(1134,1878049427688955924),(1136,11601929388159614658369876122986887706998137331716),(1138,130870942632533442693562400),(1139,869295344269394065),(1140,609121814252479073479851925638),(1141,2596462900193014985622268521349152),(1142,38387453493345594139607071),(1144,316951037510568726310146203689),(1146,1612349146516611113),(1147,626472017228893311750301352088),(1148,15053020599040051101762),(1150,76472970675217152016138400),(1151,28409231663135287095890936120527192474198300868628),(1153,981897982156251301),(1155,1139543209762267200),(1161,7221379694600490660604196099391556),(1166,626473222022196345272315068436),(1173,227807566105550905620778090504),(1178,1139534412930850964),(1183,1499289),(1184,11437274090465718059055),(1189,17614056011616773062301057079902019609),(1194,130870057148278909912252424),(1199,11437233557518980292630),(1204,9408979023553701093538),(1206,76473413595259146729726109),(1208,21103786585559532746109741331061571601),(1209,15369429145),(1210,9371707185203189588094),(1212,1139546511518761141),(1214,10597068940827952777641350420585239077354620502036),(1216,5132061241018250108277651992379412),(1220,3456759796463128548495021526298933375638061060),(1226,232759326963709247112526110740),(1231,465523892125557326703118934011255638245380),(1236,1080983771162443888),(1238,102266259734690),(1240,1144034165945630846),(1244,1540284404780949583),(1245,1139546507558846617),(1246,1387138925356941337),(1247,99517144998021),(1248,1148524020670759074),(1249,1876184),(1250,3416421),(1251,107901352276055761768742960),(1252,9408979023553701355727),(1253,1540300898059345990),(1254,3383639),(1255,3383607),(1256,12544240884268300181509),(1257,26598655675514100539138070),(1258,9335097462316812542088),(1259,231981141728482844655400983932343267865469223761395716),(1260,84628017358724685541613588),(1261,14093884496544566616126),(1262,26296719373020321737285652),(1263,232759326963668701521337565204),(1264,11437535302542707580950),(1265,119687567288493311217205314),(1266,93694961032856553415680031),(1267,1860096054491103270),(1268,3383679),(1269,1139534415280054432),(1270,2596462894450396080603087229083670),(1271,693275741697817789794676293649),(1272,1134995623226376222),(1273,8302007698110253547656),(1274,869299742987010207),(1275,7969862721992052097160),(1276,1612349146718314566),(1277,14563409944),(1278,17114833116),(1279,1769641),(1280,98966314582056),(1281,262463237744544753136515039236),(1282,35062317171089653530542100),(1283,1876121),(1284,9408663727593816768563),(1285,11437841544018766643222),(1286,14496546928),(1287,287229897654938547940042768404),(1288,2892087),(1289,2596462902913688519698325548236832),(1290,9335047910077265846336),(1291,123159798612008),(1292,1135039057156775977),(1293,2941271),(1294,2548021),(1295,1148518521434792086),(1296,1148518522240098454),(1297,3416405),(1298,38689205319405180285067289),(1299,128103306002456),(1300,123707206082708),(1301,316941969976585270539126882336),(1302,1612420065218281510),(1303,555399311443214344427040748572495107866656),(1304,93394242224481038057799728),(1305,1974488),(1306,631404735070080165552253509655),(1307,92919873962117),(1308,17114833132),(1309,1022577162761848144025352593430),(1310,29319698144455686355099668),(1311,6752283043033209102486),(1312,2629943),(1313,16577372308),(1314,8449478080004202184840),(1315,2089192),(1316,12581251468754810495046),(1317,106390195001530327132381216),(1318,2596462900193605457090606491222064),(1319,15571026103),(1320,14497013929),(1321,139104396026076),(1322,2596462885684466236647276879806489),(1323,125906229543081),(1324,262470492037476332793191841836),(1325,1769655),(1326,12147990675),(1327,3456759796463270525362247087982890508338905092),(1328,132504104714409),(1329,16980590685),(1330,1148557009710989502),(1331,9076622340864383107224),(1332,855784546461016217),(1333,3416373),(1334,139104395829405),(1335,3579064702804680941597),(1336,42039431829599064780359660565398994964),(1337,26598877040946585889177620),(1338,1400671167065022486),(1339,287234733948715503540509540420),(1340,287233524912201908171026235412),(1341,38689205287875584846962705),(1342,824254950418931862),(1343,2596428234244067602451461721817108),(1344,17114661080),(1345,6641553030194527731764),(1346,725163659089330240),(1347,8892375584755768656008),(1348,29910794248290185613134860302585872404),(1349,725165861937872926),(1350,127554691555464),(1351,16980344941),(1352,693275741697817789794676277265),(1353,3383655),(1354,14093889002891899527230),(1355,9335137999664684245200),(1356,140198672515126),(1357,1819512527466643500),(1358,2089176),(1359,9408852906269245431961),(1360,232759326963668697672845525000),(1361,139104999973021),(1362,89464680070542517336350758),(1363,8302007725051375820960),(1364,76473450430174656979992640),(1365,42206153234065200953031361310612439060),(1366,556719234295341803844733341544849883586564),(1367,12282405012),(1368,1085473624411127944),(1369,106114684526745),(1370,1860038329056813078),(1371,972865490711134353),(1372,93696436785893249061896230),(1373,2793769),(1374,2531625),(1375,1139536064815734952),(1376,1724930340235698198),(1377,21269757464108379263739997547835686920),(1378,1148524020133937318),(1379,316951037953344627276448981062),(1380,792320315454780923692997541919),(1381,1148557009711120606),(1382,2596462902913098066241086680350758),(1383,139648580722783),(1384,125906363785389),(1385,76472859994752709825937561),(1386,93091568025198314727579684),(1387,1135007172259405847),(1388,100616253898804),(1389,12618144956902229598278),(1390,11437260579666835972134),(1391,2056424),(1392,9408979023553700946079),(1393,16980566252),(1394,2531968512001147563179133290161565502512803123077029806124),(1395,3514711),(1396,240186967199421528763531673631),(1397,732891939054749636707565772838),(1398,732894659137843769623208861734),(1399,11363487114170745634845),(1400,100617461932165),(1401,11437553318590417379366),(1402,1531277205525930013),(1403,5172640875910752504980786110472214),(1404,68915449876284992362192921),(1405,21270000853023623231395072899421569044),(1406,316951037030912844700194488352),(1407,232759326963668714167399137302),(1408,106114684543133),(1409,871548175221081539510446325777),(1410,887308094182588581),(1411,98966515687445),(1412,7121262953904187293726),(1413,1787965337157812228),(1414,38387674854289324141756436),(1416,102767992528881949518528532),(1417,9076667379610442653856),(1418,23112782560153677878927431053479165907353412640788),(1419,10597068946272138321065296420085125841172773912596),(1420,12282405028),(1421,93696436785892698970439705),(1422,93694961046367352297668639),(1423,886458763938104515254779568166),(1424,14610298737421724516418),(1425,21269940117222110898395189687334731793),(1426,21269940112270350741253668589885849632),(1427,93392766444406249623814152),(1428,38386641647448567889256473),(1429,62870636590033324993511560),(1430,12282404997),(1431,819754092590473241),(1432,3894673308481768392368518821478425),(1433,11363446580124630417433),(1434,38387490355314592152240172),(1435,84931761487178633566355488),(1436,1531332182986653716),(1437,93694038668630719478358041),(1438,864776896871931929),(1439,14093889002891697963059),(1440,257521150100958464220858728473),(1441,15385107028362761183300),(1442,2810165),(1443,2433305),(1444,217903743633599948705191215126),(1445,174245675589258824015186471433742116454425),(1446,287229897654938536393492840468),(1447,16980443356),(1448,92918933823575),(1449,864791195288018969),(1450,344397826377429724925204643792893201784857),(1451,13023977846617617973310),(1452,21269432945554116374103402128552935444),(1453,21269432945554720837013209443140288532),(1454,16174735529),(1455,1531279404817907732),(1456,1148557009711120574),(1457,819740900598718518),(1458,17614299403014243969043834389559320601),(1459,693273020434118520414937350149),(1460,1144006670839177256),(1461,63475173286816934754680979),(1462,123314603042287727034376258),(1463,864783493203697717),(1464,138548934877277),(1465,16510681241),(1466,139105000104165),(1467,1900697),(1468,792320314938127972791786790944),(1469,792320313167218020417991344145),(1470,1400667868462891030),(1471,9335083949867857633392),(1472,2596462902913799258717260348112944),(1473,2089185),(1474,98966247776308),(1475,37887561966790434609303714521077227668),(1476,2596309380212937400788363063328790),(1477,16510681313),(1478,76472860098334950895640628),(1479,1139516820744831124),(1480,1384601),(1481,115457138711697588155244575),(1482,316951037510550708614779559967),(1483,2576138397908092222693037859717142),(1484,1482915),(1485,77078097798411661318832287),(1486,2015457),(1487,1843383),(1488,132506252026009),(1489,8264848494286016135264),(1490,8560158537849188262024),(1491,819740904289386517),(1492,139103590613173),(1493,9408979014204630778016),(1494,1148524018724503697),(1495,139100369068205),(1496,1031432078955454612),(1497,14093889002893577429086),(1498,12953321535),(1499,314473646274691918979630874646),(1500,9335047902374241239068),(1501,11437373172956055117849),(1502,2810153),(1503,9408965512753745215647),(1504,9335065917328144457780),(1505,16510656728),(1506,16980336797),(1507,1148557008100057247),(1508,13577380161132121882672),(1509,1876193),(1510,108207125816601831556292704),(1511,215421516141055859897210675204),(1512,16510623897),(1513,15100993689),(1514,99517748977817),(1515,7969808689242353901701),(1516,11437508280944943357974),(1517,9372026932528314458153),(1518,100066162565253),(1519,212945636025492529259076435972),(1520,15571099672),(1521,12618009843965538787359),(1522,9335097462319832539309),(1523,108505778278851482113851423),(1524,119308286689320),(1525,1148557005482770607),(1526,2292179711696774792755624393572369),(1527,1612349146718314534),(1528,9335115471767049961634),(1530,1080943079768596521),(1531,131957436039335),(1532,1842008535035191302),(1533,314463369556503812310741278742),(1534,1148524020133961878),(1535,9408965512753745240223),(1536,104465887043719),(1537,8458527408431780868292013197697044),(1539,1013430876934242399),(1540,1080969466973855761),(1541,12953321521),(1542,1974497),(1543,123707138637876),(1544,12148162581),(1545,104465886920727),(1546,13134604260167631282212),(1547,38690312137562053356797984),(1548,725166955476254736),(1549,9076667379610442522774),(1550,11437373172956122243091),(1551,11437260579666835742739),(1552,17677103209132138625535201878826360603765678634299849626206228),(1553,106390195064580722116984864),(1554,16979435613),(1555,626472017229037432435935346850),(1556,869299739899117598),(1557,314471832406320128970423771156),(1558,316947712484917913868308840468),(1559,314463369556544345255868309524),(1560,1013428677307007135),(1561,62871780364728738858016908),(1562,869295344269385873),(1563,981897982156210240),(1564,62870636594536924620849285),(1565,11437535302542707580966),(1566,2596462902913799200162767537045536),(1567,981897982155882520),(1568,1531345377126187028),(1569,2596462885684650731113461037006870),(1570,792320314938272089629532815377),(1571,93696436884972440863948831),(1573,420608281470401854715400323240458750967828),(1574,15237433991633413005337),(1575,16980517093),(1576,945879886487989134596308869167),(1577,17614299403014243969061849337958932505),(1578,1639371844329504817),(1579,14093889002892771942487),(1580,11437233557518913232918),(1581,1612345847780139015),(1582,12617982822367774367769),(1583,84628054252205136379322373),(1584,118758531121192),(1585,2596462902913909939176202228424754),(1586,5132058763930168190236691601817652),(1587,1139531664151838868),(1588,33853944681723146380099628),(1589,1720445434923409502),(1590,14764982379),(1591,881516070945971054201803571277),(1592,2576128491667288936085707345477676),(1593,9335065932723052249140),(1594,995401632333406357),(1595,344397826134102716052708477706332891701272),(1596,972865490711117969),(1597,12544308438262710738963),(1598,732891939054749633958316810245),(1599,128452205509049651562856456),(1601,17281748935912820717339926705188536328),(1602,945862056861521402186974617694),(1603,972864940955279495),(1605,14093889002892771704891),(1606,8154330174825319137437),(1607,140204713058477),(1608,106390194929471083827011616),(1609,14905446628855839596585),(1610,14093889002892973293630),(1611,119860593524822),(1612,693273021577830175329086578713),(1613,15975159621799385546774),(1614,4259616578594857141790073091914923799635935276),(1615,37726438434178857427459052325098248361242289225772),(1616,16980476131),(1617,1026921332502528168),(1618,1384537),(1619,972865490711109768),(1620,1612344197237891113),(1622,12953452607),(1623,96768366002312),(1624,123156644495414),(1625,21269940117222110898395189689482346528),(1626,139102717911208),(1628,972865490711117959),(1629,122408425186410819356295234),(1630,17281748935912820717348933904443293704),(1631,12282404885),(1632,74355690216367074399404166),(1633,11437260579666835972137),(1634,125731864331660682236395552),(1635,92363339276341),(1636,14496219176),(1637,132506252460192),(1638,2015321),(1640,15237289858851003482134),(1641,21270224056089493010815649794511601672),(1642,1135039056150536257),(1643,1135039060378656865),(1644,1499225),(1645,100066900312118),(1646,13245041498890371907606),(1647,42208120627793732518467555644466962457),(1648,38387121267299184886022185),(1649,9408979013654204031144),(1650,2576140874391452949500700160737284),(1651,2941249),(1652,14093889002893241729086),(1653,140200685863071),(1654,140200685854873),(1655,869289296955441311),(1656,12655042965143426940990),(1657,871548476862200096563560718367),(1658,16510755045),(1659,2015461),(1660,130305081458861),(1661,28413003779749663887237145),(1662,869296993536811153),(1663,2109620680803662948188856632287240),(1664,12617969311017995788313),(1665,71335183677961894102401192),(1666,477898052401666784375809155097),(1667,15100870713),(1668,693275741697858329887904022548),(1669,2015337),(1670,13826056343),(1671,17614096554156082120668585983862038572),(1672,107598678058756990325727277),(1673,42041906256327566090441352955113447444),(1674,2015401),(1675,15089914069593136472110),(1676,262463237560108839246212947972),(1677,792320314347832162433081147417),(1678,12987079838376353341469),(1679,16577372324),(1680,3210026233041367834649),(1681,316941969902780279292264947734),(1682,316941969902780279293875576861),(1683,316951037768791600552099635238),(1684,27038962371685658198377967004103418948712661139460),(1685,2292187139941215097370564656316460),(1686,16174620825),(1687,1337629569448714278),(1688,140204712960173),(1689,140204712927389),(1690,272378244440588174445091561510),(1691,4685909891719199383577),(1692,3813571725455721251254229097362587723313127430),(1693,38091568498561244912169080188098648213608718303238),(1694,9408843892471176093750),(1695,174243349318581647217507659110908426584096),(1696,2596462902913799200159468464889881),(1699,93091014622876103306788905),(1700,2150098843603716468584700197396484),(1701,12618144953603694714950),(1702,84628054391824970695204872),(1703,107598678058756990325563397),(1704,123315119551120691188826178),(1705,2292174757820739162940200808988716),(1706,15089828501747556081668),(1707,18777495616067495222851165422361100332),(1708,125355667783704),(1709,14905446628856040955950),(1710,14905541226988472623148),(1711,139104060448925),(1712,1612356293946572838),(1713,945894393597824541485775437862),(1714,123314603042287727235702850),(1715,1878054376833458205),(1716,17614319630945720442027993338986151940),(1717,9408852879870630625310),(1718,1012738318540036922087944896516),(1719,262472608026645078914382602265),(1720,6937316976387446558893988303372295),(1723,732894659248564768110910160904),(1724,287231408812213053030693781524),(1725,1112516666678870180),(1726,3300664114626700120080608254662740416550551556),(1727,2007197752083061805342928082900756913262354436),(1728,93089686439286747301126164),(1729,11341840408),(1730,93091014645394101443600404),(1731,945824880326154566981942403105),(1732,1134991228535906436),(1733,100617461932185),(1734,17614096576439003012277372519050453031),(1735,9371761210249862938648),(1736,262472608211071987802104184836),(1737,9298028290349524762676),(1738,89464347826477860678443013),(1739,227056936640562),(1740,9335079443514820132892),(1741,93089686439286747905204244),(1743,3456788386828252150479423600743773566494982150),(1744,871548476862227118711013695520),(1745,76472970373431441928667166),(1746,1148522920622260288),(1747,6896306497557074566937116013543428),(1748,76775091584778102184861822),(1749,6490688005465850023271882746552343),(1750,9335178527110037635124),(1752,1144013821087563830),(1753,1143995677668720692),(1754,9372085538152712339582),(1755,4549852937414294849610095199145540102765690928),(1756,77078356052838581608562718),(1757,89465565527763906139070502),(1758,27038962371683996419969558187436301742823174094852),(1759,9297848146915528572982),(1760,76472749255711228795732020),(1761,1044931881915941009),(1762,4560924392418039826201839283701726798888091654),(1764,981897982156111924),(1765,855784545857036423),(1766,871548175221081539510446596113),(1767,9335079428127093751968),(1769,981897982156128310),(1770,1008905282778824725),(1771,1144038015041675390),(1774,128453091209504457738747952),(1775,631424986976153428354602909855),(1776,13134604257418583777316),(1777,810734804546076693),(1778,12148039828),(1779,13134604255219358924836),(1780,1013431976445870225),(1782,1080962876816883733),(1783,98966516727829),(1784,1026919681288339477),(1785,725163654659670032),(1788,125906363785385),(1790,16322454054790491575328774),(1792,139105000104141),(1793,9408843892471847182400),(1794,6198795089199700967452),(1795,21270224078386015904499766873299623953),(1796,2576128482901765028581510140182532),(1797,626465669999509048907883872296),(1798,8264965591174996852832),(1799,32154463422797814247199426987743289551225159204868),(1800,4685927888524717400084),(1802,1842008533156143110),(1803,15385107032211924385869),(1804,34894779011850233023444365930977878587125122220060),(1805,8302039248048468779060),(1806,911162559226249511320072618031),(1807,9335183037310225391812),(1808,139104798777573),(1809,15369429161),(1810,100066899968024),(1811,1843369),(1812,17114636457),(1813,1044949476047913029),(1814,1144000077460652053),(1815,1008892088639291413),(1816,11342430262),(1817,711654513232298005),(1818,106114214789265),(1819,1144000075715223573),(1820,140199812898868),(1821,103670111970456603439382566),(1822,9335137994716478873769),(1823,9335097462319832473769),(1824,3791284592382776957215190446336413071793381396),(1825,316941969902780279294546862111),(1826,139104396025949),(1827,784732760202869851829643344475557937218711700726748430342),(1828,423330540405769362423107320099912896659476),(1829,9335137994716478775460),(1830,9335119980315284979874),(1831,16175005865),(1832,465523892186404555514073945283099405467652),(1833,17677103219608821869246884045269274237337113000361070774624276),(1834,139649319157856),(1835,16913334398),(1837,1148557009308385452),(1838,39880004246396683026209662867618709536),(1839,1013431975908999321),(1840,287228688692279494956382658585),(1841,1139536064815284324),(1842,31435318328784587556306951),(1843,8377402727822809016953555684614166),(1844,16912818200),(1846,127553550401560),(1847,83571340157015),(1848,562164084391951079137672333793721577521156),(1850,135805055443113),(1851,72846488539945221484126384),(1852,76473782494092578488844447),(1853,1112516666678648965),(1854,2596428236361126799469441966415889),(1855,38386973837479376276856861),(1856,10597068946272138321065297629047852459696052158484),(1857,1135007722082852996),(1858,21103786620225480697436294949256937516),(1859,871548477452536442068228317201),(1864,26598766355978542729338902),(1865,138554036125822),(1866,240186967199421528761920856084),(1868,125355667783776),(1869,16912818230),(1871,626470506108404183673712345112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f4132823b0f35 0x312c1c1838118a6 0xcec0018a3d1c92 0x3cc34f83770246) (w 0x236429b8dd28f37 0x20f2587c6b90d8e 0x33dc25a43cb8796 0x2bde0918af6896b)) (q (w 0x11741778c1313bd 0x19bc0ea86e1099a 0x1a9417883f70abe 0x248c35c8af7121a) (w 0x51407986dd096a 0x24ea25ac1510156 0x1a9634986b906de 0x10cc49d82770965))) (q (q (w 0x13ec16682c906ea 0x1b1425386a90c06 0x1a941bb80ab0d8e 0x129e0a884b501ba) (w 0x23f434d82011555 0x24ec48489a511a6 0x24c434d8a048967 0x3234336427784ee)) (q (w 0x396c352c2cd0592 0x150c13b86a90a72 0x1ae42c88a3913fa 0x5142538a3d0966) (w 0x2ac09184b502a2 0x154c2668dc884ef 0x24ec46d8b071382 0x12ce29b8dc8894f)))) (q (q (q (w 0x33e213bccf704ed 0x236449284a707ee 0x3746d989fd1472 0xdd41668e5a894f) (w 0x36cc51c84a70a72 0x8042ae44a781ba 0xbc41fb85370b12 0x24946e088d913fa)) (q (w 0x28f45844aab9276 0x1aa447b89510cda 0x16440a584a71556 0x2ac0a2827719ee) (w 0xdd213bc4b502a2 0x396c33682cd0356 0x2afc47b89511472 0x180c5558b9911fa))) (q (q (w 0x9dc1d086a90bfa 0x544055814b028a 0x13ea13bc4b50b22 0x236451c8cf70d4a) (w 0x17343548539094f 0x12d413b890b1246 0x9de2c88151028a 0xe840c685b90f35)) (q (w 0x2a445a38294896b 0x234c421887317b6 0x2dd411c80dd147a 0x24ec1998d1f06de) (w 0x254413583a1096a 0x1a8435189231212 0x51413b86890d1e 0x257a13bc1510156))))) (q (q (q (q (w 0x9044de8779139e 0x16ec2af8a65134a 0x16ee19d81230dba 0xf442dd85b9162d) (w 0x48c19d80031296 0x3cc34f815106ee 0x16ee0a280ab0dba 0x36622e6cb9d1335)) (q (w 0x128c39c8da31932 0x186c2a185050fb2 0x3cc34f8a3913fa 0x1b742dd8cf70b9a) (w 0x9dc0a880ab028a 0x266c613893a8b77 0x115c26545cd9212 0x111c22489cf1526))) (q (q (w 0x1afc39784b70ae2 0x75c4ec89dd0846 0x22f455188a1160e 0x24bc4988bff0d36) (w 0x19b635c83770006 0x28e472d85a90d49 0x2afc4b488fd0d56 0x17343368b990d52)) (q (w 0x544055814519ee 0x25122e6c5bb04ee 0x17345ce866d98ca 0x9dc055814b028a) (w 0xe8433645cd8b76 0x5142dd85cd1a0e 0x16ee13b80ab0296 0x1a7c19d88ff0705)))) (q (q (q (w 0x2f2c19945cd8246 0x22d407685cd1276 0x25441358d071546 0x1a84351897f1336) (w 0x2ac0a285bb0d12 0x1ed22ddc27702a2 0x75c0ae87311446 0x2a8c44f80ed006a)) (q (w 0x1a845ff88bb023a 0x1caa0ebc9170d72 0x27f435585a91756 0x245c35081d71216) (w 0x9dc2dd892311ae 0x546055814502a2 0x254c48782fd0969 0x51405586dd02a2))) (q (q (w 0x271430d883683af 0x1f943ee86cb0e1a 0x1a7c50285190a86 0x188431f865c84ef) (w 0x355437f881b1536 0x34441ab8d4f088e 0x2ccc1b18685067a 0x1f643ea870d0f82)) (q (w 0x45c09082410d3e 0xbf6079856704ee 0x18a44b0863d0cb9 0x12bc2a18c370d96) (w 0x1aec17e8e410a0a 0x9dc34f89530d62 0x141217ec0f30ace 0x1b1c30d85430946)))))) (q (q (q (q (q (w 0x1a7c17e83578d8a 0x51436e890f01e6 0x258217ec1510156 0x294c42686b11766) (w 0x14642a18ae70d8e 0x3cc34f8599140a 0x2caa25ac5670dba 0x2c1419382cb058a)) (q (w 0x174423184650942 0x217c2fe86a70b9e 0x14143ec87391522 0xd4c48785430d82) (w 0x28f446085910d3e 0xb2e34880f30dba 0x13040c2802d0181 0x229460c81d30396))) (q (q (w 0x2a4512885f05ce 0x30dc3748971072a 0x18b44b083ff135a 0xb2c3658a530c5e) (w 0x243c34986bb0d7a 0x28f4460856711c6 0x12d408880f30dba 0x306374879e805b)) (q (w 0x1b1c5ba854312c2 0x1a7c4a9890f005a 0x1b7451e81d7127a 0x256c05580f3028a) (w 0xd5a016c15105fa 0x1b0a0e5c6b90d3e 0x36e42a18e030c5a 0x1ae451e8a051182)))) (q (q (q (w 0xb2c2af8db88597 0x236470142cb947a 0xb2c08e88c11b72 0xb44b281cb12b6) (w 0x1a7c0a8890f03ae 0x51405586dd01e6 0x1b1c35d8c36805b 0x68c2d584e109d6)) (q (w 0x9dc2af85771182 0x280a0d1c0f30d3e 0x20bc30f8bef067a 0x16d43e784a31526) (w 0x1b6c19e83e68397 0x2a4c4f4882f17de 0x2a3c41b42cb8b6a 0x150c16587790ffa))) (q (q (w 0x29e422481cb0a0a 0x18dc34f82410b6a 0x2ccc5a2899e8597 0x111c16586830d66) (w 0x29e422486ff0f3a 0x1a7c07982410b6a 0x45c08e8d551aa2 0x111c22481a30242)) (q (w 0x16d43018a7912c2 0x90421f85290d4e 0x3cc34f8953121e 0x25640a280ab0dba) (w 0x16ba0d1c151005a 0x7a442f84e90a52 0x15445a68c3703aa 0x25642a185551772))))) (q (q (q (q (w 0xb2e2fe8b8a83d3 0x25640d182fd92b6 0x170a0d1c151005a 0x186c2da85190fb6) (w 0x1a7c48782410d8a 0x68c4b286b9028a 0xb44ac82fd02a2 0x7a4363432782a2)) (q (w 0x3cc34f83270abe 0xb40a280ab0dba 0x5440d189650d72 0x48c08e8772864f) (w 0x2ac01681a3064e 0x306401b402d82a2 0x1b2c25586bd059a 0xde5e286c718ce))) (q (q (w 0x1404223863711c1 0x254c2dc80370a86 0x3c406e890712c2 0x1f7451180ed114a) (w 0x24f201bc5670a32 0x358c13585fd0c2a 0x1ce44f7803712b6 0x146442688110fca)) (q (w 0x2ac3748567029a 0x241c4b08145121e 0xde0a8802d124e 0x229406e893512b1) (w 0xb449380ab01da 0x21345d941a382a2 0xdc0a6867b064f 0x2ac0d186e90ace)))) (q (q (q (w 0xb4493890712c2 0x18dc538403782a2 0x241c4b086e90ace 0x68c5ce89588347) (w 0x146457383268347 0x25621abc6e90ace 0x1a6c4ad83570596 0x258401b81a30cf6)) (q (w 0x5440168927120e 0x14a40608958806f 0x1b2c4ad85430d36 0x37458c82cd04b2) (w 0x184c55786ab07fe 0x48c08e893d1182 0x243c05580370222 0x25844718953028a))) (q (q (w 0x5440168927120e 0x2b9c70b8e50806f 0x1c6c3c3878d0ac2 0xb341b983390702) (w 0x256c6718e5b127a 0x249c4838953028a 0x3061e88151005a 0x19c42f84e508e1)) (q (w 0x1c944f785fd088a 0x288c3b087370a02 0x1e1c3c5878d08a6 0x1bfc1c287e30ea6) (w 0x369449e8e6504d6 0x243c06085b90c5e 0x3c406e8953028a 0xb451c854301c6))))))) (q (q (q (q (q (q (w 0x229450a84cd07a2 0x2ac35c86c701da 0x3060a8803712ca 0x157c4008a2d1595) (w 0x2f64135871b0f16 0x256c3178da5127a 0x30433f867d0d36 0x285451c84cd07a2)) (q (w 0x2ac07686c7114a 0x259435c8145121e 0x24f2060c151006e 0x1d9446084090432) (w 0x13343ec81e107a2 0x150c50a8505169a 0x1ae46bc88a50d8e 0x36e42c38a148347))) (q (q (w 0x23044ef842f167a 0x2e6a10cc543147a 0xd5e532840b1a62 0xd5c2af82190d8d) (w 0x1a6c51e895b1182 0x243c05580c10346 0x259435c88e3028a 0x2812060c151006e)) (q (w 0x1b1c2a181e90abe 0x256455188a501da 0x1a6c17e41a38d72 0x2ac06089590346) (w 0x3060a8803712ca 0x3040918a351279 0x249c055803712ca 0x2afa01bc151005a)))) (q (q (q (w 0x353c47085050a86 0xa1c3e787fd18de 0x259437485670c6e 0x256c67185b50d36) (w 0x341c35489590bfa 0x243c055803716a6 0x241c4b08953028a 0xb60a8802d124e)) (q (w 0x308c03584d708f9 0x3c40b085a31496 0x27343f787e50e72 0xc9a01bc5670a32) (w 0x25843418ae70dd2 0x159c4838aff0a32 0x1a844b281d71662 0x514487826b16a6))) (q (q (w 0xb4351893d0246 0x1732060c0ab02a2 0x302463f41a381e6 0x57442f873500e2) (w 0x127a0ebc1d5041a 0x27ac61b857d086a 0x230429481d71862 0x2a8c45280ed101e)) (q (w 0x25640d18927120e 0x2d4c13581230182 0x1a843518965127a 0x254c01686890d1a) (w 0x5140558151121e 0x10b416489c0805b 0x2ae1098ab31472 0x31ac3748539134d))))) (q (q (q (q (w 0x159c28c8ae7109a 0x19bc2fe8b148183 0x246c4a483f70d52 0x223c079834915ee) (w 0x70406089af0d72 0x129a0a2c02d12ba 0x24cc63686a912d2 0x23ec06089af028a)) (q (w 0x3062c8802d12ba 0x21ac3018971134d 0x233448d8c350d52 0x47407983491292) (w 0x23ec0e0888f0246 0x159c060802d12ba 0x23dc0918948828b 0x182429785fd111e))) (q (q (w 0x51449986a90d56 0x516060802d12ba 0x1b84266866f17ed 0x25244668c29143e) (w 0x1ae40888123023a 0x1ca44474151935e 0x3040a289af02a2 0x264a060c02d12ba)) (q (w 0x30601680c1173a 0x223a0a2c3490db9 0x30435581450a5e 0xe844a44145805a) (w 0x33dc304891b11ee 0x51449981c1111e 0xb44ae80c10d52 0x30429489928183)))) (q (q (q (w 0x1b6a060c02d0d56 0x211c28c85e306fa 0x6920a2c7dd1016 0x281c4ce41518d3e) (w 0xdbc06e85050d36 0x1b1c2a18a230d1e 0x1a8c4a481511266 0x69634486110c1e)) (q (w 0x108c46681d519dd 0x246a0ebc8fb147a 0x75c4ce83a104aa 0x37416685050d36) (w 0x6945218d1f111e 0x24cc36386c50a86 0x159c0a28a2302a2 0x1a24307860d0c22))) (q (q (w 0x1a8c4a486a1135e 0x14a410785ac834b 0x15dc28288cd0a86 0x365c0a287cf0abe) (w 0x1a7c19d815101f2 0x516307860d0c22 0x14b45698ba91b9d 0x83c67741d78442)) (q (w 0x15dc1f28bb683d3 0x223c09181e9119a 0x347c36282cd03ae 0x2a8c45781451266) (w 0x26bc4a481a51326 0x30434486a10d46 0x23ec308860d12ba 0x2bdc491402d805a)))))) (q (q (q (q (q (w 0x342c01640c1921a 0x26f42de8506828b 0x1f943ee870d1446 0x3cc34f81230a32) (w 0x1c8c38c809a834b 0x26f469d82bf097a 0x176c3ee87e10a8a 0x7dc2cb83ab04de)) (q (w 0x1c6c28c8a051896 0x108c62987b315fe 0x1a7c2b3833b0246 0x251204dc0f3147a) (w 0x17bc5f441e98a52 0x312c14289bc841f 0x3cc34f81230346 0xa16297887c8433))) (q (q (w 0x36a17eccad0e35 0x150c3938501088a 0x36e57a88750d8e 0x1b14215862b13e9) (w 0x14640948877064f 0xcb406d87cf139a 0x21ec44b88930ace 0x1a3c34686891722)) (q (w 0x38942f6869b0d42 0x17bc2f586af050a 0x36e0a286a3005a 0x14bc4498aa910fd) (w 0x17b4357828501b6 0xb42f585910bde 0x36e01685eb028e 0x1a244468b751125)))) (q (q (q (w 0x17ac35785f10a5e 0x18941968e768693 0x10c4195885086fb 0x20521cac1d503e2) (w 0x288c6168af501ba 0x167c50987f10cf6 0x349443b89f5072a 0xdf444986e90c6e)) (q (w 0x38fc63b88750a96 0x220444b888d0ace 0x1a8c350868b10f6 0xd24142852f0d5e) (w 0x51401685eb0d5e 0xb42f5814701b6 0xd26554897881b7 0x243419986871215))) (q (q (w 0xe5635186a11246 0x1a8400786cf12a1 0x176436d400f8d46 0x10ac45e83d10de6) (w 0x37bc54443e79602 0x52c17e868307ce 0x2b9c42687e50eca 0xbf609185670a32)) (q (w 0x18d423f86b30db5 0x136404c86771c2a 0x6fc42d844709aa 0xf4410b85010b3a) (w 0x10ac21988bd0a86 0x55c5838b010d8e 0xcb417e891d0d36 0x17b434d85eb126e))))) (q (q (q (q (w 0x1f7451187e50e9a 0x2b9c42689cd0fde 0x249409185670a32 0xe5400783491276) (w 0xc35086890b22 0x17bc2dc814b0d46 0x266016814501b6 0x83c0d28b551ca9)) (q (w 0x24ba0abc5eb0d5e 0x16a41a441a5981e 0x6fe5a7897905be 0x83c0f48157034a) (w 0x16e42f686af0132 0x1a8c350802d0bd6 0x26606d814b028a 0xc36e821908c1))) (q (q (w 0x36b449841578502 0x159c4cb420f8d12 0x3744da842f0a52 0xdbc1998b750a86) (w 0x1a241d0820f169e 0xa0435786a10d1e 0x17ac2f8815708c2 0x27720abc6a30d12)) (q (w 0xf442ed842d03aa 0xe6c7248bbb0706 0x3cc34f81230676 0x8661be86ae841f) (w 0x83c486800f03d1 0x17ac35786a30006 0x51406d809902ae 0xae4211400f805a)))) (q (q (q (w 0x14a448b8b69147a 0x235c485836f01ba 0x1a3c34480351232 0x83e2f586af0d42) (w 0x6fe35781bf1261 0x19ec538837b160d 0x2b9c45e884d1766 0x159c3748519172a)) (q (w 0x24ec4438529125e 0x1abc350893711b6 0x86452b81230bd6 0xb42f5820f037e) (w 0x6fe0a5868f0d16 0x24344928a57128d 0x2640ab800f037e 0x1a8c347802d01b6))) (q (q (w 0x34b44b0400f828a 0x220c2f785ed121e 0x264503895a8133 0x266007802d1106) (w 0x25840d18907124d 0xb42f8826b0742 0x1a8c007893d0006 0x249a06dc099028a)) (q (w 0x389c48389590d9e 0x24f401685ed12c2 0x243c04c81450d46 0x2bfa0abc00f01b6) (w 0xcec1cd809b0bb2 0x56a04dc5670246 0x22c03e80dd0eb2 0x9544ea837100ce)))))))) (q (q (q (q (q (q (q (w 0x1f9439c809b124e 0x39ec4ac85670a32 0x243c0ab895b1c4e 0x24f404c812301b6) (w 0x1a8c001800f12ca 0x17ac0a2868f0d42 0x17ac5bb400f805a 0xcb468289328133)) (q (w 0x246c4d38e271552 0x183c30885ef0bda 0x1a8c4a48099111e 0x26e4ae85eb0d52) (w 0x1f741c185db1a01 0xcec1cd81510f0e 0x2dd44d340db8246 0x267406d81bf0be2))) (q (q (w 0x1a2435189490136 0x257404c888f0d52 0x17ac00786110c1e 0x8bc40e400f805a) (w 0x2fea016c69f01f6 0x9a457f409b8252 0xcec04d40db8256 0x1124258802c828b)) (q (w 0x2b92016c69f01f6 0x174a0a8c9e90fe2 0x33120abc5cf04ba 0x68e2b48a2309ba) (w 0x19520dfc08d1519 0x9043c587611002 0x1a440ab420f8676 0x2a4c4f48d628433)))) (q (q (q (w 0x1de44e787ea845f 0xcec3d983670606 0x97634f826b0732 0x27142828c25106d) (w 0x1a7c15cca6b1446 0x19f445b838285bf 0x1d543e742fd8cfe 0xbf617e85050fb2)) (q (w 0x29e4224870308f5 0x17c434f85b50482 0xd2627985f88607 0xc6a1bec77b06c5) (w 0x38fc07a439584f6 0x12e456d40f58d22 0x102e31589ac87cf 0x31ac2688da11c81))) (q (q (w 0x27a43eb87f715b6 0x277c3bc8781139a 0x1a6c12080f306c6 0xe8c0fc86ed0ace) (w 0x2b2417181808863 0x324c54d873f11da 0x305c09386ff0012 0x79c24883c5077e)) (q (w 0x159c1d183df0092 0x2607480fb1cfe 0x1de44e689e907cd 0x1a7c1fe83690e06) (w 0xf6c4f681250676 0xb9c33a41278ace 0x137c2b0859c8303 0x35543e688f908fe))))) (q (q (q (q (w 0x111c548815d1372 0x1cc43ee87f10892 0x17bc2da82df14f2 0x269407981f90482) (w 0x1a7c4d7897f112e 0x26b2171c00f0746 0x1a243e3422d845a 0x25442f7852f0d4e)) (q (w 0xe8c34f89a505c6 0x17bc0c442e3801e 0x185452382e285cf 0x14a44cd42e38ca6) (w 0x291c606899a87cf 0x24ea171c60305c6 0x30b2171c2e30456 0xff634f80f303f2))) (q (q (w 0x146428280090c31 0x1d7c4e687d71ae2 0x1a7c40387fd100a 0x1bb41fe83f90746) (w 0x1fcc43644358ace 0x135427184f70b46 0x35b440d8620887f 0x1f5419f870d0f82)) (q (w 0x11242828a0f0fb2 0x9042da8a79088e 0x11862f780f30d3e 0x330a232c6030c29) (w 0x12461ed847b841e 0x128a24fc3a31102 0x129e34f85050bde 0x6242e189490869)))) (q (q (q (w 0x129c07d85ef0b6a 0x10d61d1869f0482 0x1f1422984e30065 0x251c29785530e16) (w 0xff421a888d115a 0x1b1c30d86290a86 0x39fc37685670d8a 0x251221acadf001e)) (q (w 0x17bc0c488a30fce 0x129c07980f9093e 0x1b14363861b0a86 0x330a253c3a30d3e) (w 0xcec1ed8aef143a 0x1b1c25389471b32 0x180c21a86a90d12 0xb8c00783a308ca))) (q (q (w 0x154c2718dc8886b 0x1a2436286c70066 0x391c35384ed1142 0x494229852f0c6a) (w 0x1c2c43f81e30256 0x2cc42b386ed0b92 0x180c4948933082e 0xe742da85ef0d36)) (q (w 0x2494135800f07b6 0x10d40d2893108ca 0x37820d2c65305c6 0x35c444842e38bde) (w 0x112419f89cd0ec2 0x29e405987790efe 0xe8c34f836304ee 0xfe412080490ace)))))) (q (q (q (q (q (w 0x602218c00f0862 0xef40b5418185de 0x200406f43bd8ec2 0x267c59087ef0fc2) (w 0x29e221acb0b0552 0x152421a82430892 0xd7c6168121022e 0x16d42f7869b13be)) (q (w 0x1cec16f8730886b 0x129e00783a301e6 0x4842a487dd1a71 0xff416f8a7906be) (w 0x1a7c07981f913be 0x17bc120800f0746 0x1da417144b18b6a 0x283c3bf85450f82))) (q (q (w 0xefc169833f06d2 0x111c22483a3078a 0x16d434f824114f2 0x2a3c17142d38bde) (w 0x1dfc50787c10a86 0xb4c21883630d06 0x1f744058c5b1372 0x1a7c16f82770eba)) (q (w 0x16d42f782410746 0x159c00786ed0962 0x316c50d8ada84ef 0x4ba169c61900a2) (w 0xcfc37f8a031926 0xd8c6cd8b33077e 0x186c17188070e1a 0x112423085430d96)))) (q (q (q (w 0x35c42da869f14f2 0xb7c3ae82410fba 0x10c62f7800f0746 0x19ca039c1fb00e5) (w 0xf4c02a44618c6a 0x1d9466189410fd6 0x283c3ec823b047e 0xcec1d1869f0a0a)) (q (w 0x313c0d2405584d6 0x340c16285d0834b 0x1aec2a986c887a7 0x28ac0fd88588963) (w 0xcc06e8453031e 0x1f0c25784e306fe 0x29b436385430aa6 0x21f448c89110d8a))) (q (q (w 0x29bc44f891b1ade 0x1bb419d8ae91176 0xd400785c90222 0x2a04344892316d2) (w 0x24346b782850d4e 0x246c485800f08ca 0x303448b8c4f0c06 0xf5459a41a5834a)) (q (w 0x36d225ac6d70da6 0x12444a244bd844e 0x254419d86548983 0x1aec3e144d98482) (w 0x13a66cd883c89bf 0x27a42b38d871859 0x64a276c5050f9e 0x1d7c552829b008a))))) (q (q (q (q (w 0x145457e87e503f6 0xc342b3824107f2 0x26bc6be40458be6 0xb8a2ccc9b512fe) (w 0xefc2cc8a390c36 0x1f043af824106c6 0x1f643868d9b0faa 0x2f1a2ccc69f0a0a)) (q (w 0x26944a388cb0b0e 0x317c08b85990f8a 0x6340fc8a3d02ba 0x1f6439c800f198e) (w 0xb20c6c69f0a0a 0x283c19f85990bde 0x22322ccc69f0482 0x6342cc89a50e52))) (q (q (w 0x283a0c6c00f198e 0x1f64386836309da 0x16a6376869f0a0a 0x2ecc1178c570d29) (w 0x26842f8863709b6 0x31ac2cd85a90482 0x2c342b386ed0872 0x1fc43e789e9031a)) (q (w 0x1f643868d9b1446 0x3c663869f0a0a 0x1a0c19f81ca831b 0x16640168a0f0c6e) (w 0x25ac4c985f10482 0x331c0c689971322 0x63634f8505001e 0x72e449852f1419)))) (q (q (q (w 0x234c26c813b031d 0x79c3af880110e6 0x28ac3f287e103f6 0x7642f2422f8a2a) (w 0x2c2c13681d995da 0x16d42f7822f13c6 0x8be4d786ef061a 0x62426cc61f14bd)) (q (w 0x254419d820f04d6 0x14bc117845714b6 0x37434f89af112e 0x3cc1fc80e901f6) (w 0x9042da882d088e 0x64c4aa422f8bde 0x4bc73e880704da 0x8bc51c861b05c6))) (q (q (w 0x16d40e5830d0dde 0x3ec34f800f0bde 0x90407983f901d2 0x28e436f89448397) (w 0x27ec4cd85f114b6 0x3cc34f81cb132e 0x224c49f894c8397 0x14645de829a845f)) (q (w 0x381c22b82d30326 0xc3431b804511da 0x17bc2da8491045e 0xfe407480fb0ace) (w 0x2512022c24101e6 0xb4e4fd849114b6 0x72c36685f5008a 0x6ba022c0f3001e))))))) (q (q (q (q (q (q (w 0x396c51c81ad059e 0x32520d6c6b90d42 0xf6c2e483cd109e 0x1e5c0d689a50ace) (w 0x1ecc46586ff03fa 0x296c4a3833b15d2 0x37c437785f10a5e 0x1144ce89a11322)) (q (w 0x110c0ca869f001e 0xfe407480fb01ba 0x154c2ad818d01e6 0x3c66381a50a86) (w 0x288c62f8da6808b 0x63642788470e72 0x72e21381a10f49 0x9b4417833f0605))) (q (q (w 0x16d4171812f0ffa 0x25fc4d7830d0be2 0x1ac435c89b51336 0x3c36586c70c36) (w 0x331c2cc82410d3e 0x166e7318303801e 0x269c4bb8e1104ed 0xb7c4238bb284ef)) (q (w 0x9de2b382770be6 0xb7c2d7c8250cc5 0x265c18685f30c6e 0x1b1c30d86b104ee) (w 0x3c36685f50d96 0x186c3588b8084ef 0x18dc2ddc6cb0d8e 0xc342b385f10b9b)))) (q (q (q (w 0x17d413b89a11322 0x331c0d2859b0d9a 0x25422cdc045001e 0x225c2f98189127e) (w 0x1b1c30d86b9136a 0x3cc34f85d38d96 0x3c66380450b36 0x17660228e63034a)) (q (w 0x17322fcc491045d 0x159c2f9800f061a 0x17d407985f905a6 0x63a169c00f0d9a) (w 0x232c43485c90222 0x296c4768e07128e 0x159c29785f10c6e 0x26844c88df1061a))) (q (q (w 0x176436685f505a6 0x694022859b01ba 0x128a022c00f198e 0x22d42f98a390c36) (w 0x9041b183c71162 0x109a169c7d90e1a 0xc3437783c703e6 0xb4c4d08991115a)) (q (w 0x22b22cdc7d90f5a 0x36022e6c99115ea 0x16a43ec88ab0e1a 0xc0a2ecc69f0a0a) (w 0x166c28285cd0a86 0xc0e0078cc70d3e 0x9042ec854304ed 0x9de0078303198e))))) (q (q (q (q (w 0x9dc4c88e7f1159 0x1140d2800f0606 0x6243d984d884ef 0x228c19d820f04d6) (w 0x14bc2f98a5b0313 0xfe445888ad115e 0x3cc07c80fb1bde 0x1a7c0d2804504ee)) (q (w 0x26d2022c00f198e 0x80c2d8427793fa 0x1aec2538dd711a6 0x331c34f86c70ba6) (w 0x16441f38559001e 0x27f42ac82770be6 0xc0e2ac8e630ab2 0x269c4bb84310bf1))) (q (q (w 0x186c2d74431801e 0x18dc2f986cb05be 0x129e00786eb061a 0x15640078cc70862) (w 0x15f43e244d98606 0x80c27c8c3113d6 0x251c5e9888c8b37 0x166c4658145185e)) (q (w 0x69418184d90a52 0xc0e022800f198e 0x267a26cc45d16c1 0x11c6eb85470fa2) (w 0x22d44d783e70fba 0x1b1c4fe82df0d76 0x112426885430b22 0x1a7c1698507088e)))) (q (q (q (w 0x16642a182770be6 0x16642a185d3001e 0x9de0078cc70d3e 0x1ce45e9873b1119) (w 0x1543ec89471b46 0x164434f800f0a0a 0x26943bb896f133a 0x9de0078cc704ee)) (q (w 0x187c55280071405 0xcf43af87c10c16 0x1f643ea84a3067e 0x1a7c2828a0f005a) (w 0x129a003c5f30482 0x3c21880070a86 0x1e9408b81a0800f 0x7ac2138b590dca))) (q (q (w 0x2f4c4a3402d878e 0xf1c016888d04ba 0x22b418686eb0be2 0x1c4ce896f1342) (w 0x331c0d2830304ee 0x12f2003c045001e 0x225c10a86c713d6 0x27ec4fe802d8ab2)) (q (w 0x15642c8800701e6 0x271c60a4277808a 0x1ac419e8c6285a7 0x187c3618a031aba) (w 0x1bfc169860b0c36 0x16d431b8d3504da 0x17e418685f30dd6 0xb7e1fc869f0482)))))) (q (q (q (q (q (w 0x2f4c4658145128d 0x9dc16f8df10b36 0x3c66381a50ab2 0x3cc4fd80e901f6) (w 0x9de0228591000e 0x22bc5e985f30311 0x9dc6f788b1115a 0x3cc07c80fb07f2)) (q (w 0x1a7c0d28045000e 0x2822003c00f198e 0x117408885bf05de 0x157c2c38b6113be) (w 0x28f445d8bc70812 0x246c66381f90182 0x17b400786ef1222 0x11649186a1123e))) (q (q (w 0x1a8402282850d55 0x2432022c9191246 0x2c41428a5b0786 0x244448d85ed008a) (w 0x247c00786ef1232 0x15a45e388ba808b 0x15f43e140b18abe 0x80c27c89eb044e)) (q (w 0x2f4c43e41898ab2 0x22ec0a28c2f121a 0x331c69989230312 0x35b20a2c529001e) (w 0xd6c4e6847f0892 0x15c42ba81791c2e 0x265408e87310e5e 0x1a7c6908d6b0e76)))) (q (q (q (w 0x244448d800f198e 0x8241da41798b6a 0x243441c88bb0313 0x1ae40bc887d17a6) (w 0x247c2f685290d3e 0x153a0bcc00f078e 0x45c25789e918ae 0x14145a687c30f9e)) (q (w 0x1a7c2a185550aa2 0x245c488891b198e 0x16aa13bc00f0dd6 0x23a16fc4e10b02) (w 0x157c42c83550a8e 0x13ac4f585ab041a 0x112422382df0f86 0x1aec0598249067e))) (q (q (w 0x22ec13b86c70d62 0x1a7c0f5880f0dca 0x14a4488891b198e 0x1bac1e385ed0b6a) (w 0x5e44918637001e 0x247c48c8145113e 0x30742a7408f922e 0x19043bc86b3139e)) (q (w 0xf6c3d98aef0166 0x21f45e9890d0676 0x5e449186eb011e 0x17b40a2889f078e) (w 0x1a7c02289170b6a 0x244448d800f198e 0x6b2022c919123e 0x23e35c86c70aa6))))) (q (q (q (q (w 0x248c5b483db0451 0x2ba445d8019011e 0x3c663869f0dde 0xcec44f89111236) (w 0x247c48c85ed121a 0x89c26f86c68033 0x245c10a855913d6 0xcec3d98bf90032)) (q (w 0x227c52d890d0886 0x3cc07c887d050a 0x1c488804501ba 0x1e0078cc7034a) (w 0x141a00cc13b02e5 0x1162248c7d1576 0x36f2047c70d1b09 0x1d6c3bc8369067e))) (q (q (w 0x2a943c28adc8167 0x35c20a2c3d704ca 0x35720bcc75d0fba 0x168c38e87fb011e) (w 0x1bfc47c8b6d0c7a 0x1a7c1af83fd1aaa 0x7e44ef81170242 0x109c1ea8e52811f)) (q (w 0x288c3d687f11a36 0x23c22485070fb2 0x31e2047c1f90d3e 0x63c42c41ad8422) (w 0x22ec35b81110453 0xcec57483db0b92 0x17f45234249921a 0x2962181c9b504ef)))) (q (q (q (w 0xd564d684af05a2 0x1aec35e862f1362 0xf141df86c70d96 0x24244bf89af0396) (w 0x23743d2435b8b72 0x72e0e58427086e 0x48408b89fd06b5 0x1d244ef835b801e)) (q (w 0xff42a185490bfa 0x1a7c00781f906be 0x1fc462f8e0e876b 0x288c09081170e72) (w 0xf0e2828b4d0fb2 0x1b2c16886bd1c99 0xd6c5ac8d5b0d8e 0x150c2a487490eea))) (q (q (w 0x24244bf89af0786 0x1a7c0fc835f061a 0x291c2b2800f0dde 0xc3437783b50bfa) (w 0x39b2168c00f198e 0x1a841adc6a70a5e 0x1543448a62876b 0x25cc29789510d4e)) (q (w 0x16e400789af112e 0x17f41da85fd07f2 0x17a202ac30305a2 0x69402a85fd1796) (w 0x45c0e54055800e 0x8b2168cb590242 0x8b6364862f07fe 0x1fc42128a4b1a1d))))))))) (q (q (q (q (q (q (q (q (w 0x186c33343038f4a 0x10c65038896876b 0x37b422ec5fd16e5 0xd6e2fe835a894f) (w 0x12f6316855b0d85 0x10c435080f306b5 0x15602a800701e6 0x1bbc3bb80b107f9)) (q (w 0xb2c14289170182 0x248c2fe86a10d4e 0x3c0d28055123e 0x1ac425a4055800e) (w 0x25dc37683c50d8e 0x1fc43df8c9c8163 0x68417c83010fba 0x25dc0c680b105a2))) (q (q (w 0x150c34f835f134e 0x48437683fd0a92 0x3c0fc89df022e 0x63425a40b18ace) (w 0x30635881f90dda 0x63621c8a4909a1 0xb441e280c10d8d 0x15240908117061a)) (q (w 0x277c058835f0a86 0x159c34f81f907fa 0x2c60c6800f0dda 0x2b7409284c70f0d) (w 0xf6c2e4826b01b6 0x6342b3822f0676 0x8fc02888908183 0x63434f85a9161a)))) (q (q (q (w 0x18bc1aa8c3e86b7 0x1b1c36586bb0d7a 0x150c2a485450e92 0x54225ac87b111e) (w 0x30b43e78a230836 0xf141df84b50a0a 0x3c37685670d3e 0x2b1a0a8c88f031a)) (q (w 0x23e4396812d08ae 0x1ac435d8c3f095e 0xd6c2a187490d8e 0xddc0c686ed0ace) (w 0x3c0a88049111e 0x1bb42b3869f14e2 0x2094333412d801e 0x72e0e581a10b2e))) (q (q (w 0x20a421385970ccd 0x2b6c3f287e10f5a 0x63437681cb00a2 0x3c663812c8397) (w 0x165c1da86c2825b 0x141421386b10a86 0x20a43eb87a50da6 0x1dfc3c08a6b13d2)) (q (w 0x4b419f83670ef2 0x1a7c4b981510c6e 0x17f43768567198e 0x972096c00f061a) (w 0x223c44081510be2 0x365c6cf889082a3 0x8fc02881e70eca 0x281427687d90f9e))))) (q (q (q (q (w 0x14142d48b0d185a 0x1a7c1df86c70a86 0x63400786ed0ace 0xd6c3d6853a84bb) (w 0x1a7c2828a050fb2 0xd6e02486ed0ace 0x37720e5c6370395 0x14643f085f10c6e)) (q (w 0x150c361861b0396 0x1bb42b3825d06b6 0x32520e5c00f061a 0x30b43e7841b13d2) (w 0x159c36385430a0a 0x5b212ec00f0dda 0x21401d81111be6 0x35ec0ab85191b9a))) (q (q (w 0x1e0422289cd0fee 0x1241b384f10ef2 0x1a2c0e5833f04ba 0x54429786a70d12) (w 0x1a7c05880c1025a 0x39fc2b385b9198e 0x1f0a058c5fd001e 0x1aec35e862f06aa)) (q (w 0xf141df86c70d96 0x355a060c8d71236 0x1fc421085a307aa 0x68417f83090f4a) (w 0x45c3a480c105a2 0xd7c2a185490242 0x1a7c0fc83fd13be 0x1bb42b385b9198e)))) (q (q (q (w 0x30648d818d001e 0x4ac64a824b108d 0xcec57483db0b92 0x30443e8973121a) (w 0x331c2fe80b1123e 0x3c37685670b72 0x1a8c4a640b1831a 0x25dc4cb8b650596)) (q (w 0x3822060c5b9134e 0x1bac186842518be 0x3252096c7390f5a 0x1f3c4f4812d0836) (w 0x264c4b586eb0fb2 0x7c10c86c682a3 0x141c6d38543088a 0x16e400781510a0a))) (q (q (w 0x1ac550415192d6 0xb2c0a841578242 0x1f720a8c1570bfa 0xad428c85350e3e) (w 0x264c19f8117140a 0x1934165815112d6 0x331c34f83c7078a 0x3c67d86eb0b72)) (q (w 0x141c24a8e1882a3 0x13a43c087d70a0a 0x211c20f851507ba 0x264c0d087a50fba) (w 0x16e4663869f12d6 0x72e00786eb061a 0x72c19f81171d01 0x55c0a882d103d6)))))) (q (q (q (q (q (w 0xc342dc8cc70d3e 0x2f2c4c9896b0dd6 0x1a441e94151801e 0x69c31780bd0d8a) (w 0x29c0e981cd07fe 0x156c2a9865b09ca 0x1ac44ed40bd91e6 0x106c43380bd0d8e)) (q (w 0x4b44f481d503ea 0x264c4b587d90f9e 0x27604e82e4817b 0x356c38c86371406) (w 0x106c00f86ff0dea 0x2f40968e0d03ea 0x2d944a288c9061a 0x331c2dc899312d6))) (q (q (w 0xf1c45583bf078a 0x2f651187d9001e 0x1bf415586370139 0xa0c0bf841b0e7e) (w 0x1c41b480c912fa 0x2f46a6833f022e 0x288c39c870d008e 0xf141df874f0fb2)) (q (w 0x331c617869f078e 0x264c4b5800f061a 0x2762b785730abe 0x107c6cd83dd1079) (w 0x288c3d6870d008e 0xb440f5874f0fb2 0x5442b9856f013a 0x1bac5e5896b1326)))) (q (q (q (w 0x1a7c2fe80c1061a 0x2c42dc800f198e 0x115c71d8514808f 0x145a04ec5f104da) (w 0x2f64a288bf0412 0x11c060c9fb1385 0x69400380550162 0x11c5e58916808f)) (q (w 0x15400381a50162 0x1e8c0c5886e808f 0x330c08889cf031e 0x233c29783db0b92) (w 0x269c6f6822f0012 0x1bb407983f901ba 0x14646ae8cf08013 0x3a407d8dfd0dfe))) (q (q (w 0x1bb42b380f307f2 0x2b6c5de82928163 0x13e028804f0086 0x133c573841b081d) (w 0x23b4058804f0a32 0x25cc4478637096a 0x159c07983f906ee 0xd8418685fd0dda)) (q (w 0x13e00783bf078a 0x18dc04e88ed0161 0xc3437685671292 0x17c41e6884e80a3) (w 0xfe444786370db2 0x21545b5801c8193 0x224042807b10a6 0x1a9c0b6868d0d1e))))) (q (q (q (q (w 0x1e5c064852f1be6 0x36c35b81110dfe 0x14457483db0b92 0x1a7c1ac83c5009e) (w 0x3ec07c80dd198e 0x159c07983f901d2 0x762fe800f0dda 0x213420f83eb06c9)) (q (w 0x1f9457387ad0e1a 0x14643ce82a70476 0x1a7c6fe86ff0162 0x3cc1fc80e901f6) (w 0x27402486ed0ace 0x25cc447804f8c6e 0x1bb42b380f306ee 0x13a028c00f061a))) (q (q (w 0xc3437685671292 0x1e8c4e78cc2809f 0x14402783db083e 0x331c004830d003a) (w 0x922004c00f0dda 0x247c43e828512e6 0x331c2b386ed0012 0x2607980dd001e)) (q (w 0x7666187891929 0x13e4a289eb0179 0x11c07980090181 0x1e02a8007034a) (w 0x263fa86230a79 0xd7c616881716da 0x106c39087711842 0x6342b3869f07ba)))) (q (q (q (w 0x11e00783bf078a 0x1c7442385970e0d 0x17c431b8c95149a 0x19ac2834051861a) (w 0x277c39787cf02c6 0x2cfc1e28afa80ab 0x11a058c9e9193e 0x6341e284191d0a)) (q (w 0x11e00783dd07aa 0xc243f88771145d 0xf7402382d10342 0x45c02a80b107aa) (w 0xd7c4ef85490242 0x1a7c00781f907fa 0x10d2023c18d0ace 0x24dc37789291266))) (q (q (w 0x3c0fc83771262 0x15a45e388bc80ab 0x24fc43f80550abe 0x7e421140559276) (w 0xf3c3b283b08163 0x18ec3ec87cf03e6 0x150c4138505185a 0x396c363861b056e)) (q (w 0x2f637786b91472 0x1eec2828d4f1b21 0x288c4e28c1d1372 0x1e8c3d289cf139a) (w 0x3062da869b083e 0x3265118c410d85 0x23d4413880b0c36 0x3041e88b610c6a))))))) (q (q (q (q (q (q (w 0x24cc2da826b017a 0x1a8435c830d1252 0x17cc34d800f0dde 0x10ea05ec9371262) (w 0x1eb441484250b2a 0x150c28287d90faa 0x211431a83d10d8e 0x249405e855f1596)) (q (w 0x1a8435c830d00aa 0x1a6c00786ef1276 0x15649b89310be6 0xea454e852f10fd) (w 0x168c6aa8d64817b 0x1fdc0ae8c5f0b3e 0x36e3d387ab0e66 0x133446c84b30d8d))) (q (q (w 0x1ae468d83d1108a 0x9dc02a41518d42 0x242c49d80bd034a 0x218a02ac00f000e) (w 0x31cc270857f153e 0x14a472d89fd055e 0x6220b6c6a10596 0x2e0c497417f8a52)) (q (w 0x1c49d80550313 0x2db46aa851880ab 0x1fdc2cf85a30a8a 0x3c43d187ab139a) (w 0x24a449981f902a2 0x63a0d0c00f0dde 0x22f45b08acb0392 0x209c721885b0c6a)))) (q (q (q (w 0x1b1c30d85431cfa 0x1bbc35086b91472 0x16d41358a5b124a 0x14bc52d8925034f) (w 0xc342f981a110fe 0x24dc00780dd017a 0x355403581608343 0x151426b8b6d08fa)) (q (w 0x1fdc525859f0b46 0x3c43d387ab0e66 0x14bc43f81f902a2 0x68449885fd0d4e) (w 0x1a8418689291266 0x24dc00786ef017a 0x1e8c54988f48343 0x2494485887f02a2))) (q (q (w 0x72429781a68393 0x37405e830d0be6 0x18d449b800f0dde 0x2f1c49286a11596) (w 0x6842af8569117a 0x694485893b00aa 0x9dc4984055800e 0x624003893b00aa)) (q (w 0x284a02ac0071276 0x16ea05ecc2d0cf6 0x2f42f881898a86 0x1bac18681f9110e) (w 0x6862b3800f126e 0x146028867d03c5 0x24942f883db04d6 0x21fc2978a5b110e))))) (q (q (q (q (w 0x3c49b86eb0342 0x17c414d41a18ace 0x109c37f8d5d057e 0x1d8c090814f084a) (w 0x38c07880370f56 0x1bac18681f9029a 0x216a01bc567001e 0x22f47038111031e)) (q (w 0x249447685f10b92 0x21fc2978a5b110e 0x24cc0d080dd006e 0x24dc375830d1252) (w 0x21fa0a7c567001e 0xe741d48925127e 0x7ac1e4812c8343 0x156428288a10fb2))) (q (q (w 0x29c42dd81170a86 0x1bac18689291266 0x7ac47241a7801e 0x156428288a10fb2) (w 0x187c6ee41c98a86 0x1c742138d5d0f52 0x27ac70d41cb8dd6 0x45c37f41cd8b5a)) (q (w 0x7340ea8b590396 0x1a6c02281a70392 0x2f2c6178931117a 0xc34494893310fe) (w 0x1bac04e85f10a52 0x73a04ec90b001e 0x1b640f1884f0d0a 0x2f4c49283db04d6)))) (q (q (q (w 0x17c400786eb013a 0x204c2f0409d9216 0x17c408b8513025a 0x20a430d8e1c825b) (w 0x126439a86cb18e2 0x4b45a6815d0a86 0x1bac18683c90782 0x17c400781eb0dca)) (q (w 0x35fa096c5b50d36 0x109c3d28e170246 0x1a6c022812d16b2 0x21fc5e581eb1262) (w 0x1bac18689291266 0x15bc48585f1001e 0x15dc45e84f91142 0x24bc04e855f0a52))) (q (q (w 0x7261048b8c834f 0x2742bb88bd034e 0x16ea04ec92f0a52 0x1bac1868def0ab2) (w 0x16c20d3c90b0be2 0x13540ea8c3118e6 0x88c526871d117a 0x69c5e9892507b6)) (q (w 0x14a400786eb061a 0x37ba0d3c90b0be2 0x15dc45e84f90392 0x221c04e81a70abe) (w 0x6840a7892f0a52 0x69449b800f00aa 0x36ea003c0071216 0x133426c40558ebe)))))) (q (q (q (q (q (w 0x53e17f8d5a813b 0x12b20d0c6391a55 0x11342ad84ef012a 0xd8469440958c5a) (w 0x69e5188362834b 0xcec1ed8a3106cd 0xe601c84a48393 0x31a20e6c23716fd)) (q (w 0x149424941cf857a 0x3f61fc80fc83a7 0x1ec210cc69d1039 0xe8459d422f886e) (w 0x64e1fc8192846f 0x353a124c39919c1 0x8d4533425d8d36 0x9de0798dfc846b))) (q (q (w 0x792155c6ef1889 0xe5c62141e58ada 0xade2918422856b 0x2fb215ec5211855) (w 0x1bbc35b42d183f6 0xd5621c871085cb 0x399208dc11b1d21 0xe6410743598256)) (q (w 0x68630681a0841f 0x30f21adc52313bd 0x9bc16a43618dd2 0xd9e34d8a7885ab) (w 0x1321d8c5ef1a69 0x1ba46a0404d8d3e 0xf363498c84876b 0x17221e9c69b18dd)))) (q (q (q (w 0x148c35f43eb8a42 0x106e34d8a76881f 0x381a211c52115d1 0x17b4169447d8dda) (w 0x7261cb81c885a7 0x334a249c2410ca9 0x10e425c4499873a 0x10e621c8d8c894b)) (q (w 0x36da1a8c5fd06a1 0x36540d24437886e 0x12b665484ca834b 0xd7a257c3991985) (w 0x1a74173435f8a42 0x124e1cc849285cf 0x72252cc6b0949 0x2f2421b401d8732))) (q (q (w 0x6961ae81a4886f 0x26d21aec3c31859 0x1a6c5a644b399c6 0x252434d835c896b) (w 0x16921aec003128e 0xf4468d44b98a96 0x1fa439b8c010f56 0x35545788a5d02ba)) (q (w 0xf0c2a588f9116a 0x17d40fc84350aca 0x25fc1bb83531336 0x17bc1d48045135e) (w 0xf0e007830d0d36 0x13743f48c8710e5 0x36c42d281090202 0x30b45118acf0fe2))))) (q (q (q (q (w 0x14bc0f9854b0a0a 0x12cc1e188971b1e 0x248c1bb89a50d36 0x14e45ce85f51336) (w 0x30021e1c00f0d46 0x2b4452e87e907fe 0xe3a259c90915e2 0x96408683ff0196)) (q (w 0x1a8c58c8b2d06de 0x234c25980cb868e 0x25cc44b83a91d2a 0x248c5ce899b0786) (w 0xf0e351800f1212 0x2b6454c81650469 0x34c4200416586ee 0x119c204816519c6))) (q (q (w 0x1a8c1a98a9d17d6 0x1c1e18165868e 0x115c22484ac846b 0x103c70b89cf1526) (w 0x1584398872f13ba 0xe740588d0903f2 0xf0e09185ef0d36 0x2774222845308d9)) (q (w 0x2a8c45a81eb1cc2 0x180c27986a70d12 0xada200c00f136a 0x16c42d581d50abe) (w 0x10262ac8bc51bae 0x102445a851b1cc1 0xf9c200830d008a 0xe744d783c31336)))) (q (q (q (w 0xf0e2f7869b001e 0xa5430d80c90eb9 0xdbc11c8693025e 0x32634d81071012) (w 0x1dbc21383c90605 0x1f3c51185650f5a 0xd7c2828c2d0fb2 0xc0e37781f30a96)) (q (w 0x266a1f3c25d1ad1 0x32445a8303097e 0x14bc5068653061a 0x16d42f783c3112e) (w 0x9ac4d789a50d36 0x2d32064c00f073a 0x273c1c1867f1c8a 0xc0e0fc8d090e5e))) (q (q (w 0xc0c4cd8ae30595 0x39c2181c9b50c4a 0x1fac14c8a4b00de 0x1ce44e787610ff6) (w 0x34242b0872f0e6a 0x266c2fa80b103f2 0x48c1ce826b135e 0xf0e18685f10ca6)) (q (w 0xa6433f806f1b4d 0x273c3b087eb0706 0x1cbc39a84571446 0x7ac4ec89dd0e62) (w 0xf0c2948409116a 0x48c18185f1061a 0x16e4007839d04d6 0x41c52143038192)))))))) (q (q (w 0x32418184308787 0x16b43168da88193 0x2542181c6c3044e 0x32600189230192) (w 0x323c7008d3d1bbd 0x100646f86b90d42 0xd741ab88d91a79 0x10044a686ef14c6)) (w 0x3c0fc8e95117e 0xd7646f86b90d42 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,7969862720892540469396),(3,1139509673046245463),(4,60487033815750567526978445582319091756),(7,139094127206464),(8,119860593524869),(10,68010305529033449633153048),(11,119860593524871),(12,7969817686545936883848),(13,119860593524883),(14,316951037621217647962356097065),(17,3434404604424254153563074486997713356115222534),(21,1416241615782932043631107450749210249950052372),(22,76776124611458923578245144),(23,69217681655484112213950488),(25,8744801651410700206278),(26,11274756136),(27,2821217149834015280210598737047838566073442325),(28,108313439338637),(30,8560316189676816998536),(32,564555368043046983271384285271),(34,19275915559570546300759161838915190789),(35,23111422060869828245437061394027027042586820026388),(36,4685909879624235917343),(37,127553549811736),(38,316932297389292598356305248281),(39,5131999340390024920793574959136798),(40,95792573233506212929666923060732688524153855316115476),(41,6378185216848137531824739544412514285349609876363106245214233),(42,130871274849564955372757030),(49,8412535052260882022553),(50,8892402627796626907281),(57,653661659592031801468912713732),(65,7674638256169058181253),(71,6428530769337043277791608581455742571581031797059708380192788),(74,1139536613564719249),(75,14966907014),(76,1253481),(77,38386641791565406776213535),(78,9408979023553633960110),(79,819754098428919829),(80,574467049602952806670441521288),(85,9408978994411341062297),(86,972877036053012613),(87,13245338775502938030142),(88,1967626490881175740369997511467028),(89,37634960748789269594256378677277289371893527265284),(90,68915449876284992429301785),(94,2596462899286431431996622913142804),(96,6428402032976554234431298200269779723534069414846619059560468),(97,15099961385),(99,1026913079789002789),(100,5152358492000205960596023627407380),(101,69217755496509101615317144),(102,1531345377126023188),(104,9224480046619869487251),(105,125732122414916735919751176),(106,14631461015),(107,1445708811263516697),(108,11437553313092724842521),(109,240212410371843603195308537809116532353332632818491412),(111,7261974186584418511328205823664160),(114,8560316189677420871812),(122,626473528533903912212226130070),(126,15717068780756244143063044),(129,2832442395853313397648931940276266453512192025),(133,6678405983748827086872),(135,98966516703367),(137,8052809885670516225224695043317785),(140,628942455813065196065067876502),(141,3246919721188786954265),(147,6428530764098564645722244889863460191030109262314261977399302),(150,12705632504724089472794038410743752251260612526635163446353940),(151,19275996696640531701629421660118761508),(152,38690312209625145355517990),(161,6678523082288150012038),(162,279804976653770172915364782121),(163,15570042904),(164,815249949449183366),(166,71282447736864191190079033402181492757),(167,122105677222655503727239217),(168,435603803933062204253788849303526845055001),(171,232759326963668706469139873799),(178,1148557005482795176),(180,54710128814497624928731188),(182,5172640919134905437027763909500980),(187,16510165145),(188,1029997548003765170004153368583),(189,16980590701),(191,9408965509455210078361),(192,1085497268139057319),(196,5131766580761493906987303331143728),(197,792320314347832162433081090065),(198,4685909892270431690805),(199,7969709596305985274001),(200,15571099801),(201,885524789128048197636),(203,6678482521300979605556),(204,16980025492),(205,6490688005465923810244328287346709),(206,703177750596666467320108105748),(207,16510754985),(208,34156249986663390040768556),(209,6916581478613943833437058046877713),(210,402911936814869317388206215161451030683666),(211,2596309380213084979247301817303060),(212,62870636581021727692275848),(214,972863841443676305),(216,544746211536186300568700092561),(218,9334975827192111595665),(220,1139531664957128864),(221,324020760296389846006423735119481955235769413093441542),(222,418462120584409463764223008789),(223,127554691555481),(224,2015385),(225,9335137994715203707042),(226,21269432945554720984623190829835665428),(227,792320315454636805756142477337),(228,2596462901098639416655118619508756),(229,36904332593751314262611697666987859281302610378784),(230,1139536611148849264),(231,4132561606655657517102),(233,106390194929469984247898137),(235,9335065917328211591321),(236,18777455061154225679514140223746678822),(241,316951037510582239310199111718),(242,106390158108042179712901137),(244,119309226213430),(247,26296719373020321737318425),(263,1400675013140848681),(268,93091014604860055328292869),(269,1139534413736198301),(271,972891881875767367),(273,38690312097027455539666975),(275,1013430876934627488),(276,534840877722461841837688946704),(277,2089201),(278,5132068668962635871980456785469597),(279,3689691126247949647876),(282,76471310355630285533143060),(283,11437260579116140453913),(291,6235476935654840655937),(292,4685927888524717457449),(293,38091501592240765474851433886927994557349373313030),(294,10773348927599370608644),(301,11437553318590417379350),(302,13134550210374361489413),(303,1026915284316102788),(304,1026919682631049348),(313,262460819745340580137078677510),(315,1992487067235100303366),(317,139104396026043),(318,95668787273862),(319,106115087261830),(322,119308286230552),(323,8377088291052830543897622483763287),(326,140204713033950),(336,92919202562076),(340,2531769444516546252675979575209085394022471273033167323140),(341,96718234970215894479208465),(345,125356876406952),(346,316951035850177090650483589142),(347,28412966746644428917776404),(348,69291141017151988659885056253248217108),(350,38387674854286573885956116),(352,402942841467277458721411719379899694497796),(355,1139548160853319900),(357,16510656737),(360,279807093712985204193801805841),(361,316947713075285790618017988644),(362,108210298305240162321702959),(363,6235576015947228176436),(364,1612345847780466735),(365,11437233557518980341775),(366,761166618121920564),(367,1013430876934627487),(368,122406174453919455710953476),(369,13134604257418381959204),(370,279803768798005835247582117905),(371,3984951614273644568617),(374,1107986125795221654),(376,140200686051488),(378,16108085391),(382,2231322575738395836056638811455508),(385,42208120934840041785201951633604599934),(393,138554639720574),(394,837766848812695697),(396,7121298998646541639825),(397,1085473625552068770),(399,1013416030373167263),(401,1085469776657326242),(402,14647012062339038109700),(403,76473782548135774956830879),(404,9335137996364538290321),(407,132502493905041),(409,1139546510713069736),(410,76775644847480476873851038),(418,262472305979671133941301526556),(420,1139543212245655728),(424,77078356084345643300225048),(426,32039855025575894636969988),(427,77078356160945324234653855),(428,3837319131931712348167),(429,28412966746631784064270356),(430,347130054786362665528926080632351109619732),(431,38689906309192431679307796),(432,314473646385385897519372435488),(433,11363464596172608667668),(435,31435797993684394429415444),(437,16576921686),(445,869287647687991453),(446,10367340416192292880404),(447,1416241616613740105815887617381304423477059604),(451,9372031486712591286446),(452,31435687268183406276821014),(453,104465886920854),(457,89767464909768833163198496),(458,9335137994714264248482),(472,33249186533935911046291494),(473,126035017979635242799349786),(474,314473646385385894220300279833),(475,316939248823444847516824272913),(476,9408852906269245431953),(477,1148555360040894670),(478,70618482840465232215549145319133724708),(481,135801834021017),(485,3434472669205577010997255577311417814017540102),(486,115461676862963292151210078),(487,32038784983802034472189980),(489,107606942200102012205072461),(499,3969676942344038108331938605814945811060113414),(501,38386973832963681417617430),(505,869299743725289634),(508,548888),(509,2596462902913208890840510437507104),(510,316941969976585270537650348057),(511,860288145685758111),(513,77075699505508196780597405),(515,125359158239381),(517,9335137999111840972962),(520,693273020434064477219409002513),(521,1026929028479910053),(525,32644834507279763912720452),(529,29319661151888348744663071),(532,13208377720715113586735),(535,1906774310310063547044108819439636),(538,784717044767007117996897069626881335648345730637405298708),(539,67798092028711659381631302289832058928),(540,2150158273491089234892741214019623),(541,911162558709727164256689332265),(542,887298196832829572),(543,22016299478033321699551119044259768711425359552532),(544,14631461010),(545,1868003),(549,1459221259950268420),(552,125358017388676),(556,25994783133581884581265412),(557,8892375592454162030727),(558,16510656665),(560,1085497268139327599),(562,1974455),(573,3726521556856243396649),(574,2576145827361938038853908814110737),(575,15053020595190753755202),(577,923326993851793540),(579,932334193106534532),(581,986377388634980484),(582,119860593524899),(584,38387121307832131422429225),(585,108209781782894749682122793),(588,2596462897471861935289383862403080),(589,8560316189676816892036),(590,17114734808),(591,450656118166951669994195591192),(593,844307751627136604152753627156),(594,1010274529195581993108338434110),(595,9076879074081830207509),(596,17114603673),(597,76473413554722347943174292),(599,1396149973036736553),(600,139104060399773),(602,250091696476377128146519113748),(604,106390194929467784754888733),(605,12544308436059123949573),(606,1139548160047816861),(608,4543710399779395500832915309633577),(614,1148557009710866622),(615,316941969976585270539126571030),(636,9335065933273478979741),(637,1080994217999302828),(644,626473226044136036480901701672),(645,2596435660676373745414097042931732),(654,8892393620597305114799),(661,1085491220019675289),(668,2015473),(670,128453091209504457738551344),(671,1860043827285901350),(672,11474451344426015637566),(689,119688342092277903713206338),(700,138553096519884),(701,2596462899286431431994423353262112),(708,77078356160942575187378334),(709,76473782543651418662248608),(710,17114734821),(711,140204713058533),(723,762606126775057607192803090452),(731,139654017376430),(736,12953452577),(738,1148543256016715800),(741,1139538814198784148),(751,14905446628856175190060),(755,13208364209914352427049),(762,1144046261780881473),(764,4868092775500028872614436569161752),(768,9335083925128846000281),(777,104465887043734),(778,1900727),(779,8560316189677488537798),(792,105015844151461),(793,76171219038349435975631020),(800,4685941417467823382590),(802,13503584177088541343790),(807,1387141674270367769),(808,139654017433774),(812,15053034108739421585474),(813,1008926177124515936),(816,911162558709727164258098741325),(818,16175112408),(820,106692426456441132325404720),(824,140204712665241),(872,95043279534748181232662125113079434413124022480044036),(878,92362802372633),(882,26599578017209840302194695),(883,125355601207437),(888,9408979014204631015586),(890,1769950938648330244),(891,128105319268406),(892,13208337185018053320745),(893,69219268129526992411328608),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,15385733114473745154116),(899,1878064822462644244),(900,792320314347832162433349648413),(901,314466089676631053209595994153),(902,3547445),(903,1416255228739326449763992827036602632985690116),(906,3318025),(907,3350793),(909,232759326963695736315254816790),(910,2596462899286320620911296640319520),(916,2089113),(921,3449113),(923,3514649),(924,3547417),(928,3318043),(929,8449424030210194456708),(930,3416349),(931,972865490979594373),(933,14093884491595489222687),(936,1008928926910234782),(939,92918933880856),(943,3547433),(944,3481897),(946,3547447),(947,128452426897000134244352014),(949,1783483730447679532),(950,1044931881915957381),(951,124825870961220765738262566),(954,14942340130748496445506),(955,17114832989),(958,1318510146938183532983522861252628),(961,980486596373007170792585642030),(962,2548009),(964,3137847),(967,15975159621799385645094),(968,5132068634805610955396496081731604),(969,9076667383459068919976),(970,1468220762757849127),(976,68010305529033451176714294),(982,3547457),(983,3252551),(985,3247018800930479292423),(987,3318085),(988,1540282755445891094),(989,1540279456911253511),(990,1945622117018779698),(992,3481957),(993,981897982156013608),(994,1026940575633997924),(996,138548264091780),(997,1900633),(1001,26296534901074886576562205),(1003,3514709),(1007,3449175),(1009,257518127749439373908791050262),(1013,11437373169657520111635),(1014,1080944183911415920),(1019,3514721),(1020,80273342496854),(1023,1085473623941316767),(1024,3481959),(1025,972865490711134341),(1028,99516809453721),(1030,3449191),(1036,1643850149081956356),(1039,626470506071564742569775824920),(1043,316946806270231605805400326182),(1044,3481969),(1045,1008886589873487968),(1048,810728206269186100),(1049,172882219891470141420303500869939073835049),(1050,279804976653788186214161260582),(1052,287228385649131817761157406740),(1053,1134994527540666500),(1055,93694961046367352297766943),(1056,174245675325580069713905900827891470868500),(1057,106113745019025),(1058,140204712902846),(1067,1031423831812767891),(1072,871548476862218111512295505951),(1084,13208440776057900425257),(1090,1612358493171130438),(1091,1080962875139153972),(1101,84628054247701536751951879),(1107,8892375602351109079176),(1116,711649014467035166),(1121,972878135564640391),(1122,689133764974657566),(1130,14093884491595690549279),(1132,17114833101),(1139,869295344269394065),(1140,609121814252479073479851925638),(1141,2596462900193014985622268521349152),(1142,38387453493345594139607071),(1144,316951037510568726310146203689),(1146,1612349146516611113),(1148,15053020599040051101762),(1153,981897982156251301),(1161,7221379694600490660604196099391556),(1173,227807566105550905620778090504),(1183,1499289),(1184,11437274090465718059055),(1206,76473413595259146729726109),(1208,21103786585559532746109741331061571601),(1209,15369429145),(1210,9371707185203189588094),(1212,1139546511518761141),(1216,5132061241018250108277651992379412),(1220,3456759796463128548495021526298933375638061060),(1231,465523892125557326703118934011255638245380),(1236,1080983771162443888),(1238,102266259734690),(1240,1144034165945630846),(1244,1540284404780949583),(1245,1139546507558846617),(1246,1387138925356941337),(1247,99517144998021),(1250,3416421),(1252,9408979023553701355727),(1253,1540300898059345990),(1254,3383639),(1255,3383607),(1256,12544240884268300181509),(1257,26598655675514100539138070),(1258,9335097462316812542088),(1259,231981141728482844655400983932343267865469223761395716),(1260,84628017358724685541613588),(1261,14093884496544566616126),(1262,26296719373020321737285652),(1264,11437535302542707580950),(1265,119687567288493311217205314),(1266,93694961032856553415680031),(1267,1860096054491103270),(1268,3383679),(1269,1139534415280054432),(1270,2596462894450396080603087229083670),(1271,693275741697817789794676293649),(1272,1134995623226376222),(1273,8302007698110253547656),(1274,869299742987010207),(1275,7969862721992052097160),(1276,1612349146718314566),(1277,14563409944),(1278,17114833116),(1279,1769641),(1280,98966314582056),(1281,262463237744544753136515039236),(1282,35062317171089653530542100),(1283,1876121),(1285,11437841544018766643222),(1286,14496546928),(1288,2892087),(1289,2596462902913688519698325548236832),(1291,123159798612008),(1292,1135039057156775977),(1293,2941271),(1296,1148518522240098454),(1297,3416405),(1299,128103306002456),(1300,123707206082708),(1302,1612420065218281510),(1303,555399311443214344427040748572495107866656),(1304,93394242224481038057799728),(1305,1974488),(1307,92919873962117),(1308,17114833132),(1309,1022577162761848144025352593430),(1311,6752283043033209102486),(1312,2629943),(1313,16577372308),(1314,8449478080004202184840),(1315,2089192),(1317,106390195001530327132381216),(1318,2596462900193605457090606491222064),(1319,15571026103),(1320,14497013929),(1321,139104396026076),(1322,2596462885684466236647276879806489),(1324,262470492037476332793191841836),(1325,1769655),(1326,12147990675),(1328,132504104714409),(1329,16980590685),(1330,1148557009710989502),(1332,855784546461016217),(1333,3416373),(1334,139104395829405),(1335,3579064702804680941597),(1337,26598877040946585889177620),(1338,1400671167065022486),(1341,38689205287875584846962705),(1342,824254950418931862),(1343,2596428234244067602451461721817108),(1344,17114661080),(1345,6641553030194527731764),(1346,725163659089330240),(1347,8892375584755768656008),(1349,725165861937872926),(1350,127554691555464),(1352,693275741697817789794676277265),(1353,3383655),(1354,14093889002891899527230),(1355,9335137999664684245200),(1357,1819512527466643500),(1358,2089176),(1361,139104999973021),(1362,89464680070542517336350758),(1363,8302007725051375820960),(1366,556719234295341803844733341544849883586564),(1367,12282405012),(1368,1085473624411127944),(1369,106114684526745),(1370,1860038329056813078),(1371,972865490711134353),(1372,93696436785893249061896230),(1374,2531625),(1375,1139536064815734952),(1376,1724930340235698198),(1377,21269757464108379263739997547835686920),(1378,1148524020133937318),(1379,316951037953344627276448981062),(1381,1148557009711120606),(1382,2596462902913098066241086680350758),(1383,139648580722783),(1384,125906363785389),(1386,93091568025198314727579684),(1387,1135007172259405847),(1389,12618144956902229598278),(1390,11437260579666835972134),(1392,9408979023553700946079),(1395,3514711),(1397,732891939054749636707565772838),(1398,732894659137843769623208861734),(1400,100617461932165),(1401,11437553318590417379366),(1402,1531277205525930013),(1404,68915449876284992362192921),(1406,316951037030912844700194488352),(1407,232759326963668714167399137302),(1409,871548175221081539510446325777),(1410,887308094182588581),(1413,1787965337157812228),(1415,9408979010906968473654),(1416,102767992528881949518528532),(1417,9076667379610442653856),(1420,12282405028),(1421,93696436785892698970439705),(1422,93694961046367352297668639),(1423,886458763938104515254779568166),(1424,14610298737421724516418),(1425,21269940117222110898395189687334731793),(1426,21269940112270350741253668589885849632),(1427,93392766444406249623814152),(1428,38386641647448567889256473),(1430,12282404997),(1431,819754092590473241),(1432,3894673308481768392368518821478425),(1434,38387490355314592152240172),(1435,84931761487178633566355488),(1436,1531332182986653716),(1440,257521150100958464220858728473),(1441,15385107028362761183300),(1444,217903743633599948705191215126),(1445,174245675589258824015186471433742116454425),(1446,287229897654938536393492840468),(1447,16980443356),(1448,92918933823575),(1449,864791195288018969),(1451,13023977846617617973310),(1452,21269432945554116374103402128552935444),(1453,21269432945554720837013209443140288532),(1454,16174735529),(1455,1531279404817907732),(1457,819740900598718518),(1459,693273020434118520414937350149),(1462,123314603042287727034376258),(1463,864783493203697717),(1464,138548934877277),(1465,16510681241),(1466,139105000104165),(1467,1900697),(1468,792320314938127972791786790944),(1469,792320313167218020417991344145),(1470,1400667868462891030),(1473,2089185),(1474,98966247776308),(1475,37887561966790434609303714521077227668),(1476,2596309380212937400788363063328790),(1478,76472860098334950895640628),(1479,1139516820744831124),(1480,1384601),(1481,115457138711697588155244575),(1483,2576138397908092222693037859717142),(1484,1482915),(1485,77078097798411661318832287),(1486,2015457),(1487,1843383),(1488,132506252026009),(1489,8264848494286016135264),(1490,8560158537849188262024),(1491,819740904289386517),(1494,1148524018724503697),(1495,139100369068205),(1496,1031432078955454612),(1498,12953321535),(1501,11437373172956055117849),(1503,9408965512753745215647),(1504,9335065917328144457780),(1505,16510656728),(1506,16980336797),(1509,1876193),(1510,108207125816601831556292704),(1511,215421516141055859897210675204),(1512,16510623897),(1513,15100993689),(1514,99517748977817),(1515,7969808689242353901701),(1518,100066162565253),(1519,212945636025492529259076435972),(1520,15571099672),(1521,12618009843965538787359),(1522,9335097462319832539309),(1523,108505778278851482113851423),(1527,1612349146718314534),(1528,9335115471767049961634),(1530,1080943079768596521),(1532,1842008535035191302),(1534,1148524020133961878),(1536,104465887043719),(1537,8458527408431780868292013197697044),(1539,1013430876934242399),(1541,12953321521),(1542,1974497),(1544,12148162581),(1547,38690312137562053356797984),(1548,725166955476254736),(1549,9076667379610442522774),(1550,11437373172956122243091),(1551,11437260579666835742739),(1553,106390195064580722116984864),(1558,316947712484917913868308840468),(1559,314463369556544345255868309524),(1560,1013428677307007135),(1561,62871780364728738858016908),(1562,869295344269385873),(1564,62870636594536924620849285),(1565,11437535302542707580966),(1567,981897982155882520),(1571,93696436884972440863948831),(1574,15237433991633413005337),(1575,16980517093),(1576,945879886487989134596308869167),(1578,1639371844329504817),(1579,14093889002892771942487),(1580,11437233557518913232918),(1582,12617982822367774367769),(1583,84628054252205136379322373),(1584,118758531121192),(1587,1139531664151838868),(1589,1720445434923409502),(1594,995401632333406357),(1597,12544308438262710738963),(1601,17281748935912820717339926705188536328),(1603,972864940955279495),(1605,14093889002892771704891),(1607,140204713058477),(1608,106390194929471083827011616),(1609,14905446628855839596585),(1610,14093889002892973293630),(1611,119860593524822),(1613,15975159621799385546774),(1616,16980476131),(1617,1026921332502528168),(1618,1384537),(1619,972865490711109768),(1623,96768366002312),(1624,123156644495414),(1625,21269940117222110898395189689482346528),(1626,139102717911208),(1628,972865490711117959),(1629,122408425186410819356295234),(1630,17281748935912820717348933904443293704),(1631,12282404885),(1632,74355690216367074399404166),(1635,92363339276341),(1636,14496219176),(1637,132506252460192),(1638,2015321),(1640,15237289858851003482134),(1642,1135039056150536257),(1643,1135039060378656865),(1644,1499225),(1645,100066900312118),(1646,13245041498890371907606),(1647,42208120627793732518467555644466962457),(1649,9408979013654204031144),(1650,2576140874391452949500700160737284),(1651,2941249),(1652,14093889002893241729086),(1653,140200685863071),(1654,140200685854873),(1657,871548476862200096563560718367),(1658,16510755045),(1659,2015461),(1661,28413003779749663887237145),(1662,869296993536811153),(1663,2109620680803662948188856632287240),(1664,12617969311017995788313),(1667,15100870713),(1668,693275741697858329887904022548),(1670,13826056343),(1672,107598678058756990325727277),(1673,42041906256327566090441352955113447444),(1674,2015401),(1675,15089914069593136472110),(1676,262463237560108839246212947972),(1677,792320314347832162433081147417),(1678,12987079838376353341469),(1679,16577372324),(1681,316941969902780279292264947734),(1683,316951037768791600552099635238),(1687,1337629569448714278),(1689,140204712927389),(1691,4685909891719199383577),(1695,174243349318581647217507659110908426584096),(1699,93091014622876103306788905),(1700,2150098843603716468584700197396484),(1701,12618144953603694714950),(1705,2292174757820739162940200808988716),(1708,125355667783704),(1709,14905446628856040955950),(1710,14905541226988472623148),(1711,139104060448925),(1712,1612356293946572838),(1715,1878054376833458205),(1719,262472608026645078914382602265),(1723,732894659248564768110910160904),(1725,1112516666678870180),(1729,11341840408),(1732,1134991228535906436),(1733,100617461932185),(1737,9298028290349524762676),(1738,89464347826477860678443013),(1739,227056936640562),(1740,9335079443514820132892),(1749,6490688005465850023271882746552343),(1759,9297848146915528572982),(1761,1044931881915941009),(1762,4560924392418039826201839283701726798888091654),(1765,855784545857036423),(1769,981897982156128310),(1770,1008905282778824725),(1777,810734804546076693),(1778,12148039828),(1779,13134604255219358924836),(1780,1013431976445870225),(1782,1080962876816883733),(1783,98966516727829),(1784,1026919681288339477),(1785,725163654659670032),(1788,125906363785385),(1792,139105000104141),(1794,6198795089199700967452),(1797,626465669999509048907883872296),(1798,8264965591174996852832),(1800,4685927888524717400084),(1802,1842008533156143110),(1803,15385107032211924385869),(1807,9335183037310225391812),(1808,139104798777573),(1809,15369429161),(1811,1843369),(1812,17114636457),(1813,1044949476047913029),(1814,1144000077460652053),(1815,1008892088639291413),(1816,11342430262),(1817,711654513232298005),(1818,106114214789265),(1819,1144000075715223573),(1820,140199812898868),(1821,103670111970456603439382566),(1822,9335137994716478873769),(1823,9335097462319832473769),(1824,3791284592382776957215190446336413071793381396),(1825,316941969902780279294546862111),(1828,423330540405769362423107320099912896659476),(1829,9335137994716478775460),(1831,16175005865),(1832,465523892186404555514073945283099405467652),(1835,16913334398),(1837,1148557009308385452),(1838,39880004246396683026209662867618709536),(1839,1013431975908999321),(1840,287228688692279494956382658585),(1843,8377402727822809016953555684614166),(1844,16912818200),(1847,83571340157015),(1850,135805055443113),(1852,76473782494092578488844447),(1855,38386973837479376276856861),(1857,1135007722082852996),(1859,871548477452536442068228317201),(1865,138554036125822),(1866,240186967199421528761920856084),(1868,125355667783776),(1869,16912818230),(1871,626470506108404183673712345112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc53289cf1415 0x3c0588d090abe 0x18d414644018246 0x10bc17e84098abe) (w 0x30fa17ec26b0246 0x2b2c2c3858511b2 0x2f8c47a88770c6a 0x1a843e789cd1526)) (q (w 0x1ae4531869b0a0a 0x1eec21483e6881f 0x1dbc3e087eb052a 0x1d943af89cd1526) (w 0x9ac3ec87cf0faa 0xd721f3c5b50d36 0x3c44081e90752 0x17ac3bb82fc86bb))) (q (q (w 0xbf6007839d148e 0xbf44fd840f144d 0xbf654e8a4706ba 0xf4c60e84491ca1) (w 0x27341e889191226 0xd5c51189c5139e 0x176c398872f14ca 0x15844ee88bb0bba)) (q (w 0x3a542008d090abe 0x1ae400780b103f2 0x48c46b80351236 0x7ac2a184b48163) (w 0xb2c44f89fd1232 0x48c05889171546 0xbf4486803510fa 0x1ae43508003001e)))) (q (q (q (w 0x1ca400382350192 0x2c600382350192 0x179a064c7f70971 0xd5c45d42359002) (w 0xaf217ece430abe 0x2ec435435d8d36 0x32442d1835509aa 0x1f7c3fb8c5f1396)) (q (w 0x213c424884d0e72 0x12c42208699079a 0x328c37382c5059a 0x15c1d485670886) (w 0x184c1e88c1700ba 0x43458c86ed03f2 0x3c557814b0026 0xd1c1c8827d0016))) (q (q (w 0x23aa02bc6a305da 0x9641ff88cf061a 0xedc58c805719ea 0xe44309823307a2) (w 0x3a541ad8111022e 0xd1c35183a903f2 0x15e00786ed0ace 0x18dc3e781890a09)) (q (w 0x17bc4498287061a 0x1a8c44685390d36 0x17600786ed0ace 0x111426a821f1cb9) (w 0x141c21d80890b2e 0x1f3c41188530a0a 0x22c431b828708fa 0x1bb42b3869b057a))))) (q (q (q (q (w 0xa1c3f78d1c8313 0x17ac0c489a1115a 0x362c29c852f0d5a 0x1bb42b386a300ba) (w 0xcd40d4405d801e 0x300403c80a307fe 0x254258810b187e 0x186c26a8aaf15a2)) (q (w 0x3474331843b10ea 0x11f43f7882310a2 0x17c41868637050e 0x1b3420b887b1126) (w 0x33d400786ed0ace 0x15c02e89730d46 0x98c697829480af 0x383458c83910472))) (q (q (w 0x330202ec34715e2 0x43470682ad0026 0x1a8c596836f1946 0xc3431b805d068e) (w 0x265c46489910be2 0x52c3518539173a 0x4c474405d8752 0xdbc651810d055a)) (q (w 0x4e1a386a3165a 0xea4617805700b9 0xffc309405d801e 0x23cc5788ad11c1a) (w 0x52c47988c90196 0xea4617805d173a 0x17602b86a3001e 0x15c02e89fb14b5)))) (q (q (q (w 0x2f202bc0b1000e 0x2f142a1843f08c2 0x1763128a5314da 0x208c03789cd133d) (w 0xb0c15f86631906 0x15141ea83dd079e 0x2f438e84270a92 0x17c4186863701b6)) (q (w 0x55c0ca805d129a 0xea40fc8435128e 0x3c37685670006 0x217202ec3531292) (w 0x2a44312867309ee 0x18d431b8739129a 0x152c68e80bd0ff6 0x1bdc4a3805d1146))) (q (q (w 0xd4c1d481f9086a 0x1bb42b389490006 0x6b442e405d801e 0x14e44a6863708fa) (w 0xaf445181070786 0x159c007869b0bde 0x1bdc5bb40798a5e 0x17602e888100f2)) (q (w 0x2f1416f89eb1ba5 0xaa203cc5590406 0x112422389cd1a96 0x114c08b81210f9e) (w 0xcc5a685050836 0x1b1c36285430c36 0x1a9c34485b50d36 0xc1a9860309e6)))))) (q (q (q (q (q (w 0x22fc03c88a303d6 0x2564a3800f185e 0x1bfc54d83c90395 0x1c7408b83d507ba) (w 0x28e37581eb06b6 0x1e9408b8e170551 0x4b42138b590f46 0x11437280a30ade)) (q (w 0x253418686eb0c6e 0x1a6c2da85ef012a 0x25240018353128e 0x22fc03c88a303d6) (w 0x2f2c00780c3185e 0x22044dd8bd0808b 0x1744a281e9008a 0x14642998344808b))) (q (q (w 0x2b9c282825d0da2 0x1e3451189c51c2e 0x17bc1c286410f0e 0x2644135869b0b6a) (w 0x48c1f583db1326 0x754603405d873a 0x1cdc57389d90a32 0x156413583850f1a)) (q (w 0x3c1ce812307b6 0x157c6f4885280f3 0x14640ea81f503d6 0x1e3439b8ae713b2) (w 0x14a403c826b070a 0x3c1ed839d00ba 0xbac4d6405d8246 0x9ec03cc6790ce6)))) (q (q (q (w 0x219c31284f70652 0x27644ed81f5132e 0x392439b884f0cf6 0x9ac1c2878d0eca) (w 0xfac1ed899311e6 0x16e4007839d0246 0xc02e8bcb0bfa 0x2604356405d808a)) (q (w 0x25630183530a5e 0x2a6c1a083af1599 0x4bc121823d0dfe 0x19cc17b861b0182) (w 0x23c431a86430cee 0xfac376812b024a 0x3c1ed839d0ace 0x17bc2da869b04d6))) (q (q (w 0x223461f84e31116 0x29b45e28095111e 0x1a2435340958c06 0x180c04a85291546) (w 0x15f42a885aa812b 0x9746888ce48147 0x1dbc3e0841d17de 0x1f5418587ad1526)) (q (w 0x141442887d90f9e 0x30c42a181d5041a 0x21dc0518c3f05be 0x223c1ce8129024a) (w 0xd642da869b04d6 0x30600783db0bde 0x114c5118b3908d9 0x3041c287e30f0e))))) (q (q (q (q (w 0x1a9c27986891c02 0x21d415e89fb1116 0x223434d85ef012a 0x3c1ed839d0006) (w 0x1743018b7704d6 0x1c0588057008a 0x138c5f28078812b 0x1b1413d8c3f0d22)) (q (w 0x2ddc43d8a6d178a 0xaf203cc6250c06 0xf6c2b386ed1a4e 0x25403c8875028e) (w 0xe743018b7704d6 0x15c022805d001e 0x20ca03cc0070162 0x2234449888b0bde))) (q (q (w 0x26043554095911e 0x25604a83530a5e 0x1d943af8dc50cb1 0x204c41385050a0e) (w 0x4c4320835907ce 0xc3437588790c6e 0x9ac34d85b50bde 0xe74447888d1126)) (q (w 0x82461840c187b6 0x21e446789a90197 0x1f3c3b28a93188e 0x9ac34d85050fb2) (w 0x88c06588ca81b7 0x36c4d087c50dd6 0x1b1c2a185510aaa 0x2542948bd10d12)))) (q (q (q (w 0x25600780c1073a 0x1bac2f8856700a1 0x1a143c740518c6e 0x18dc64a81e3109e) (w 0x9ac02881468183 0xf6c1ce8b771126 0x1e404a85fd001e 0x15c001804500ba)) (q (w 0x245a022c0070162 0x243409183eb181a 0x14601a86030c2a 0x2c6412c81311231) (w 0x184c13183d107fe 0x7e41ad81110722 0xd1c5ce89170ace 0x1bac46b80350d46))) (q (q (w 0x399a02bc051123e 0x7ac4ec872f139e 0x14a427c889f0c6e 0xfac4f689170abe) (w 0x15c48683db0246 0x22ec028891f0dd6 0x14601a800f185e 0x25cc48b835d1231)) (q (w 0x15e4868e0517a6 0x142202ec60316ed 0x227c15e89170412 0x246434483c30d36) (w 0x88c45d8a070d56 0x15c02e891f0dd6 0xd4028887d050a 0x1c1a9800f008a))))))) (q (q (q (q (q (q (w 0x129428a40458162 0x4944e689e90e06 0x107c4f687a30256 0xbfc68d405187b6) (w 0x1e6718804480af 0x24ea04acd971add 0x252058c9af19be 0xb7204ac33b0d3e)) (q (w 0x24cc35084010bb6 0x277439780951276 0x48c00781f91a12 0x29941e88d12812b) (w 0x33ec35086b90abe 0x254497899b0d3e 0x256007839f001e 0x32e44b897511a5))) (q (q (w 0xa82058c0b1001d 0x266c53784230196 0xcec1cb8e27012a 0x182403c8a471276) (w 0x8a03cc00f008a 0x27a40b186d30d06 0x1fec3f787390e1a 0xc2432f86570b46)) (q (w 0x1bb4023808f0622 0x7e41ad8121022e 0x102a011c567001e 0x11e36386cb0d7a) (w 0x23e271864b0ced 0x1b1c53686bb1ba5 0x25340238317011e 0xff445185430046)))) (q (q (q (w 0x18242b386ed1cfe 0x252412388df0006 0x3440d94095801e 0x21c3f68185069e) (w 0xb3c14f82a504f2 0x32e36482c9059a 0x288c3ef89b91c81 0x32c1e688471092)) (q (w 0x1bb42b385b90886 0x8b2065c111001e 0xab406589a101ea 0x8c48088cf147e) (w 0x30bc34f8609048e 0x150c3518b5d031a 0xd6c08886ed07fa 0x3c1d281f90ace))) (q (q (w 0x141c0458e2a8197 0x13742298a2310d6 0xd84563884709aa 0x159c3088c6b134e) (w 0x32c01188b081a3 0x6345ae80d1048e 0x1bb473f81f9012a 0x3c1d2869f0c12)) (q (w 0x1af471f89ac8047 0x32c204ac22d0d22 0x185466d40238046 0x95c51b40cb8b22) (w 0x28fc6e5813f1062 0x254156840504ea 0x47456040d191b6 0x228206dc56711aa))))) (q (q (q (q (w 0x36c2a588bd01a2 0x17b405e89310a86 0xb745ae8937110e 0x24942b386ed03f2) (w 0x32c011892f1266 0x272a011c00f0c12 0x34622988490fbe 0x1e402280231b05)) (q (w 0x184430787bc8047 0x33ec5dd802b0eca 0xc1ed833b0d3e 0xe7c09183eb06ee) (w 0x1cbc2ed8cd08057 0x2e340ea89d913ba 0x24cc45e852905ba 0xfac617802b125e))) (q (q (w 0x3c1ed8123073e 0x16f423c81268057 0xddc001837f1082 0xfac09586ed0ace) (w 0x21ec74f40db872e 0x176c56d40f5911a 0x92c3c387dd15ba 0xa04447824701b6)) (q (w 0x26c1bb800307b6 0xe5c1f5812b0676 0x18240a3800f1722 0x11403c80230056) (w 0x26c500887e8137 0xa0403c80230056 0x175c57e4023808a 0xb74531802b817a)))) (q (q (q (w 0x2d740cf89490d12 0x3c376856706a6 0x13ec24280d480f3 0x150c35e8bf10d32) (w 0xe44616863105d2 0x9e4600869b0546 0x93c4d0844300fa 0x297458c8df90fda)) (q (w 0xd1c351890115e2 0x22c42a5802a8137 0x25344d382dd0136 0x3c376856706a6) (w 0x40c3a1402b80f2 0x152c4ea807d010e 0x18dc2f680bd128e 0xac30a894905ba))) (q (q (w 0x1bb42b38a4706a6 0x38c4658800f03f2 0xb72015c6090196 0x25244a680798bda) (w 0x5dc30086a3128e 0xd4c025805d037e 0x11401186090056 0xe0c33f87908057)) (q (w 0x273c35486890bb6 0x7e468489dd0e5e 0xb740158123073e 0x389c4cd8353135e) (w 0x3c3048023148e 0x2ddc44b404b808a 0x1143048a470096 0x20ac22d865a8097)))))) (q (q (q (q (q (w 0x29744df8bc508a2 0x2d3425b80528137 0x7ac73081ef056e 0x3a6434d809b1156) (w 0xf6c1bb80030502 0x67c3448e011326 0xe7c1f58e270c12 0x1a2c71e8123001e)) (q (w 0x17b44c84053833e 0xd4c4c982dd0137 0x3c1cf83eb132e 0x21c37d40bd8246) (w 0x14c05e89d500fa 0xe7c1f586091c4e 0x3562029c123001e 0x2f602e881f06ba))) (q (q (w 0x1a6c1e182bd1161 0x2f444989a102ee 0xbe03e802e817b 0x2f44ea81cd0c02) (w 0x223205ec00f0c12 0x1e61a9888f00f2 0x94c24d80d11929 0x1e4297808d00c6)) (q (w 0xba03cc6ed0ace 0x2f403c89d5011a 0x14c0a3800f0c12 0xac1bb804b07b6) (w 0x11400786090046 0xae6cc89fc8047 0x1de2017ca9d1335 0xe0c1b485110a7e)))) (q (q (q (w 0x904135833b041e 0x24ec4a885b50bde 0x341c28f8a811246 0x133458740458d36) (w 0x76c3be83d1108a 0x228c18688bf078e 0x904699894d02fe 0x249430186a10d72)) (q (w 0x2f4c683890d12a2 0x22d41e388348097 0x26d4016833b04d6 0x11ea016c9231276) (w 0x14e48f88cf07b2 0x20fc41a83c71131 0xcec1078d3304d6 0xf1c699889e80f3))) (q (q (w 0x14c03c88bb1072 0x5fc0b6869b1a0e 0x105c301802d0d72 0x2f4c022804b17a6) (w 0xb6291851f1cde 0x11644b8a271501 0x30c44f585511361 0x1f4c46982090606)) (q (w 0x26d41868aa3116a 0x24ec4a889a51c42 0x1aa454086891246 0x17f44d2404b97a6) (w 0x232c3e9802a80a7 0x5fc48c8931061a 0x1ae430185fd1342 0x2f4c02586f700a6))))) (q (q (q (q (w 0x147c017802d008a 0xae01185210a46 0x148428f8a4f0981 0x2e8c0b7402d8746) (w 0x2324545813b1186 0x271412e80b2805f 0x90434f884713d2 0x15dc3a5404b8b6a)) (q (w 0xf1c1e881a680f3 0xbc09d88ab0716 0x187c02580791192 0xec4169826304da) (w 0x384431b830d128a 0x17ac30189970bea 0x1b3428f8241005a 0x14844c985231116))) (q (q (w 0x332016c69f0746 0x1a246bd86c7088a 0x288c1b482390d4e 0xcec257878714d6) (w 0x25cc2fe894507b6 0xe8c34f802d1322 0x147c48b892f1116 0x52016c5210a46)) (q (w 0x80c27c822713d6 0x10e444240158ab2 0x69c3bc83d51526 0x5443a83c70796) (w 0x12c03c8c5710ee 0x9b4133861d0c3e 0x18dc18683b105a6 0x1a9c30188930dd6)))) (q (q (q (w 0x90424f85ef0d46 0x147c5c2887d111e 0xb4683852307f2 0x30c4705402f8d36) (w 0x2f63e580228167 0x30c44f587a1009d 0x12c03c88bf0412 0xb4c1d8861f04da)) (q (w 0x25243758637061a 0x1a6c12084910bf2 0x1544363404b97a6 0x824059404f8d76) (w 0x27943c480788167 0x247c1ed80b31176 0x2f4c683804b121a 0x143c64d404b809e))) (q (q (w 0x1bac027c0c11026 0x24dc1ed826b11ea 0x12c4858925110e 0x147c05e85eb0c06) (w 0x2f4c68385210a46 0x8c015802d005e 0x12e5e5888c805f 0x743c5850d0469)) (q (w 0x268425786eb0c6e 0x17f41ed89191262 0x2f42f586f70c06 0x148c017804b17a6) (w 0xae011802b005a 0x25144cd8e111321 0x222c52d8a9d140e 0x124a016c917125e)))))))) (q (q (q (q (q (q (q (w 0xcec017ca930ec2 0x8a03cc7790efe 0x2a744a840b39cde 0x1de4017877e817b) (w 0x1a6c120802f86d2 0x19c449d40cb8676 0x2f463080cb124e 0xb468380b317a6)) (q (w 0x147c29185210056 0x12a402940b38046 0xb405980450322 0x8c28f85230a42) (w 0x2204708804a808b 0xb45c2887d173e 0x8c28f85230a42 0x1a242c5404b808a))) (q (q (w 0x1aac4f5860300a7 0x2f4c49e82210322 0x27ac02940b38b72 0x243c029c2210d56) (w 0x2cc35786031c22 0xb42dc804b008a 0x147c29185210056 0x221c5cb40b38046)) (q (w 0x180c094857707ca 0x22f42da85ef04d6 0x2f0448589250322 0x2f4c02280b3124e) (w 0x1484015802d0096 0x116011851f0a46 0x180c2fe805312b5 0x148c290802d0f96)))) (q (q (q (w 0xac02580450a3e 0x13c43c402b8046 0xf6c2f7826b0dd6 0x17f44bc86aa805b) (w 0x147c02e80458d5e 0xac28f8cb48097 0x147c50b402b8046 0x8c290802b0502)) (q (w 0x65a011c02b1c4e 0x264c4cb89d50136 0xd4c7138609011a 0x1c6a015ce4f0eae) (w 0xcec1ec8129072e 0x14e2f88294809f 0x8a04dc1eb02b9 0x2f600380b3997e))) (q (q (w 0x374c066cbcf07d5 0x3b407880031362 0x228c06688b481a3 0x33607680f10006) (w 0x146206ac64b1359 0x385c57383550ade 0x1f8c1c287870f1a 0x36e34d826b0bde)) (q (w 0x3c1ed89931322 0x37452185388207 0x243401b894c8217 0x2d4c00189511292) (w 0x319a01bc00f082e 0x1144280803f0a86 0x34fc23f410d888a 0x385208bc8f916da))))) (q (q (q (q (w 0x1a145a44121955a 0xb02092c1231682 0x1d4c3fd8b250ebe 0x1bfc52584db0a92) (w 0x49e092845706aa 0x4b61c187850529 0xce411c826b0be2 0x26d4186836f06ea)) (q (w 0xdc09183eb1246 0x42c20b80dd16a6 0x36520a3c51f001e 0x213c07e875f0be2) (w 0x18dc38e86d903e6 0x159c449830d06a6 0xfac09580c507b6 0x17d4440839d112e))) (q (q (w 0x42c0a3887d01fb 0x9320a3c51f001e 0x1e8c14a841f057e 0x1e2c4e787530ec2) (w 0x17c41ac83850dfe 0x9ac149415784d6 0x1d843d1842502aa 0x8e41c0878b139e)) (q (w 0xf6c1b783750672 0x265c5a98123061a 0x222c0f489171336 0x2f408585f5028e) (w 0x147c0078007082e 0x222a0a3c02301ba 0x11da0aac5230a42 0x18ac12f8031007e)))) (q (q (q (w 0x138c5ba86c506e6 0x1a9c06886890d1e 0x3743018a6d178a 0xd4c20b8b53019a) (w 0x15143f78a2e8063 0xfe28c84cf139a 0xfc2b28561022d 0x3c42f98121019b)) (q (w 0xc3409180e303f2 0x385439c889a81a3 0x48c28c803f0fca 0x9ac2f88126807f) (w 0xc34068803f0ac2 0xfac49189af136a 0xc42fa80370246 0x3c45a981f901c6))) (q (q (w 0xc1a9800f082e 0x21f451980fc8063 0xc60aa800f0062 0x180c0818e210d4d) (w 0x337443c4037928a 0x265c4c880fd84d6 0x48c00783db122e 0x40c2dc81568207)) (q (w 0xdc2fa8997061a 0x2d4c07183db0246 0x245c4cd894501e2 0xd4c00180311116) (w 0x8c0a38007017a 0xc60aa800f082e 0x13740644037927e 0xa6443988b50ec6)))))) (q (q (q (q (q (w 0x19c04481d503fa 0x4a40b8816f11a6 0xce409640c98222 0x40e404836f0472) (w 0x140422383550711 0x9ac34d85b507ce 0x281c4d241178be2 0x152c2678561022e)) (q (w 0x22d407b80e703e6 0x9ac2f880c90206 0x26d44a8839d061a 0xfe406e8923135e) (w 0x174007852f0296 0x8445b184ce8193 0x5c40ba811103aa 0x18dc23e885d0112))) (q (q (w 0x159c486894d0be2 0x12642eb871c8207 0x19c04481d517ea 0x4440b8816f0e16) (w 0x159c297839d07d6 0x8a445d411787b6 0xfac11182e50222 0xf6c08b8035123e)) (q (w 0x37406485670206 0x3c02e85f50a5e 0x19c0ea84988193 0x11ca081c17102de) (w 0x2644042844f0bfa 0x1f8c07e882b08a6 0x40c0888139026a 0xc342f882231192)))) (q (q (q (w 0x265c1ce83db04d6 0x32448b899b128a 0x3c003805d0bea 0xc4297802301ba) (w 0xf6c00e40c9806e 0x265c4978917128a 0xb846ad401d8a1e 0x40e1cc8145154a)) (q (w 0x1e2c3b085f10349 0xc3400e825b056a 0x264c0a583f90bea 0x266c4978945122e) (w 0x9244c8401d932e 0x25645598a0705ee 0x3a4455805d003a 0x266c4a2892f01f2))) (q (q (w 0x324290804b122e 0x760188023006e 0x22e2018c19b0849 0x4400d80171736) (w 0x2b2c3238649091a 0x161c24640118d42 0x6dc57080110806 0x29b45e28c8f0d42)) (q (w 0xa2c2e1822e802f 0xdcc1c2848f0472 0x226c0b085010b3a 0xce433f86850eca) (w 0x1cbc3e787ef0ffa 0x1464626871b0fca 0x15a4008401b8a42 0x3422040118abe))))) (q (q (q (q (w 0xce41b9869904be 0x16241e880110e36 0x1ae45e28a6d002e 0x3664786a10a42) (w 0x4643d80ed1139 0x217420681ff1865 0x2c9416884cd09aa 0x7e4377830d0be6)) (q (w 0x22044a3894d1ba6 0xabc16482cf19c6 0x396c2a1861b055a 0x2f143638a3911b2) (w 0xde35084170d72 0xde01b8ce3174d 0xc342f9870501a5 0x224c01480270042))) (q (q (w 0xe740918bcf111a 0x861bb8003001e 0x19c05d88f510d1 0x14840fc816113de) (w 0x23d44464027873a 0x18d417a84c3004e 0x2b2c1dd88010e6e 0xe042af878b0f1a)) (q (w 0x1ae404e83d10e36 0x1484007839d0d42 0xb3c1b983390042 0x396c15682cd0592) (w 0xd4c06e81951472 0x1484007822b006e 0x2c942988b6c8043 0x2364363861b0aba)))) (q (q (q (w 0x17cc38186b91472 0x3dc0f986ef061a 0x298c44688751126 0x314091812b111e) (w 0xc290800f0d72 0x1bbc068402786ee 0x3b445788ad1162 0xa61bb80030a42)) (q (w 0xf441c28a410061 0x157c381884504d2 0xc342f984cf019a 0x3dc07381f30dde) (w 0x298c44688751126 0x3c1ce86b9111e 0xa41bb80030a42 0x8ac01b8021004e))) (q (q (w 0xd5a010c521001e 0x74c2cf88bf0abe 0xf4421287ab0fee 0x374c377830d099a) (w 0x2f1435088df129a 0x1ae43638543097a 0x59444083a903f2 0x1c0078023174e)) (q (w 0xd5c46740278a42 0xf4400d855f0ad2 0x1a844d48901099a 0x150c25e8bc5073a) (w 0x28e430d86b90d8e 0x48c290800f03f2 0x58414586628037 0x273c3998829070a))))))) (q (q (q (q (q (q (w 0x10943d187a70f52 0x211456583d10c6a 0x1bbc18684cf0abe 0x48c0fc839d0d42) (w 0x37407880e30036 0x150c290800f0b1a 0x28e430d86b90d8e 0x21dc2c383568037)) (q (w 0x224c61f86ef1c86 0x12f42a1801b10f6 0x3c35c8bc50d8e 0x6e2c686a10a42) (w 0x157c2b483571c65 0xfa008c0110d42 0x3b445788b10dde 0x291a014c52103f2))) (q (q (w 0x6c0088029144e 0x16340b28003004e 0x3c01180210b72 0x1ca400e8521000e) (w 0x1a5c1b74011803a 0xf4c728400d801a 0x271457385b50bda 0xe043c3878d1446)) (q (w 0x133c1b985610672 0x247c72d86ef059a 0x14840078919001a 0x243401a891b1222) (w 0x1ae436385431472 0x2f143e184cd07a2 0x133a006c6a111b2 0x163448f86ef05fa)))) (q (q (q (w 0x227c3638543001a 0x7e407680e30246 0x59443e890d01e2 0x3c35c802301ba) (w 0x743508521000e 0x2a72006c01111ae 0x44006814b050a 0x25b451c400d803a)) (q (w 0xdba008c6b90d8e 0xa342af871b0672 0x196c2c4864707a2 0x48c5e28a6d002e) (w 0x1a8406e888b1c5e 0x1740078945073a 0x2f3200bcce3122e 0x1e2c14688010c6a))) (q (q (w 0x10341e883810b0e 0xab415784cd0672 0x236472d865b06e6 0x38bc0918bc50022) (w 0x264435080dd1116 0x5c3948ce3128a 0x8c6718945073a 0x74003800d122e)) (q (w 0x1aa2006c00f082e 0x374003800d0b96 0x333400e86a10046 0x2e1a006c01d0d42) (w 0x1b2c63386bd059a 0x462ac8aa3178a 0x1c00880bd174d 0x5e01180dd001a))))) (q (q (q (q (w 0x6e43e80ed113d 0x48c45780db1159 0x7607880ed01c6 0x1b1411c861b025d) (w 0xc2c347868906e6 0x30fc618820d10a2 0x1a2470084f30146 0x311a010c6030d4e)) (q (w 0x9e2bb812914ea 0xc3443c8ce70061 0x38cc01088930dd6 0x16d413589fb004e) (w 0x223443a869b0bde 0x38b41ed801b003a 0x3740088a29002e 0x3468385910046))) (q (q (w 0x32008c007001e 0x1462008c0111796 0x200457388f50812 0x38ca00bc78b0f1a) (w 0xe1458e83d1177e 0x48c456826b002e 0x1a8435c800f01da 0x11bc02a8812803b)) (q (w 0x130c240810d11ea 0x2b2c1dd86350992 0x17ac35086b90b06 0x1a6c2948a810c06) (w 0x5c58e402184d6 0xf9c0108e330252 0x1714449826b061a 0x17ac301801d111e)))) (q (q (q (w 0x164406e85291502 0x2e9c35c8aa3001e 0x28a400d8ce30006 0x1ae45518d0701ba) (w 0x1c00886a10596 0x11ea003c00d0046 0x378c5cf809f07ca 0x223443f8def002a)) (q (w 0x46683889710fa 0x156410a852b0955 0x1c3c0958382802b 0x4406e8014802f) (w 0x228a00ac51f0a46 0x24ea00dc92501f2 0x3e4456401d9c6e 0x124449b40219262))) (q (q (w 0x22bc00b4029805a 0x3a407d833b041e 0x9ac27e852301f2 0x2f9c47a40178bde) (w 0x2a0c4438b8d117a 0x9ac6068029002e 0x2f4c00d851f0b22 0x3e450040178042)) (q (w 0x5400e8017113e 0x3468380230022 0x2a7400385230a3e 0x662003c0070a3e) (w 0x2f2c011800701ba 0x2c444b4007801a 0x48c71c84ce801b 0x32008c0f303f2)))))) (q (q (q (q (q (w 0x8c30a809f148e 0x2d0a006c0070c12 0x107c02887a5088e 0xf6c37685670d36) (w 0x190c2a08940802b 0x1ad41d9401787b6 0x10843b5817d0f4a 0x1bb40fd8307182e)) (q (w 0x1144050401b8e7a 0x7fc04581b50106 0xbdc00d885109ee 0x37b400b8d5b002a) (w 0x6dc6f7819501ba 0xf6c37685671be2 0x2c2c19d8007111e 0x48c43f80fb0dfe))) (q (q (w 0x3c1f580c50256 0x17b40018023013e 0xfac091888f037a 0x182430a809f1be2) (w 0xe0078023000e 0xc1cb839f10fd 0x18240118615013e 0x2cc2001c007001e)) (q (w 0xc006401581e6 0xd52001c0231baa 0x14646808a4b0ac2 0x1e8c3d589cd0fee) (w 0x28442d2400d8246 0x1b1c1d685430702 0x4200dc421079e 0x6c1e888450abe)))) (q (q (q (w 0x54418482ff0cbe 0x163c25386ef001a 0x48c05886b90d42 0x388c04f8015165e) (w 0x3c420b8def032a 0xb74071800f03f2 0x8c0798933000e 0x213c6ad81ba801b)) (q (w 0x3d46f68c95002e 0xf6c1f5812b0dfe 0x1c14083970676 0x3a444783f91bde) (w 0x21fc34f802301f6 0xc52008c6ed0ace 0x6e1c682a3069a 0x4400ec615013d))) (q (q (w 0x37bc0068351112e 0x17fc2dc800f0046 0x5449d400d800e 0x34001401181e6) (w 0x291a001c0231baa 0x1c16e800d8bd6 0x5601180f31266 0x91c02785eb0039)) (q (w 0x3c003888f10fe 0x37540018de30ad2 0x213464a401d8046 0x1bb40a683df1bda) (w 0x54008893b16ba 0x378c2b4800f082e 0x24cc0038dd50006 0xe011801d01e6))))) (q (q (q (q (w 0x2d440018e27000d 0xe0038b91000e 0x4606e8aaf1299 0x5a200ac0b30005) (w 0xdd412a89470bda 0x42c00880151292 0xc1a9802301ba 0x42c0114011800e)) (q (w 0x17b44d240158006 0x26d416b837504aa 0xd4c01180dd135e 0x760038003148e) (w 0x864498d37132d 0xa64c88d371119 0x2754227807d0879 0x223a016cbb110ae))) (q (q (w 0x17b402089931a6e 0x74010802d0052 0x3746f280150bea 0x3c3048a470046) (w 0x3e00880070006 0x94c0728d0d0935 0x1804528817100c6 0x18246f2852f011a)) (q (w 0xc01180dd000e 0x3e0038e27001e 0x147c29185210055 0xe0038003001e) (w 0x168a003ca6b1805 0x53c212400f8cd2 0x982008cd5d0842 0x5614f876d059a)))) (q (q (q (w 0x2a6a00ec3091ab9 0x109a010c3c10792 0x356a00ec421003a 0x46008801d054e) (w 0x72200ec69d0b4d 0x324a011c3c50612 0xa6213842107aa 0x6c2015c5870519)) (q (w 0xcfc37f402d83fe 0xf8c1328adc8063 0xa6c55e8362806f 0x5cc0b7806701ba) (w 0x1065188d46807f 0x2baa025c33b1a8d 0x48c4f7404f85ee 0x18e127836c80a3))) (q (q (w 0x298419389f50d26 0xabc20a4083865a 0xe6401a409d855a 0xae323802a813f) (w 0x58a050c17b05cd 0x14744d640a386fa 0x1a4435e8e3f0646 0x492058c5fb0c4a)) (q (w 0x3f2059c3a104d6 0x15342d240bb87ca 0x31617c8424817b 0x312064c1e710c1) (w 0xc242ef40c587ba 0x2f2066c4270842 0x1bc5b340bd89b6 0x18e422a89f881a3))))))))) (q (q (q (q (q (q (q (q (w 0x841eb8b7881a7 0x33206dc775019a 0x36a066c7751ab6 0x60455840db817a) (w 0x11dc02c846c81c7 0x39e1d480b481cb 0x29f404ac5ff0129 0x149c079815c81eb)) (q (w 0x8e42d985d081ef 0x1d8440082950bc6 0xa5468c836481fb 0x436001892c8217) (w 0x325a08bc2b90e61 0x9428141218006 0x1fec39c80f102c6 0x492093c7f11446))) (q (q (w 0xcda096c27108ae 0x250a09ac2af0562 0x136c33041478006 0x53e6ae871c829b) (w 0x24120a8c605150d 0x75466541558006 0x5560aa88ee82af 0x17820aec3e11915)) (q (w 0x109a0b2c5e30f2a 0x10420b4c31103ea 0x1ebc0b2416d83ea 0x24c0d741659642) (w 0x325c00187c88127 0x5542458483090e 0x2ff402f8ac482ef 0x4243fc405f868e)))) (q (q (q (w 0x4f43fc417b8202 0x1dc3fc417d826e 0x7ec5bd407780fe 0xb14166838680ff) (w 0x16d4097417f855a 0x189c2e7412f84d6 0xc3402941818bee 0x6266b387f080a7)) (q (w 0x23d2086c10d1271 0x37c0b240af815e 0x30ec05740df9496 0x23d4409876504d6) (w 0x17c471d8518815f 0x9ac060416584d6 0x6362f8839d07b6 0x21243b2880d163d))) (q (q (w 0x1b520cbc6d5109e 0xee20ccc9e107b6 0x308c06f419b89ea 0x69e0fb8b0281bf) (w 0x19627b860700c9 0x62a0d4c0811871 0x1a04413418b87b6 0xf6c3758637032e)) (q (w 0xf6c1cf8424835b 0x222407588a8835f 0x141424a822e8363 0x35dc4c541b38a0e) (w 0x2b441f941b5922a 0x6f600188888377 0x1420dfc0031229 0xc5405f40518742))))) (q (q (q (q (w 0x148c5be8384817f 0x61c0e841cb8246 0x7365cc81d6830f 0x306a0e8c39905cd) (w 0x5540e141d38d46 0x2c60aa80b08387 0x210a01bc399006d 0x1bac0c641d78462)) (q (w 0x5b61d4816c831b 0x124a028c52500a1 0x1a6c70b41db8676 0x5161cc814483c7) (w 0x8a0f4c39919fd 0xe740c540238dd6 0x6e546801a8317 0x42020c3a30081))) (q (q (w 0x55407a40118dd6 0x2560aa809481eb 0x282097c5ef025d 0x148c72440a18732) (w 0x3361cb80cc83df 0x24e206dc1f301b5 0xe0a0f9c89501e6 0x2612101c33b03de)) (q (w 0xeac1c0420d8006 0x3c40af4215875a 0x317459040f180de 0x57e39b8ae70226) (w 0x1ca10fc32b1b85 0x2ed41c0407383f2 0x74c46842218676 0x89e091898c83a7)))) (q (q (q (w 0x662114c615129d 0x204c40087651096 0x389c490419987b6 0x2c4c13e8ac48457) (w 0x2f4c4a7422d827a 0x43405687c8845f 0x329c4f982490272 0x281c50c846b1346)) (q (w 0x8ac27984f50d5e 0x82425489b70a5a 0x8ce52d894e8463 0x268a118c52d0462) (w 0x26dc1158a071c22 0x22cc49c80f90952 0x15f42c085790aae 0x82411885b11cbe))) (q (q (w 0x8c65e9894f0a5a 0x1ec3e4810106dd 0x1aac104868f17ae 0x1f2211ac52d0462) (w 0x8d465389f30272 0x8c4355868f17ae 0x263209cc2090a5a 0x26cc11780bb0252)) (q (w 0x30c5038c0d1346 0x234425489b70456 0x186c07e40bb8272 0x18dc135830d035a) (w 0x18dc05740fd8be2 0x2c6c07e878a815f 0x65c4d186830bfa 0x9ac31b85f1015e)))))) (q (q (q (q (q (w 0x185a057c6eb07b6 0x2ba07ec46d0942 0x8ac05d88950186 0x1e340f1815e815f) (w 0x77c1ec82370f0e 0x2ce29180b308aa 0x21c403881f51979 0x9ac05988d10336)) (q (w 0x17ac4d181230a46 0x1a8454082cb131a 0x25ec4d580af136e 0x14a405d88950186) (w 0x582057c22b061a 0x1464033855f02ae 0x114c39b8ae708ea 0x148c1c281cb0f1a))) (q (q (w 0x26341ed826b0246 0x127430184f3136e 0x30c29480af1366 0x2be05d88950456) (w 0x311c1e889f10859 0x2bc4b180c3070a 0x2634115826b0b22 0x2be5ce86a1136e)) (q (w 0x2f2c4d988791345 0x1a844db822b181a 0x2bc3c58801173a 0x8cc05d8895044e) (w 0x29cc3428366815f 0x44408e81d28167 0x2be29480ae8177 0xa92061c5eb0c29)))) (q (q (q (w 0x11340c0412984ae 0x48c13582028273 0x17ac11441578d3e 0x55c02e889482bf) (w 0x21c46f98ab682c3 0x1eb43fb818b1a3a 0x1b64297884f109a 0x2254088870b0bae)) (q (w 0xf6c1ce83eb0446 0x159c29086ed1a6e 0x21c20c0c0af1332 0x1cbc46880511086) (w 0xe84626802700a3 0x258c135805d112a 0x148448289b30302 0x344db85671242))) (q (q (w 0x17c40af80af1332 0x33ac4b1400d9242 0x25ec4d5810302bf 0x19c0f44103936e) (w 0x606559816b05ee 0x335c1868dab1549 0x29ac3d2818112c6 0x444329810315aa)) (q (w 0x5146ad410383fa 0x1d74535836502be 0x22cc37f81fd0206 0x26ac06e80f901f6) (w 0x26dc19d869f12f6 0x5160fe816a8207 0x26ac07d870f0205 0x9ac10783830d3e))))) (q (q (q (q (w 0x2b5c01788950676 0x83c3f583830246 0x9ac34f8377001a 0xcec04f87b31242) (w 0xbe05789990a42 0x1fac14b80250365 0x1e044e787610fae 0x29cc1b487790efe)) (q (w 0xcec3d9826b0d3e 0x13741c98294804b 0x28644b18cd703f6 0x2b5c0c7800510e2) (w 0x2bc4cc85210222 0x14bc329800d1242 0xa5418781928207 0x23e4081415f852e))) (q (q (w 0x273c4e683831372 0x2fe4459815f0eb6 0x3cc07c80fb01d2 0xbc01280dd03e6) (w 0xddc006897b1356 0x27c3d9892104d6 0x266429089390676 0x281c4d1402f815e)) (q (w 0x55a081c9210482 0x904081889503e6 0x24844bd89ab005e 0x3a4a017c939013e) (w 0x148457f85670a5e 0x40e13580af1332 0x9044d5897b02c1 0x26dc1f089d682af)))) (q (q (q (w 0xcec4d584af0b1a 0x8fc12089a30476 0x35ec5b9416192f6 0x26e447c8501088a) (w 0x1e1c3c68a2315ce 0x7cc0748bf902c2 0x9044d185f702ae 0x1a7c4bd89ab0472)) (q (w 0x1ecc490802f1366 0x148449c833b013e 0x2b5a0abc0af1332 0x19c0818111028a) (w 0x17dc44a80dd1166 0x26f41b48af5052e 0x29ac51187611346 0x343c3878b041e))) (q (q (w 0xbc4d9869f06ee 0xcec04f892104d6 0x2bc4cc85211272 0xf142ef410382ae) (w 0x24144d587ff12c6 0x2b541de877e828b 0x22cc37f81fd028a 0x25ec06e80f901f6)) (q (w 0x76c01241458d3e 0x1de43bf8a930ec2 0x2b5c44a814506d2 0x12bc1c181110246) (w 0x1a7c1bb800d0206 0x2484135802f1366 0x24e419d809f0f66 0x55c05789990a42))))))) (q (q (q (q (q (q (w 0x3a41078024805f 0x9ac0ab802f0fd6 0x248405789990a42 0x9649c809f001a) (w 0x48c2b386e902c9 0x266429089b31cae 0xbe49085fd015e 0x9c55a805112c5)) (q (w 0x16344db85671a6e 0x26642908905005e 0xe84091826b015e 0x1fac38140279242) (w 0x78c4e7825d08fe 0x9ac398872f138a 0x8f4097402f8b6a 0x1e0c32283e90612))) (q (q (w 0xb6441087991536 0x1c0c37a86ff1616 0x1dbc3f583850bc6 0x16d413589cf1526) (w 0x14142c989d880a3 0x1ff41e9847f1c2a 0xbc07880510f9e 0x48c2b485670ac2)) (q (w 0x14840928455025a 0x16d434d83a104d6 0xa5430f8c54805f 0x206c54d823d0b86) (w 0xe1438186ff05b2 0x1d940f1880101e2 0xd04397875b0ffa 0x1f943ee87e10686)))) (q (q (q (w 0xbc28c8aff156a 0x9c4d1869b0b6a 0x26ac09183a1025a 0x2bc4cc852112f6) (w 0x9e490826b001a 0x170c14a815f18a9 0xe1416c8a9b047a 0xd043b288010dfe)) (q (w 0x2bfc3f287e10686 0x9ac4bd89ab0a32 0xf4c3ad869b004e 0x1f3c05789990a42) (w 0x3449087fd04ba 0x41c588402f8b6a 0x2146c440f181ba 0x40e1b781710696))) (q (q (w 0x1f3c07881110a5e 0x9c44a89a30d36 0x2bc4cc8521004a 0xbc1a18818824b) (w 0x14844bd812515fe 0x97413580af1332 0x16d400689210ffa 0x4ac1c4402f9346)) (q (w 0x3354616412588ae 0xf40f889630c06 0x321c03d887113ee 0x42408088b30f92) (w 0x268c34d80dd020e 0x40c0838b710a5e 0x44456b84530a5e 0xbc4e68ab50a2a))))) (q (q (q (q (w 0x94013889506ee 0x9ac4d185b5024a 0x2664290800d1242 0xde428c402f815e) (w 0x26dc3748e3b0262 0x14bc02e8a9d1366 0x266429089a3005e 0x2484135800d015e)) (q (w 0x2252017c027112a 0xbe0178027140e 0x1e8c3f780db1165 0x7c056805103fa) (w 0x15842b2897b1356 0x28341ce856911a2 0x1a6c20b805d19ae 0x17f44d185b5024a))) (q (q (w 0x9c44a852f0d5a 0xbc2b389b70d42 0x34490826b004a 0xf605789990a42) (w 0x288c3d687f101b5 0x41c07888b30fb2 0x20ea028c97b1356 0x1440818111007a)) (q (w 0x335c2fe89a30d36 0x14bc02e8a0d0d5a 0x9401388950a42 0x15a446885610aca) (w 0xbc2b389b70d42 0xe7420b80af1332 0x33b44b140259242 0x159c46889b7004a)))) (q (q (q (w 0x9c44a802f0ad2 0x8b2012c0af1332 0x296c1a38bfd02ce 0x68c57a40278d46) (w 0x22cc46888710a96 0x7541098207043a 0xbe05789990a42 0x26cc013893905e2)) (q (w 0x2d32013c025129e 0x253a01ec69f074e 0x50a028c02505e2 0x4346c9834700be) (w 0x4742a580ed007a 0x82c10b88d11166 0x248405789990a42 0x22543668025129e))) (q (q (w 0xd1c3c9403d83aa 0x944a786a3021a 0x1aa42fe89a280bf 0xe9c0798c830482) (w 0x21c450c807100be 0x225402881d5007a 0x266429083f7004e 0x1a8c0068921015e)) (q (w 0x9e012894f12c6 0x152c08e8c1911a1 0x3cc616835b12e2 0x159c290869f074e) (w 0x75405789990dd2 0x85c0d38870807b 0x152c4e688b30fde 0xd1c05d84cf0a32)))))) (q (q (q (q (q (w 0x14840ea803d021a 0x258c012894f1242 0x9c4db86e90ace 0xf605789991366) (w 0x21c4028c90511cd 0x14644e687ef034e 0x148408683470176 0x2bc4cc89b30ace)) (q (w 0xe341318e3a80bf 0x36e1fa89b30d46 0x36c081c34d0631 0x1ba400689050a32) (w 0x1484079897110e2 0x26cc02f83a70ace 0x78446883f51242 0x944a780af1332))) (q (q (w 0x36c08180ba81b7 0x24140f088d107ea 0x1484079897110e2 0xe9c05789990ace) (w 0x26cc012894f00be 0xfd418c40db9242 0x47405d88d1069a 0x25c443880db06b6)) (q (w 0xf402f83a701e6 0x258c4908521120a 0x26dc2b38025129e 0x2bc4cc89b3004e) (w 0x94028894e807b 0x3fc297800480a3 0x17e2978802800b 0x230a002c0050f91)))) (q (q (q (w 0x2ee012894f0a5e 0x22ca002c05f0009 0x137405d800514f6 0x26dc374805110e2) (w 0x1605789991366 0x1fbc0f288e710e1 0x4ec28c88d1139a 0x148448280050222)) (q (w 0x26dc2b38025129e 0x1605789991366 0x3c2028c3f514d1 0x288c4f483d119d2) (w 0x1fc43f78613155e 0x774691859f0222 0x22cc2a5805111a2 0x1484086834717aa))) (q (q (w 0x2bc4cc89b70ace 0x144017800480a3 0x26dc374803d112a 0x2bc4cc89b3004e) (w 0x11944b18025129e 0x253a002c025129e 0x8a2013c02508ca 0x1fc0c9402f804a)) (q (w 0x5e414d803d834a 0x201c4e287ad0ebe 0x379c07980fb01d2 0xe8c34f85210166) (w 0x3a401e40518482 0xd7a01ec3a301e6 0x1bd421b871300e6 0x1cc53f405f8e06))))) (q (q (q (q (w 0x23e43ba87171ab6 0x1e043eb85050a8a 0xf402f833f06d2 0x2bb414d89b904ce) (w 0x1e943ae87dd104a 0x9041d1869f0a42 0xc340288449088e 0x15140d083b0807b)) (q (w 0x74282833d1a32 0xb8c30f8a2314d6 0x17e34f8241138a 0x1ce0698a1b1371) (w 0x1fe1d181a50215 0x1fdc28c80c904ed 0x1fc3ad8763139a 0x3a427f8b0b13c6))) (q (q (w 0x2714171861f00be 0x1a7c290803d14d6 0x112422382410746 0x76201ec30d00a2) (w 0x16d401e826d08ae 0x344bd89ab1346 0x266420b8cd7004a 0x9c4d9830d015e)) (q (w 0x17f449080050746 0x28845968e82807b 0x4341a389b711a2 0x2dc46164051929e) (w 0x2abc44a80dd020e 0x9c66b8521023a 0x944a7810d082e 0x266400281e70ad2)))) (q (q (q (w 0xea444a405f815e 0x2abc1e88107084a 0x44a03fc10d0c26 0x1d1c6df40b38752) (w 0x22542978211026e 0x1374438807f0166 0x1eb439c87ef19e6 0x1f944e688b31642)) (q (w 0x14642a2854b0a92 0x15a40f3805f099e 0x268c34d807300a2 0x14844bd89ab0bfa) (w 0x266420b8cd7001a 0x9c4d9830d015e 0x253c01e80051242 0x1dd40a7403d804a))) (q (q (w 0x3c26d84d71846 0x225430f83a903f2 0x17f429786631346 0x18dc14387ef1046) (w 0x14844bd89ab14b6 0x335c012894f001a 0x159c49089b3061a 0x1420b803d1332)) (q (w 0x1601780af004e 0x12006c52f0031 0x1824002400f9cd2 0x15243d580cc8033) (w 0x2d3439b856507ae 0x48c4ec82b713a6 0x7e41af83a50a42 0x335c74d869f01e6)))))))) (q (q (q (w 0x26644bd89ab12c6 0x26cc0078005015e 0x21c40458ba4804b 0x26dc2b382b703ee) (w 0x7bc1c182631c52 0x253c19d81230736 0x25ec4d580250186 0x1a7c00280af1332)) (q (w 0x268c00780f30032 0xadc0ea8220804b 0xe6c4db81ef0ace 0x258c4a78e290246) (w 0x268c01282471c46 0x2664290897b1356 0x3cc34f8005015e 0x85c71a4025801e))) (q (w 0x22cc3f781a710e2 0x28143dc854b139a 0x3c079869f0a42 0x2bc4cc8567000a) (w 0x9c0918e9a804f 0x395c4d9800f000a 0x198032 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2072663),(2,16912810071),(3,1032474637598514405937420509204),(4,60487033815750567526978445582319091756),(6,824246703410585736),(7,16912146456),(8,8194885799887981708993058002346016),(9,8412539555860442218648),(10,71637415128336662732808358),(11,316951036920110765473664483375),(12,1135039060445421621),(13,609136624036531743403814297736),(14,93091014604860055328464916),(16,14905446628856040898589),(17,314471832996512338944708681748),(18,1135039054204297269),(20,67132504475162457479010545106352939040),(21,1148557009375322271),(22,66497340275412816878534801),(24,14942159966420623998980),(25,8744801651410700206278),(26,11274756136),(27,11437553313092724973609),(28,108313439338637),(31,294030552683186613554590097408575626616868),(32,2596398512802681696328759917281321),(34,139104328810677),(35,1139543211641258146),(36,4685909879624235917343),(37,93091014622876103441031209),(38,316932297389292598356305248281),(39,732914002061840731765096128550),(41,89464679908407982143356964),(42,130871274849564955372757030),(43,6490688019974324958245132823814169),(46,1974425),(49,99517749108905),(50,132507124441233),(59,689131017068421206),(60,1391667813886107689),(65,76473450290563068531589279),(71,1085495067438088367),(73,6383294111765882896529),(74,626466878998967003452074614941),(75,14966907014),(76,1253481),(77,693273020766173422891324063764),(78,1144019320927789214),(79,92362802389045),(80,9335178456732904366121),(81,1785000614852978234564148115701768),(85,9408978994411341062297),(86,972877036053012613),(87,2064609),(88,9335183037310023884969),(90,68915449876284992429301785),(94,871548477452536439868466921501),(95,515039277629059442638784151688),(96,2596462900193384051108131906183206),(97,1499241),(98,792320315454636803556515323936),(99,1026913079789002789),(101,3726494534708589043732),(104,693273020434118525363209576453),(106,8892407117650882560162),(107,1445708811263516697),(108,11437553313092724842521),(111,267919558579647036085195581954671338669600273016045600),(113,72846488539925426851881096),(114,1044953874766004359),(115,68915449876284993033281561),(122,626466878998967000702624440470),(123,84628386293605060221018134),(126,8560316192426804510918),(134,1474612),(135,98966516703367),(139,46694265088808418820520336228482359316),(140,628942455813065196065067876502),(141,3246919721188786954265),(144,139102852333772),(147,106691098178248142907187205),(148,8560320671284265549957),(152,38690312209625145355517990),(154,1080966726785761424),(156,132506520928461),(163,16980033590),(164,815249949449183366),(166,911162558709727164258098880589),(168,1085473624411111560),(170,163),(174,14093889002892771680311),(180,792320314938127971692274982929),(182,84628054292737532555853841),(187,9798992004),(189,815235655193903190),(190,824242854582845526),(191,1144046812073926821),(195,67102393593621030745907342),(196,1589824000681746461),(197,792320315454780923692930375697),(198,4685981953161528008745),(200,15571099801),(203,2596462902913688551205928337596454),(204,888879638519099131930285105174),(206,703177750596666467320108105748),(207,16510754985),(211,871548175221081539510446268433),(212,62870636635070971340005509),(215,792320315454636803006826545177),(216,702645110525304853),(218,6004187504678473161947400724856840),(220,1139531664957128864),(221,8449478085502700003490),(222,16979787800),(223,16979918888),(224,2015385),(225,1139543212245508265),(226,21269432945554720984623190829835665428),(227,792320315454636805756142477337),(228,2596462901098639416655118619508756),(230,1139534413736353945),(231,4132561606655657517102),(232,486444288784637993),(235,106113946345617),(237,13209201877794769248297),(262,16980410468),(263,1400675013140848681),(266,11437256077716543168534),(268,93091014604860055328292869),(269,1139534413736198301),(271,1044941227764777105),(291,6235476935654840655937),(292,4685927888524717457449),(303,1026915284316102788),(304,1026919682631049348),(313,262460819745340580137078677510),(317,139104396026043),(319,106115087261830),(341,96718234970215894479208465),(345,125356876406952),(347,28412966746644428917776404),(355,1139548160853319900),(361,316947713075285790618017988644),(362,108210298305240162321702959),(365,11437233557518980341775),(366,761166618121920564),(393,138554639720574),(397,1085473625552068770),(399,1013416030373167263),(401,1085469776657326242),(402,14647012062339038109700),(404,9335137996364538290321),(407,132502493905041),(409,1139546510713069736),(420,1139543212245655728),(433,11363464596172608667668),(437,16576921686),(445,869287647687991453),(451,9372031486712591286446),(453,104465886920854),(458,9335137994714264248482),(472,33249186533935911046291494),(474,314473646385385894220300279833),(487,32038784983802034472189980),(489,107606942200102012205072461),(509,2596462902913208890840510437507104),(511,860288145685758111),(515,125359158239381),(521,1026929028479910053),(549,1459221259950268420),(552,125358017388676),(556,25994783133581884581265412),(557,8892375592454162030727),(558,16510656665),(562,1974455),(574,2576145827361938038853908814110737),(590,17114734808),(593,844307751627136604152753627156),(596,17114603673),(599,1396149973036736553),(605,12544308436059123949573),(614,1148557009710866622),(645,2596435660676373745414097042931732),(668,2015473),(670,128453091209504457738551344),(689,119688342092277903713206338),(700,138553096519884),(701,2596462899286431431994423353262112),(709,76473782543651418662248608),(711,140204713058533),(731,139654017376430),(736,12953452577),(778,1900727),(779,8560316189677488537798),(793,76171219038349435975631020),(807,1387141674270367769),(808,139654017433774),(818,16175112408),(878,92362802372633),(888,9408979014204631015586),(892,13208337185018053320745),(895,1823994134176776196),(896,3318039),(899,1878064822462644244),(900,792320314347832162433349648413),(902,3547445),(906,3318025),(910,2596462899286320620911296640319520),(916,2089113),(921,3449113),(923,3514649),(924,3547417),(928,3318043),(930,3416349),(931,972865490979594373),(936,1008928926910234782),(943,3547433),(944,3481897),(946,3547447),(947,128452426897000134244352014),(969,9076667383459068919976),(982,3547457),(987,3318085),(988,1540282755445891094),(992,3481957),(1003,3514709),(1019,3514721),(1020,80273342496854),(1024,3481959),(1025,972865490711134341),(1043,316946806270231605805400326182),(1044,3481969),(1057,106113745019025),(1107,8892375602351109079176),(1122,689133764974657566),(1130,14093884491595690549279),(1132,17114833101),(1142,38387453493345594139607071),(1148,15053020599040051101762),(1153,981897982156251301),(1173,227807566105550905620778090504),(1183,1499289),(1209,15369429145),(1212,1139546511518761141),(1220,3456759796463128548495021526298933375638061060),(1238,102266259734690),(1246,1387138925356941337),(1247,99517144998021),(1250,3416421),(1252,9408979023553701355727),(1254,3383639),(1255,3383607),(1256,12544240884268300181509),(1257,26598655675514100539138070),(1261,14093884496544566616126),(1267,1860096054491103270),(1268,3383679),(1269,1139534415280054432),(1278,17114833116),(1279,1769641),(1281,262463237744544753136515039236),(1283,1876121),(1289,2596462902913688519698325548236832),(1297,3416405),(1302,1612420065218281510),(1305,1974488),(1309,1022577162761848144025352593430),(1311,6752283043033209102486),(1313,16577372308),(1314,8449478080004202184840),(1315,2089192),(1317,106390195001530327132381216),(1318,2596462900193605457090606491222064),(1320,14497013929),(1321,139104396026076),(1322,2596462885684466236647276879806489),(1324,262470492037476332793191841836),(1325,1769655),(1326,12147990675),(1328,132504104714409),(1330,1148557009710989502),(1333,3416373),(1334,139104395829405),(1337,26598877040946585889177620),(1346,725163659089330240),(1352,693275741697817789794676277265),(1353,3383655),(1354,14093889002891899527230),(1355,9335137999664684245200),(1357,1819512527466643500),(1358,2089176),(1363,8302007725051375820960),(1367,12282405012),(1368,1085473624411127944),(1369,106114684526745),(1372,93696436785893249061896230),(1375,1139536064815734952),(1377,21269757464108379263739997547835686920),(1383,139648580722783),(1390,11437260579666835972134),(1401,11437553318590417379366),(1402,1531277205525930013),(1404,68915449876284992362192921),(1407,232759326963668714167399137302),(1410,887308094182588581),(1420,12282405028),(1425,21269940117222110898395189687334731793),(1427,93392766444406249623814152),(1428,38386641647448567889256473),(1430,12282404997),(1434,38387490355314592152240172),(1435,84931761487178633566355488),(1445,174245675589258824015186471433742116454425),(1447,16980443356),(1451,13023977846617617973310),(1453,21269432945554720837013209443140288532),(1454,16174735529),(1455,1531279404817907732),(1462,123314603042287727034376258),(1463,864783493203697717),(1465,16510681241),(1466,139105000104165),(1467,1900697),(1473,2089185),(1476,2596309380212937400788363063328790),(1479,1139516820744831124),(1480,1384601),(1481,115457138711697588155244575),(1484,1482915),(1487,1843383),(1488,132506252026009),(1494,1148524018724503697),(1495,139100369068205),(1505,16510656728),(1509,1876193),(1513,15100993689),(1518,100066162565253),(1519,212945636025492529259076435972),(1520,15571099672),(1527,1612349146718314534),(1541,12953321521),(1542,1974497),(1544,12148162581),(1547,38690312137562053356797984),(1551,11437260579666835742739),(1553,106390195064580722116984864),(1558,316947712484917913868308840468),(1562,869295344269385873),(1575,16980517093),(1576,945879886487989134596308869167),(1580,11437233557518913232918),(1594,995401632333406357),(1597,12544308438262710738963),(1601,17281748935912820717339926705188536328),(1610,14093889002892973293630),(1611,119860593524822),(1616,16980476131),(1618,1384537),(1619,972865490711109768),(1623,96768366002312),(1625,21269940117222110898395189689482346528),(1626,139102717911208),(1628,972865490711117959),(1629,122408425186410819356295234),(1635,92363339276341),(1636,14496219176),(1637,132506252460192),(1644,1499225),(1658,16510755045),(1659,2015461),(1662,869296993536811153),(1667,15100870713),(1668,693275741697858329887904022548),(1674,2015401),(1675,15089914069593136472110),(1676,262463237560108839246212947972),(1677,792320314347832162433081147417),(1679,16577372324),(1691,4685909891719199383577),(1700,2150098843603716468584700197396484),(1705,2292174757820739162940200808988716),(1709,14905446628856040955950),(1711,139104060448925),(1712,1612356293946572838),(1765,855784545857036423),(1807,9335183037310225391812),(1808,139104798777573),(1811,1843369),(1829,9335137994716478775460),(1844,16912818200),(1850,135805055443113),(1852,76473782494092578488844447),(1859,871548477452536442068228317201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2566788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x644b185ed048d 0x14844d589b3004a 0x6600280af1332 0x9600c8b5d0009) (w 0x2bc4cc85670625 0x21c2013c0050032 0x2bfc0fb8263065e 0x48c1cd8027056e)) (q (w 0x64012894f0676 0x2664290800f01e6 0x11c2007c005015e 0x19442db844509c6) (w 0x18cc34d82ef0a0e 0x19c5588a451346 0x3044196890502b6 0x1f7439c8a230b82))) (q (q (w 0x148409187b90fca 0x26dc2b380c3129e 0xcb40578999148e 0x18c4d582dd0bd6) (w 0x434002819f0d1e 0x2ddc44a4019801e 0x3c16e85eb0032 0x268a00cc9ab000a)) (q (w 0x234012ca450bda 0x22c0124027920a 0x27343f781a710e2 0x9c44a81230f72) (w 0x253c2b380191366 0x241452380c3136e 0x43405789990a42 0x1400782dd0bd6)))) (q (q (q (w 0x34dc4db40199356 0x185473486a1129e 0x17ac05789990d52 0x26ac002800f05ba) (w 0x432002c01912c6 0x144c6400f955e 0x79c2b683fa8033 0x21c094402587be)) (q (w 0xbe4778842804f 0x1ba41fd867b1859 0xcc44c78acf1316 0xf4406e8433175a) (w 0x7742a588ef043a 0x22a44c1802f118e 0xe4237403d820e 0x1fdc2d084d50172))) (q (q (w 0x262c3748c95109a 0x16c030805d013a 0x5cc4c78acf027a 0x77401e851f153a) (w 0x260c017854b118e 0x4243fc81071152 0xf440808077043a 0xbc0e68018805f)) (q (w 0xc6a017c21d085a 0xe619683950566 0x1744448b750169 0x15442aa8c96807b) (w 0x26c0f58b3680a3 0x17e02e89b480b7 0x2b72002c0030009 0xbdc21583d1041e))))) (q (q (q (q (w 0x247c1358249013e 0x1745038b911342 0x1ca402f805d129a 0x43402289b280bf) (w 0x296c02e852f00be 0x144c540458a5e 0x6401c843280bf 0xe6086805f1732)) (q (w 0x2ca2030c0031365 0x231c4a1898f03ee 0xfc41f7800510ca 0x32c4c2406387da) (w 0xcc4031842c80e7 0x17c0aa84330636 0x83c25740398072 0x1de10c898880c7))) (q (q (w 0xe203fc3250ac5 0x6f400c40398a4e 0xe60228039010f 0x2a9c04b8059114d) (w 0x27ac057405989e6 0x1647108616811b 0x14a430180af0d4e 0x14a40468ccb09e6)) (q (w 0x260c001899880b3 0xe602f803900b2 0xc0a38073037d 0x313c23286dd01e6) (w 0x9840a840598032 0x18ac13f800b00fa 0xcb43018353002a 0x11a4071401596ba)))) (q (q (q (w 0x17e1968679070e 0x6402f86250029 0x1644ff86030d9a 0x67c001836a802b) (w 0x16400a801900e7 0x6200ac045010e 0x18544a183a1007a 0x6201ec6a90d12)) (q (w 0x194202cc8ef0106 0x1574032848905e6 0x29841b781ab044a 0x16400c8b4f0c52) (w 0x1a3c01e891500be 0x303452386a91306 0x21c00286031466 0xe40228015021a))) (q (q (w 0x544c58061002b 0x9bc16a87668033 0xe61f182db0c86 0x190c1378c510ecd) (w 0xa201ec3e305b6 0x42014c0c51ab6 0xc49040459976 0x2c9c00e4059922a)) (q (w 0x186073810c80bf 0xcf41df83d50081 0x224102800c8083 0xa4018801c801b) (w 0x260a00ec7ab0f02 0x255a018c8890322 0xe7401a40658006 0x20e090857880fb)))))) (q (q (q (q (q (w 0xd2043caf91229 0x2d5c2cf40358742 0x1b1c29b80828113 0x20a046c6b911b2) (w 0x362041c5530ab6 0x2f8204dc84f0eca 0x354c2bd409d8c12 0xf6c31b86ed002e)) (q (w 0x187c12282d2802f 0x9ac02940af8612 0x2a4c3fd80de80a7 0x1ba431b872f0e72) (w 0x26e04d8b928167 0x43205ccb2d0219 0x26fc08640bb86e2 0x316084810c8187))) (q (q (w 0x432064c2530219 0x96408640cd868e 0x36658c810c81a7 0x43206dcbaf0219) (w 0x52408640e392f2 0x2d605a810c81cf 0x432074c1190219 0x2b408640f18666)) (q (w 0x4065c7810c815b 0x2c12081ca430219 0xd4c087410786a6 0x42e68f810c8213) (w 0x432087c1cd0219 0x297408640138026 0x46673a810c8227 0x43208eccb50219)))) (q (q (q (w 0x5ec08641238376 0xbe017810c824b 0x432094cabf0219 0x11242834087810e) (w 0x5cc03d8124821b 0x1ec3fc412b82de 0x1d1c0b7817301fe 0x3fe0848cb880f7)) (q (w 0x4260a0813f0ff1 0xcec1c180371a91 0x133404686e2806f 0x263c1b586b90de2) (w 0x387c5ba408d91de 0xf8401b412d8bee 0x8fc11d839b15ba 0x65c3748982806f))) (q (q (w 0x260a097c3d11796 0x4ba09bc6e91796 0x18dc2f8826b0736 0xbdc09b8662825f) (w 0x1b1430d812f0856 0x200441485e30d02 0x18dc4c680370f16 0x259c4c3868906d6)) (q (w 0x17c414080c704d6 0x4be14080c719ee 0x33d409bce211319 0xa04063812f1316) (w 0x2f2c4c2412f937a 0x4fe477837a827b 0x389c48a80cb0279 0x23bc4c6821b0362))))) (q (q (q (q (w 0x262209ec39b0296 0xa5c08a830500de 0xdc1c1815d052a 0x2a4c4f487610072) (w 0x17c43bc877f139e 0x259c4c3826b025e 0x6431b839b0676 0x75c10f403786d6)) (q (w 0x21940c48e868073 0x3294304854b0072 0xdc48a813f1152 0x18dc374809b118e) (w 0x260a00cc36b0032 0x295200cc019027a 0x292a01bc26f05fe 0x15ac65d88f9024e))) (q (q (w 0xefc68b86ff002e 0x45408f80231ab6 0x305c34f80f3009a 0x2e7c4c1401793a6) (w 0xe600188c68047 0x1824354811901c5 0x26e2ca819c809b 0xb208cc69f0e0d)) (q (w 0x2dc26280a50106 0x7fc04881a90102 0x6140498a3e805b 0x23bc01687f90212) (w 0x32bc48a402d83fe 0xbdc13180670512 0x1ce468d838502b2 0x7e406e87ad0eca)))) (q (q (q (w 0x26c2d24081873e 0x29643a0854d0306 0x307c2b6856b0042 0x1d144e78a3b18b2) (w 0xf241e087310e5e 0x261c29381c51a12 0x2a543fd80dd12ce 0x7e41cf8081109e)) (q (w 0x861ed86ed1152 0x2e2428f826b1991 0x374454802100b6 0xe7c0fc86ed07b6) (w 0x316410a83ce8043 0x2d6c15d872f139e 0x37429381c51a12 0x6541cf81f9130e))) (q (q (w 0x1a2473c898c80b7 0x2452040c8ef0d56 0x2044c280cb063e 0x8c4a1852d11de) (w 0xc7c04f40818b22 0x2f7406e81250102 0x8c401894302ea 0x16444778957150a)) (q (w 0x39a040c00b0a5a 0x2ec0ba81710412 0x2c29680c50192 0x2f4c4a140919a0e) (w 0x20404883970127 0x26e0a5809c8123 0x5c41048bd317b9 0x2632052c52d02ea))))))) (q (q (q (q (q (q (w 0x12c1e388a91abe 0x12e0e880790c36 0xc3437581c90125 0x1994254898b131e) (w 0x37434f83c70a5a 0x32c04940b79152 0x41409280b7130a 0x26c48a80a501ba)) (q (w 0x21400580810122 0x2161e388a88103 0x261448a804b0125 0x1aaa025c14b013a) (w 0x14b4048c98d01c6 0x3c44c640939742 0x12c29680930d56 0x250c1cb80908097))) (q (q (w 0x12c6838ba117a6 0x43c4c6404b8a5a 0x245460582488123 0x329c14e84328127) (w 0x263410d80ff0ff2 0x14b447780910126 0x250c54289850102 0x12c4ab80310046)) (q (w 0x263a018c14b0b22 0x2f2c2968031153a 0x65c4008d608063 0x2bcc31b86eb0f16) (w 0xf6c0cb404b87b6 0xc3c526408184d6 0x17c431b86e909ba 0x24e02e898a8123)))) (q (q (q (w 0x245401889830122 0x63404940919722 0x244432821d12ae 0x15b45c8891507ca) (w 0x250a04dc0311306 0x3a204dc09b127e 0x2dbc05c897302fa 0x255c1ef830d0e3a)) (q (w 0x24542b686cd036e 0x260c37486371722 0xdac0e0409d8062 0x127204dc09b014b) (w 0x1bb44c5898f0a5e 0x255c01889830dde 0x2de04d88c7040e 0x1a141a184590df1))) (q (q (w 0x2b0c55c806900da 0x15ac4e78a930132 0xf6c0c580910f46 0x24fc4a1826b00fa) (w 0x754018898312ce 0x245410288650616 0x231c10389571722 0x2a744c780b70136)) (q (w 0x21401f40698a5e 0x274463813b00f6 0x25cc29c80c71316 0x105c03489150a5e) (w 0xfe3518b91198e 0xfc18685391315 0xfe3518b91122a 0x79c432800d118d))))) (q (q (q (q (w 0xc44c1803f03f6 0x11744c2400d814a 0x250c5c889150142 0x263c35c836b001a) (w 0x17dc7108b72807f 0x1d8440081db130a 0x2bcc025878b1316 0x344a1826b007e)) (q (w 0x26345c88cc7122a 0x261409b86a6801b 0x17c42f7898b0a5e 0x2e4448a800d0bd6) (w 0x9ac03e8b88801b 0x23144a181e707b2 0x4ac056811102fa 0x1bbc00680690a5e))) (q (q (w 0x24c18680311306 0x26b2006cb91122a 0x10cc06d82e9026a 0x404216805d005e) (w 0x255c0348b9111de 0x10b2017c98d001a 0xfe006895700d2 0x32c025ca071309)) (q (w 0x245401780f9013e 0x3364044405d9722 0x263c0ee86e90c6e 0xfd41fb88c7159e) (w 0x250c01f806987a2 0x344ab854b00ba 0xfe04980311306 0x22a40068ab312ad)))) (q (q (q (w 0x924025405d807e 0x17417b8b91122a 0x263c055898c8097 0x344ab88ef0096) (w 0x250c017803f1152 0x34641b4400d927e 0xf6c384402f8506 0x1e94022403f81ae)) (q (w 0x2a4c3fb80de8097 0x1b607d810c80bb 0xc60de80030061 0x47401880030279) (w 0x27f2001ce270a52 0x263c1b589c900a2 0x34437f80288063 0x35844ed407b8752))) (q (q (w 0x1f631b8a9313d2 0x73a042c5ef0419 0x288c4e2800707a6 0x1a1419e830f05f6) (w 0x2a4402f8c830e62 0x1c405a824101e6 0x4a003c52703ee 0xec12f82c518ea)) (q (w 0x3e094800f01b2 0x1940078035028d 0x21400383a90dba 0x1e0a58281041a) (w 0x33435181230f25 0xea436e814700ca 0x4e4778281006a 0x1d6a01ac5fd0c29)))))) (q (q (q (q (q (w 0xf6c2f8805300fa 0x192c05484d28077 0xe422f84630abe 0x945e183fb0242) (w 0x1ac435d89ad089a 0x9ec09685430d12 0xec4c58a5316ea 0xe7c477823901a6)) (q (w 0x340de81f90a4e 0x1742012c6ed07b6 0xe631285f71942 0x2f2c106403b810e) (w 0x1144072405380c6 0x18a401980970016 0x1a2427986c30b56 0x2e30185290d4e))) (q (q (w 0x204c17b805508ed 0x2ec2f28677080e 0x14407e84530992 0x13cc353868f0016) (w 0x2142da86030a52 0xe7c0298039041a 0x662019c00d1112 0x35840d781b502a6)) (q (w 0x1f404087a30eb6 0x17c418686370dd6 0x34444839f1316 0x229a029c28107b6) (w 0xd2427983290826 0x19c43286030a52 0xa5414b82f70616 0xa040068889073e)))) (q (q (q (w 0x279c3ad40558472 0xcc005805501fa 0x9ac00189570c06 0x14a44c285ef0b6a) (w 0x9ec06a400b89e6 0xcc273817f152e 0xf6c0058a5300a2 0x255c30188ef0d9a)) (q (w 0x2e018826b0006 0x2e0058e2700b1 0x180c00586151285 0x3407988888017) (w 0xc740478c968063 0x23bc36380470d76 0x13c33c403394da 0x1d7c386861b005e))) (q (q (w 0x150c5af87d90946 0x5b443284f70066 0x147c4b3898702c6 0x1abc018869d0bde) (w 0xf141e388a90c06 0x3444481f90752 0xc408b800b1306 0x22241d485ef0d3a)) (q (w 0x3430186af0a3e 0x4b40bf8106805f 0x1b2019c58f0072 0xbc06887311446) (w 0x7e401989850d3a 0x22241d4800b1306 0xa0430186af0a3e 0x1bc051402f801a))))) (q (q (q (q (w 0x1f5c5af403381de 0x2fbc22540398f02 0x1edc2a48a73166a 0xf5418082910512) (w 0xa4611833f18f6 0x1bb403d8421084e 0x2a4c051806b0066 0x1e943fb87d70ef2)) (q (w 0xd8c3c0873714d6 0xa634f81f90752 0xa4019ca47131d 0x2c4c18967130e) (w 0x180c357851f1112 0xa6018802f001a 0xa3c1418a2d0ce5 0x46449584631016))) (q (q (w 0x17442a184450b66 0x31c3128a530baa 0x147c01880290472 0x2c4c181f90d5e) (w 0x3444483a90502 0xec44440298c06 0xa040058983001a 0x180c01486151286)) (q (w 0x163c012898e805f 0x260c006888900c2 0x18544a1826b0016 0x9601786030052) (w 0xc8c64b808f1359 0x1aec35e86290c56 0x181447786c70d96 0x1da014c02500b2)))) (q (q (q (w 0x1d9438689e9007a 0xcec3ec87cf0faa 0xf6c4e9811516be 0x325c015898f0dda) (w 0x231c454855b0aa6 0x46c1e383bf078a 0x7e44b3898701e6 0x1645ae8943073e)) (q (w 0x344448527004a 0xa42a1800b1306 0x1f0422385c68057 0x2d7c19287d50ac6) (w 0x171a017c69b0a4e 0x274422487d50f82 0x16c01040318d36 0x8e430d8031005e))) (q (q (w 0x1bb41ed8c2d0d8a 0x1cc344810b01ba 0x1a6c01586a90206 0x7e44b389870b6a) (w 0x1645ae89430c0a 0x344448527004a 0xa42a1800b1306 0x2c409c8c968043)) (q (w 0x26145ba86910d76 0x8601280590042 0x392c2e7844d1205 0x181434886bb0162) (w 0x1a2c0cf402b8c4a 0x189430284a10b9e 0x1bb4222803e805f 0x1aa4345836b0b9e)))))))) (q (q (q (q (q (q (w 0x34444839f1306 0x70c2a98c968063 0xb1c01780311152 0x181400586250056) (w 0x9402c8b5d1286 0xe4327402b8042 0x116c3fc402f81e6 0x40c0618113080e)) (q (w 0x154c64b802f0d52 0x2d744a186050ab6 0x2224293802500b2 0x840058983001a) (w 0xbe2a1802b130a 0xc624084890ab9 0x714223844900fd 0x1bb41ed803f185a))) (q (q (w 0x1a6c293839f03f2 0xbc454803301da 0x18144b389870a86 0x9402c8b5d1286) (w 0x2c4c1800d1112 0xa401589850042 0x8600c89428017 0x194c005801512ad)) (q (w 0xf4456780c08017 0x40c0d5842d1cf2 0x1a8c4a1826b0032 0x1aa452386e90d12) (w 0x22242fe808d0026 0x2c4c585f1001a 0x4e477821b1306 0x85c67e86bd0b15)))) (q (q (q (w 0x156c009800710ca 0x164005800d1112 0x4e477821b1306 0x231c28f84dd0769) (w 0x85c10086ab10ca 0x6e44c786890d62 0x260c00989fd0d8e 0x3444488ef0436)) (q (w 0x32ca009c00b1316 0x17c418784dd0a96 0x147c374863703da 0x2b3c2a58a12802b) (w 0x147c00a88651086 0x1ac431b86e90d56 0x27f4363898f0d12 0x7b4005898b11de))) (q (q (w 0x1644c1800d1112 0x250a00ac0131152 0x2612001c003173e 0x4bc35480790bfa) (w 0x6600688890032 0x231c56783e50111 0xc3c59140258d9a 0x1ba4012884310ca)) (q (w 0x21c28f808d0c6e 0x17c44778019023a 0x7b4005898b00b2 0x222400988a91306) (w 0xc00a8543001a 0x6401a89428033 0x18dc3748b4a804b 0x1d44532898f159e))))) (q (q (q (q (w 0x1b7403480c7186a 0xc4003800f10ca 0x644a186a3004a 0x260c00a81ed0a86) (w 0x23bc00988a90006 0x2c4c5800d1112 0x1cdc07b400780b2 0x7c50180e1003a)) (q (w 0xf441c581110212 0x187454d8cbb0e3a 0x231c131826704da 0x10405783b105a6) (w 0x259c4c3863711da 0x7e437783a9061a 0x128c5af400f8d3a 0x27f436285430c36))) (q (q (w 0x1ae454e851f01e6 0x184063800f131e 0x1641d485f1130a 0x34444800b1316) (w 0x8c01a800712ae 0x14c5c1898e801f 0x255c02c800b04d6 0x4e0078943000e)) (q (w 0x22244c280a100c1 0x14c4c786b9001a 0x255c02c800b04d6 0x260c0078943000e) (w 0xdac67b40138026 0x250c02c826b00a6 0x1c4ab800b001e 0x1a8468a80078026)))) (q (q (q (w 0x1c005804c801f 0x30b405e804a8027 0x1a7c2a581890232 0x259c4c38a510a3e) (w 0x222407581f9074a 0x18540104015801a 0x260a00cc6090d52 0x1bac37489570006)) (q (w 0x3c4c7800b1316 0x3400c88888007 0x5a00cc013000e 0xcec01b83db074a) (w 0x260c4b3898703f2 0x149c00688891c4e 0x344448e271306 0x4c001801912ae))) (q (q (w 0x262c003800f131e 0x208c0a640178016 0x9cc098807d1976 0xefc2f686371ab6) (w 0x1e8c02e87aa803b 0x7e2f685b50c6e 0x761d280570039 0x1d430e804508f9)) (q (w 0x4cc1398001104e 0x741ef83dd0832 0x17b42da8637077e 0x4438087150086) (w 0x1d200ec1f9074a 0x71c0b481330002 0x4438a8701003a 0x3dc0b18043003e)))))) (q (q (q (q (w 0x16d42f680af0166 0x1a7c0fc83a50c6e 0x33c1c7400181e6 0x372c0848177005a) (w 0x231c4548865004e 0x540b483d105ee 0xe9421084270092 0x261435181f90c12)) (q (w 0x250c528851f0002 0x255c7138983002e 0x263c00980030032 0x262c0038281001e) (w 0x259c00688890016 0x61c05f4011930e 0x30b427280a70abe 0x9d404a85430106))) (q (q (w 0x147c35186090036 0x560ff808b14a2 0x6e12883210549 0x22c00d83ff0029) (w 0x345c5b640158c12 0x23b42bd8c1705fe 0x261c4638acf07be 0x168a00dc98f12ce)) (q (w 0x14f2004cc2d0012 0x292c28587f5092e 0x242b5804511f2 0xaac1ee8d171036) (w 0x5443284dd0622 0xf1c1e288a90036 0xe9431b88ef0022 0x2614079869f03f2)))) (q (q (q (w 0x250c528851f0002 0x255c7138983002e 0x263c00980030032 0x262c0038281001e) (w 0x259c00688890016 0x150c63d4009930e 0x10c25d80f517be 0x58c46388a90222)) (q (w 0x1ccc46a8af501ee 0x1e943d389e91446 0x44c280090f46 0x294428f869f01e6) (w 0x260c0fc80171286 0x262c4b389871c4e 0x263c00382810016 0x255c1d28003001e))) (w 0x3444480130032 0x5131a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,Z806,Z1592,(R u100 Z2689 100)⟩,⟨⟨Z179,Z3924,Z179,Z179⟩,Z989,(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z488,Z4010,Z488,Z488⟩,Z1193,(R u42 (R Z2138 u41 41) 42),Z3326⟩,⟨⟨(R Z643 u5 5),Z4102,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1364 u59 59),Z2417,Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,Z822,Z1629,(R Z2777 u62 62)⟩,⟨⟨Z331,Z3944,Z331,Z331⟩,(R Z1039 u92 92),(R u101 Z1936 101),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z521,(R Z4032 u62 62),Z521,Z521⟩,Z1220,(R u42 Z2224 42),Z3403⟩,⟨⟨Z697,Z4144,Z697,Z697⟩,Z1402,Z2459,Z3613⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,Z898,(R u101 (R u65 Z1703 65) 101),(R u51 Z2823 51)⟩,⟨⟨Z405,Z3966,Z405,Z405⟩,(R u21 Z1083 21),(R u101 Z1986 101),Z3192⟩,⟨⟨Z555,Z4052,Z555,Z555⟩,(R u57 Z1248 57),Z2325,Z3447⟩,⟨Z751,Z1503,Z2562,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3904,(R u65 Z129 65),(R u65 Z129 65)⟩,Z934,(R u100 Z1854 100),Z2880⟩,⟨⟨Z462,Z3987,Z462,Z462⟩,(R u21 Z1144 21),(R u100 Z2042 100),(R Z3259 u128 128)⟩,⟨⟨Z590,Z4075,Z590,Z590⟩,Z1305,Z2383,Z3512⟩,⟨Z784,Z1566,(R (R u51 Z2615 51) u59 59),Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z810,Z1598,(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u100 Z185 100),(R Z3930 u107 107),(R u100 Z185 100),(R u100 Z185 100)⟩,Z995,(R u101 Z1895 101),(R u121 Z2935 121)⟩,⟨⟨Z499,Z4016,Z499,Z499⟩,Z1197,(R u42 (R Z2142 u41 41) 42),Z3333⟩,⟨⟨Z650,(R Z4128 u107 107),Z650,Z650⟩,Z1384,(R Z2430 u107 107),Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z836 1) 21),(R (R Z1653 u92 92) u94 94),Z2793⟩,⟨⟨Z346,(R Z3951 u107 107),Z346,Z346⟩,(R u21 Z1057 21),(R u101 Z1940 101),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z531,Z4036,Z531,Z531⟩,Z1224,(R u124 (R u100 Z2266 100) 124),Z3427⟩,⟨⟨Z708,Z4155,Z708,Z708⟩,Z1411,Z2474,Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,Z903,(R u42 Z1732 42),Z2841⟩,⟨⟨(R Z429 u41 41),Z3972,(R Z429 u41 41),(R Z429 u41 41)⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z564 u107 107),Z4059,(R Z564 u107 107),(R Z564 u107 107)⟩,(R u121 Z1268 121),(R u42 Z2340 42),Z3458⟩,⟨Z769,Z1514,Z2568,Z3684⟩⟩,⟨⟨⟨Z147,Z3910,Z147,Z147⟩,Z944,(R u100 Z1862 100),Z2884⟩,⟨⟨(R u42 Z469 42),Z3991,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u85 Z1157 85),Z2046,Z3272⟩,⟨⟨Z604,(R Z4084 u107 107),Z604,Z604⟩,Z1312,Z2389,Z3519⟩,⟨Z788,Z1577,(R (R u51 Z2620 51) u59 59),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,Z814,Z1603,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z284,Z3935,Z284,Z284⟩,Z1008,(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,Z1202,Z2179,Z3351⟩,⟨⟨(R Z669 u69 69),Z4133,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1391 u92 92),Z2435,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z862 65) 85),(R (R Z1657 u92 92) u128 128),Z2802⟩,⟨⟨Z365,Z3957,Z365,Z365⟩,(R u85 Z1066 85),(R u37 Z1959 37),Z3105⟩,⟨⟨Z536,Z4042,Z536,Z536⟩,Z1228,Z2276,Z3433⟩,⟨⟨(R Z720 u94 94),Z4161,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u21 Z1462 21),(R Z2487 u128 128),Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3895,(R u1 Z103 1),(R u1 Z103 1)⟩,Z922,(R Z1763 u106 106),(R Z2858 u115 115)⟩,⟨⟨(R u65 Z441 65),(R Z3979 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1129,(R u101 Z2000 101),Z3227⟩,⟨⟨Z568,Z4064,Z568,Z568⟩,Z1282,Z2358,Z3491⟩,⟨Z774,Z1553,(R Z2589 u122 122),Z3708⟩⟩,⟨⟨⟨Z158,(R Z3916 u62 62),Z158,Z158⟩,(R u51 Z956 51),(R u100 Z1867 100),Z2898⟩,⟨⟨(R u42 Z474 42),Z3999,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u85 Z1169 85),Z2051,Z3317⟩,⟨⟨(R Z615 u92 92),Z4088,(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R Z1338 u92 92) u122 122),Z2395,Z3525⟩,⟨Z792,Z1583,(R u51 Z2654 51),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,Z818,Z1608,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z305,Z3940,Z305,Z305⟩,Z1014,(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z517,Z4026,Z517,Z517⟩,Z1216,(R (R Z2193 u41 41) u59 59),Z3384⟩,⟨⟨Z681,(R Z4139 u62 62),Z681,Z681⟩,Z1396,Z2451,Z3608⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,Z883,(R u37 (R u1 Z1672 1) 37),(R u51 Z2812 51)⟩,⟨⟨Z401,Z3962,Z401,Z401⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨⟨Z543,(R Z4048 u62 62),Z543,Z543⟩,Z1235,(R u101 Z2307 101),Z3439⟩,⟨Z730,(R u85 Z1490 85),Z2541,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,(R Z1787 u36 36),Z2868⟩,⟨⟨(R u65 Z450 65),Z3983,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1140 21),Z2020,(R Z3236 u59 59)⟩,⟨⟨Z586,Z4070,Z586,Z586⟩,Z1294,Z2371,Z3506⟩,⟨Z779,Z1559,(R u51 Z2601 51),Z3715⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3920,(R u100 Z174 100),(R u100 Z174 100)⟩,Z970,(R u37 Z1873 37),(R Z2911 u128 128)⟩,⟨⟨(R u42 Z478 42),Z4006,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1187,Z2057,Z3322⟩,⟨⟨Z619,Z4096,Z619,Z619⟩,Z1347,Z2406,Z3563⟩,⟨Z796,Z1587,(R u100 Z2685 100),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,Z807,Z1595,(R u124 (R u100 Z2690 100) 124)⟩,⟨⟨(R u100 Z180 100),Z3925,(R u100 Z180 100),(R u100 Z180 100)⟩,Z992,(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨⟨Z491,(R Z4013 u62 62),Z491,Z491⟩,Z1194,(R u42 (R Z2139 u41 41) 42),Z3327⟩,⟨⟨(R Z644 u5 5),(R Z4124 u107 107),(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1365 u59 59),Z2418,Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,Z823,Z1630,(R Z2778 u62 62)⟩,⟨⟨Z333,Z3945,Z333,Z333⟩,(R Z1040 u92 92),(R u101 Z1937 101),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z522,Z4033,Z522,Z522⟩,Z1221,(R u42 Z2227 42),Z3410⟩,⟨⟨Z701,(R Z4146 u62 62),Z701,Z701⟩,Z1405,Z2460,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,Z899,(R u101 (R u65 Z1704 65) 101),(R u51 Z2824 51)⟩,⟨⟨Z406,Z3967,Z406,Z406⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z560 u107 107),(R Z4055 u107 107),(R Z560 u107 107),(R Z560 u107 107)⟩,(R u57 Z1251 57),Z2329,Z3449⟩,⟨Z753,Z1506,Z2563,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3905,(R u65 Z130 65),(R u65 Z130 65)⟩,Z936,(R u100 Z1855 100),Z2881⟩,⟨⟨(R u42 Z463 42),Z3988,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u21 Z1145 21),(R u100 Z2043 100),(R Z3260 u128 128)⟩,⟨⟨Z591,(R Z4077 u62 62),Z591,Z591⟩,Z1309,Z2385,Z3514⟩,⟨Z785,Z1571,(R (R u51 Z2616 51) u59 59),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1599,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 Z186 100),Z3931,(R u100 Z186 100),(R u100 Z186 100)⟩,Z999,(R u101 Z1898 101),(R u121 Z2936 121)⟩,⟨⟨Z502,Z4017,Z502,Z502⟩,Z1199,(R u42 Z2143 42),Z3337⟩,⟨⟨Z656,(R Z4129 u107 107),Z656,Z656⟩,(R Z1388 u92 92),(R Z2431 u107 107),Z3577⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z842 1) 21),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2794⟩,⟨⟨(R Z347 u69 69),Z3952,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z532,Z4037,Z532,Z532⟩,Z1225,(R u100 Z2267 100),Z3428⟩,⟨⟨Z710,(R Z4158 u62 62),Z710,Z710⟩,(R u21 Z1449 21),(R Z2482 u128 128),Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,Z906,(R Z1735 u36 36),Z2842⟩,⟨⟨(R u65 Z434 65),Z3973,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1108 85),(R u101 Z1997 101),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,(R u121 Z1271 121),(R u42 Z2342 42),Z3460⟩,⟨Z771,Z1517,Z2580,Z3690⟩⟩,⟨⟨⟨Z149,Z3912,Z149,Z149⟩,(R u51 Z945 51),(R u100 Z1863 100),Z2885⟩,⟨⟨Z471,Z3992,Z471,Z471⟩,(R u85 Z1159 85),(R u100 Z2048 100),Z3273⟩,⟨⟨(R Z612 u92 92),Z4085,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1314,Z2390,Z3521⟩,⟨Z789,Z1579,Z2647,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z815,Z1604,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z287,Z3936,Z287,Z287⟩,Z1010,(R u37 Z1909 37),(R u121 Z2941 121)⟩,⟨⟨Z513,Z4021,Z513,Z513⟩,Z1213,Z2188,Z3352⟩,⟨⟨(R Z670 u69 69),Z4135,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1392 u92 92),Z2439,Z3598⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z868 65) 85),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2804⟩,⟨⟨Z372,(R Z3959 u62 62),Z372,Z372⟩,(R u85 Z1069 85),(R u37 Z1961 37),(R u57 Z3117 57)⟩,⟨⟨Z538,Z4044,Z538,Z538⟩,Z1229,(R u37 Z2278 37),Z3434⟩,⟨⟨(R Z722 u94 94),(R Z4163 u62 62),(R Z722 u94 94),(R Z722 u94 94)⟩,Z1470,Z2488,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3896,(R u1 Z104 1),(R u1 Z104 1)⟩,Z923,Z1765,Z2859⟩,⟨⟨(R u65 Z443 65),Z3980,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),Z2009,(R Z3232 u59 59)⟩,⟨⟨Z570,Z4065,Z570,Z570⟩,Z1288,Z2365,Z3495⟩,⟨Z775,Z1554,(R Z2591 u122 122),Z3710⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3917,(R Z163 u36 36),(R Z163 u36 36)⟩,Z957,(R u100 Z1868 100),(R Z2906 u128 128)⟩,⟨⟨(R u42 Z475 42),Z4000,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u85 Z1170 85),(R u100 Z2054 100),Z3318⟩,⟨⟨(R Z616 u92 92),Z4091,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1339 u94 94) u122 122),Z2399,Z3538⟩,⟨Z793,Z1584,Z2660,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,Z819,Z1609,Z2753⟩,⟨⟨(R Z321 u5 5),Z3941,(R Z321 u5 5),(R Z321 u5 5)⟩,Z1015,(R u101 Z1932 101),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z518,Z4028,Z518,Z518⟩,Z1217,(R (R Z2194 u41 41) u59 59),Z3385⟩,⟨⟨Z683,Z4140,Z683,Z683⟩,Z1397,Z2456,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,Z894,(R u37 (R u1 Z1678 1) 37),(R u51 Z2813 51)⟩,⟨⟨Z402,Z3963,Z402,Z402⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨⟨Z544,Z4049,Z544,Z544⟩,(R u57 Z1239 57),(R u101 Z2311 101),Z3441⟩,⟨Z747,(R u85 Z1493 85),Z2551,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3901,(R u65 Z125 65),(R u65 Z125 65)⟩,Z929,(R u100 Z1798 100),Z2869⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,(R u21 Z1141 21),Z2025,(R Z3237 u59 59)⟩,⟨⟨Z587,Z4071,Z587,Z587⟩,Z1296,Z2375,Z3508⟩,⟨Z780,Z1560,(R u51 Z2604 51),Z3716⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3921,(R u100 Z176 100),(R u100 Z176 100)⟩,(R Z984 u115 115),(R u37 Z1875 37),(R u57 Z2915 57)⟩,⟨⟨(R u42 Z479 42),Z4007,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1188,(R (R Z2112 u106 106) u107 107),Z3323⟩,⟨⟨Z622,(R Z4099 u62 62),Z622,Z622⟩,Z1349,Z2411,Z3564⟩,⟨Z797,Z1588,Z2686,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R u1 Z11 1),(R u1 Z11 1)⟩,Z808,Z1596,(R u124 Z2691 124)⟩,⟨⟨(R u100 Z182 100),Z3926,(R u100 Z182 100),(R u100 Z182 100)⟩,Z993,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨Z496,(R Z4014 u62 62),Z496,Z496⟩,Z1195,(R u42 (R Z2140 u41 41) 42),Z3328⟩,⟨⟨Z645,(R Z4125 u107 107),Z645,Z645⟩,(R Z1366 u59 59),Z2424,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,Z825,Z1631,Z2790⟩,⟨⟨Z334,Z3946,Z334,Z334⟩,(R Z1041 u92 92),(R u101 Z1938 101),(R u121 Z3038 121)⟩,⟨⟨Z528,Z4034,Z528,Z528⟩,Z1222,Z2230,Z3412⟩,⟨⟨Z704,Z4147,Z704,Z704⟩,Z1406,Z2461,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,Z901,Z1712,Z2830⟩,⟨⟨(R u1 Z408 1),Z3968,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),(R u101 Z1988 101),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z561 u107 107),Z4056,(R Z561 u107 107),(R Z561 u107 107)⟩,Z1256,(R u42 Z2330 42),Z3452⟩,⟨Z757,Z1511,Z2565,Z3668⟩⟩,⟨⟨⟨Z139,(R Z3908 u107 107),Z139,Z139⟩,Z941,(R u100 Z1859 100),Z2882⟩,⟨⟨Z465,Z3989,Z465,Z465⟩,Z1154,(R u100 Z2044 100),(R Z3261 u128 128)⟩,⟨⟨Z595,Z4078,Z595,Z595⟩,Z1310,Z2387,Z3515⟩,⟨Z786,Z1572,(R (R u51 Z2618 51) u59 59),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z812,Z1600,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u100 Z187 100),Z3932,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1001,(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121)⟩,⟨⟨(R Z507 u106 106),Z4018,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1200,Z2175,Z3339⟩,⟨⟨(R Z666 u69 69),(R (R Z4131 u62 62) u107 107),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1389 u92 92),(R Z2433 u107 107),Z3578⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z847 1) 21),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2796⟩,⟨⟨(R Z349 u69 69),Z3953,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1060 85),Z1957,(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z533,(R Z4040 u107 107),Z533,Z533⟩,Z1226,(R u124 Z2268 124),Z3430⟩,⟨⟨Z715,(R Z4159 u62 62),Z715,Z715⟩,(R u21 Z1452 21),(R Z2484 u128 128),Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R u1 Z101 1),(R u1 Z101 1)⟩,Z908,(R u100 Z1750 100),(R Z2854 u115 115)⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1109 85),(R u101 Z1998 101),Z3211⟩,⟨⟨Z566,Z4061,Z566,Z566⟩,(R u121 Z1274 121),Z2344,Z3467⟩,⟨Z772,(R Z1524 u62 62),Z2586,Z3696⟩⟩,⟨⟨⟨Z153,Z3913,Z153,Z153⟩,(R u51 Z946 51),(R u100 Z1865 100),Z2886⟩,⟨⟨(R u42 Z472 42),(R Z3997 u107 107),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u85 Z1166 85),(R u100 Z2049 100),Z3274⟩,⟨⟨Z613,Z4086,Z613,Z613⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2392,Z3522⟩,⟨Z790,Z1580,(R u51 Z2648 51),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R u65 Z26 65),(R u65 Z26 65)⟩,Z816,Z1605,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z288,(R Z3938 u62 62),Z288,Z288⟩,Z1011,(R u37 Z1910 37),(R u121 Z2942 121)⟩,⟨⟨Z515,(R Z4024 u107 107),Z515,Z515⟩,Z1214,(R (R Z2191 u41 41) u59 59),Z3357⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,Z1393,Z2444,Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R u65 Z873 65) 85),Z1659,Z2806⟩,⟨⟨Z396,Z3960,Z396,Z396⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1962 37),(R u57 Z3118 57)⟩,⟨⟨Z539,Z4045,Z539,Z539⟩,Z1230,(R u37 Z2285 37),Z3436⟩,⟨⟨(R Z723 u94 94),Z4164,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u85 Z1487 85),(R u57 (R u51 Z2490 51) 57),Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3897,(R u65 Z116 65),(R u65 Z116 65)⟩,Z924,(R u51 Z1782 51),Z2863⟩,⟨⟨(R u65 Z447 65),Z3981,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1131 21),Z2011,(R Z3233 u59 59)⟩,⟨⟨Z576,Z4066,Z576,Z576⟩,Z1291,Z2369,Z3501⟩,⟨Z777,Z1557,(R Z2593 u122 122),Z3712⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3918,(R Z164 u36 36),(R Z164 u36 36)⟩,Z967,(R u100 Z1869 100),(R Z2907 u128 128)⟩,⟨⟨Z476,Z4001,Z476,Z476⟩,(R u85 Z1171 85),(R u100 Z2055 100),Z3319⟩,⟨⟨(R Z617 u92 92),Z4092,(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2400,Z3540⟩,⟨Z794,Z1585,(R (R Z2673 u36 36) u60 60),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z820,Z1627,Z2765⟩,⟨⟨(R Z322 u5 5),Z3942,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1034,(R u101 Z1933 101),(R u57 Z2955 57)⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,Z1218,(R (R Z2196 u41 41) u59 59),Z3386⟩,⟨⟨Z693,Z4142,Z693,Z693⟩,Z1399,Z2457,Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,Z896,(R u101 (R u65 Z1692 65) 101),Z2814⟩,⟨⟨Z403,Z3964,Z403,Z403⟩,(R u21 Z1080 21),Z1983,(R u121 Z3138 121)⟩,⟨⟨Z546,Z4050,Z546,Z546⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3445⟩,⟨Z748,(R Z1496 u94 94),Z2557,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z930,(R (R Z1817 u107 107) u115 115),Z2875⟩,⟨⟨Z459,Z3985,Z459,Z459⟩,(R u21 Z1142 21),Z2031,Z3255⟩,⟨⟨Z588,Z4073,Z588,Z588⟩,Z1300,(R Z2377 u106 106),Z3509⟩,⟨Z781,Z1562,(R u51 Z2610 51),Z3718⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3922,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z985 u115 115),(R u37 Z1879 37),(R u57 Z2916 57)⟩,⟨⟨Z480,Z4008,Z480,Z480⟩,Z1189,(R u42 Z2133 42),Z3324⟩,⟨⟨(R Z640 u5 5),(R Z4100 u62 62),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1358,Z2412,Z3566⟩,⟨Z804,Z1589,(R u124 (R u100 Z2687 100) 124),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,Z809,Z1597,(R u100 Z2692 100)⟩,⟨⟨(R u100 Z183 100),Z3927,(R u100 Z183 100),(R u100 Z183 100)⟩,Z994,(R u101 Z1894 101),(R (R u57 (R Z2929 u41 41) 57) u59 59)⟩,⟨⟨Z497,Z4015,Z497,Z497⟩,Z1196,(R u42 (R Z2141 u41 41) 42),Z3331⟩,⟨⟨Z647,(R Z4127 u107 107),Z647,Z647⟩,(R Z1367 u59 59),Z2428,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,Z830,Z1632,Z2791⟩,⟨⟨Z335,Z3947,Z335,Z335⟩,(R u21 Z1044 21),(R u101 Z1939 101),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z530,Z4035,Z530,Z530⟩,Z1223,(R u42 Z2236 42),Z3424⟩,⟨⟨Z706,Z4154,Z706,Z706⟩,Z1408,Z2468,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,Z902,(R u42 Z1729 42),Z2840⟩,⟨⟨(R u1 Z411 1),(R Z3971 u107 107),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1105 85),(R u101 Z1995 101),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z563 u107 107),Z4057,(R Z563 u107 107),(R Z563 u107 107)⟩,(R u121 Z1265 121),(R u42 Z2336 42),Z3454⟩,⟨Z764,Z1512,Z2566,Z3670⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,(R u51 Z943 51),(R u100 Z1861 100),Z2883⟩,⟨⟨(R u42 Z466 42),Z3990,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u85 Z1156 85),Z2045,(R Z3262 u128 128)⟩,⟨⟨Z598,(R Z4083 u107 107),Z598,Z598⟩,Z1311,Z2388,Z3517⟩,⟨Z787,Z1574,(R (R u51 Z2619 51) u59 59),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z813,Z1602,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z258,Z3934,Z258,Z258⟩,Z1005,(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨(R Z510 u106 106),Z4019,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1201,Z2177,Z3341⟩,⟨⟨(R Z668 u69 69),(R Z4132 u107 107),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1390 u92 92),(R Z2434 u107 107),Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u1 Z849 1) 21),(R (R Z1656 u94 94) u128 128),Z2797⟩,⟨⟨(R Z352 u69 69),Z3955,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1062 85),Z1958,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z534,Z4041,Z534,Z534⟩,Z1227,(R u124 (R u100 Z2269 100) 124),Z3432⟩,⟨⟨(R Z718 u94 94),Z4160,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u21 Z1456 21),(R Z2486 u128 128),Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,Z920,(R u100 Z1754 100),(R Z2855 u115 115)⟩,⟨⟨(R u65 Z440 65),Z3977,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1112 85),(R u101 Z1999 101),Z3213⟩,⟨⟨Z567,(R Z4063 u62 62),Z567,Z567⟩,(R u121 Z1277 121),(R Z2353 u62 62),Z3488⟩,⟨Z773,(R Z1525 u62 62),(R Z2588 u122 122),Z3707⟩⟩,⟨⟨⟨Z155,Z3914,Z155,Z155⟩,(R u51 Z954 51),(R u100 Z1866 100),Z2889⟩,⟨⟨Z473,(R Z3998 u107 107),Z473,Z473⟩,(R u85 Z1168 85),(R u100 Z2050 100),Z3284⟩,⟨⟨(R Z614 u92 92),Z4087,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2394,Z3524⟩,⟨Z791,Z1582,(R u51 Z2651 51),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,Z817,Z1606,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3939,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1013,(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨⟨Z516,Z4025,Z516,Z516⟩,Z1215,(R Z2192 u41 41),Z3359⟩,⟨⟨Z678,Z4137,Z678,Z678⟩,Z1395,Z2450,Z3603⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),(R u51 Z2811 51)⟩,⟨⟨Z400,Z3961,Z400,Z400⟩,Z1076,(R u37 Z1969 37),(R u57 Z3124 57)⟩,⟨⟨Z541,Z4046,Z541,Z541⟩,Z1231,(R u101 Z2304 101),Z3437⟩,⟨⟨Z724,(R Z4167 u62 62),Z724,Z724⟩,(R u85 Z1488 85),(R Z2537 u115 115),Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,Z925,(R u51 Z1785 51),Z2866⟩,⟨⟨(R u65 Z449 65),Z3982,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1133 21),Z2019,(R Z3234 u59 59)⟩,⟨⟨Z577,(R Z4069 u107 107),Z577,Z577⟩,Z1293,Z2370,Z3505⟩,⟨Z778,Z1558,(R u51 Z2600 51),Z3713⟩⟩,⟨⟨⟨Z172,Z3919,Z172,Z172⟩,Z968,(R u100 Z1870 100),(R Z2910 u128 128)⟩,⟨⟨(R u42 Z477 42),Z4002,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1182,(R u100 Z2056 100),Z3321⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,Z1341,Z2401,Z3559⟩,⟨Z795,Z1586,(R u124 Z2684 124),Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z821,Z1628,Z2766⟩,⟨⟨(R Z323 u5 5),Z3943,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1037 u92 92),(R u101 Z1934 101),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z520,Z4030,Z520,Z520⟩,Z1219,Z2223,Z3401⟩,⟨⟨Z694,Z4143,Z694,Z694⟩,Z1400,Z2458,Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,(R u101 (R u65 Z1698 65) 101),Z2815⟩,⟨⟨Z404,Z3965,Z404,Z404⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u121 Z3144 121)⟩,⟨⟨Z550,Z4051,Z550,Z550⟩,(R u57 Z1245 57),(R u101 Z2322 101),Z3446⟩,⟨Z749,Z1501,Z2560,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R u65 Z128 65),(R u65 Z128 65)⟩,Z932,(R u100 Z1846 100),Z2878⟩,⟨⟨Z460,Z3986,Z460,Z460⟩,(R u21 Z1143 21),(R Z2034 u36 36),(R Z3258 u128 128)⟩,⟨⟨Z589,Z4074,Z589,Z589⟩,Z1302,Z2382,Z3510⟩,⟨Z783,Z1563,(R u51 Z2613 51),Z3719⟩⟩,⟨⟨⟨Z178,Z3923,Z178,Z178⟩,(R Z988 u115 115),(R u37 (R Z1888 u5 5) 37),(R u57 Z2918 57)⟩,⟨⟨Z486,Z4009,Z486,Z486⟩,Z1191,(R u42 Z2135 42),Z3325⟩,⟨⟨(R Z642 u5 5),Z4101,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1363 u59 59),Z2416,Z3568⟩,⟨Z805,Z1591,(R u124 Z2688 124),Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
