import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2720959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (lf 125906229469349) (lf 106115691421881) (lf 9371954918371161194702)) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (lf 3154436111) (lf 1053962173398220994) (lf 13429788191944845393964)) (node (node (lf 100615582834835) (lf 15302197348) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 1531274456545771588) (lf 17114833147)) (node (lf 8117414157133615890572) (lf 68723839311901) (lf 68725718605909) (lf 3326235))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (lf 127005875314855) (lf 1614019) (lf 1013431976714764448)) (node (node (lf 44531361882121) (lf 85772107743256) (lf 44531361882121) (lf 44531361882121)) (lf 35737416622097) (lf 13758931085) (lf 16040911055)) (node (node (lf 1261025489527685128) (lf 139650057355316) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107974313) (lf 1540278906820018198) (lf 139105000063196)) (node (lf 1318945) (lf 106115557073053) (lf 139103322218715) (lf 3260715))) (node (node (node (lf 2617434119) (lf 3359079) (lf 2617434119) (lf 2617434119)) (lf 876603) (lf 1026932878448541828) (lf 130307497435301)) (node (node (lf 86321931657363) (lf 100066027552796) (lf 86321931657363) (lf 86321931657363)) (lf 12953460905) (lf 14966972615) (lf 1007667)) (node (node (lf 1270064574820999186) (lf 2031683) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 136902151184553) (lf 119311441764505) (lf 1148555359906676926)) (node (lf 12953329817) (lf 35738356211759) (lf 8265136760400524181660) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3359091) (lf 84122371432583) (lf 84122371432583)) (lf 7315234829) (lf 5436399625) (lf 1876137)) (node (node (lf 6641530511650192507012) (lf 14362632278) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 123709085556881) (lf 16712130743)) (node (node (lf 88521223397525) (lf 2031723) (lf 88521223397525) (lf 88521223397525)) (lf 16845889723) (lf 6241869851) (lf 3383707)) (node (lf 319523) (lf 12819325111) (lf 123710025195735) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (lf 6641602578041397330052) (lf 106115557171377) (lf 1585320401457348688)) (node (node (lf 112711552966797) (lf 83572547584016) (lf 112711552966797) (lf 112711552966797)) (lf 91277957943850287122137102) (lf 7315529805) (lf 15906480301)) (node (node (lf 14429659287) (lf 2031784) (lf 14429659287) (lf 14429659287)) (lf 1396146124410372118) (lf 186923151433796) (lf 17114816699)) (node (lf 12819062935) (lf 68723570745373) (lf 53332555767837) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (lf 8486322021408760414342) (lf 1613893) (lf 6913040483)) (node (node (lf 6493974569610265067656) (lf 105563317338136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 1695823) (lf 140203773452463)) (node (node (lf 153933775577096) (lf 16644489270) (lf 153933775577096) (lf 153933775577096)) (lf 106115288719513) (lf 122610110881943) (lf 139104060407996)) (node (lf 35736342732817) (lf 139100905971885) (lf 139103053766813) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3506535) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 6912925767) (lf 56631493189671)) (node (node (lf 117108525670547) (lf 117658213859356) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 14966972559) (lf 1666398938913718322)) (node (node (lf 14698127515) (lf 125358553464916) (lf 14698127515) (lf 14698127515)) (lf 9150449853405433594024) (lf 136904298930389) (lf 3187075)) (node (lf 15101075617) (lf 69823216672815) (lf 9298167940976408625308) (lf 3277117))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (lf 12684992677) (lf 180324605132808) (lf 893035)) (node (node (lf 7822230220957683957892) (lf 2031651) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 169328817643570) (lf 5839167571) (lf 16577781975)) (node (lf 121506572230797) (lf 1548349) (lf 6107586587) (lf 3522833)) (node (lf 1368227) (lf 140200551833775) (lf 140202833862871) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (lf 56628540203047) (lf 869299194305118368) (lf 1585320401457250336)) (node (node (lf 1215997189231337478) (lf 98965710602256) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 12819226791) (lf 5167947789) (lf 9298226494919463764140)) (node (node (lf 12282159251) (lf 105565196386356) (lf 12282159251) (lf 12282159251)) (lf 105015642742935) (lf 972894631594852500) (lf 1711436586065690716)) (node (lf 14966513807) (lf 106115557187741) (lf 68725718556749) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (lf 101716168319113) (lf 5704818693) (lf 59930162520101)) (node (node (lf 7674638256168252850312) (lf 123155503644696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702673) (lf 6375989319) (lf 16040960177)) (node (node (lf 6789122479188201341064) (lf 123158187999296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 9076798002144061571270) (lf 1720444884832075838)) (node (lf 53328528744465) (lf 9298023808194401697964) (lf 139103322218701) (lf 3375413))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 56630687883271) (lf 1612345298024710182)) (node (node (lf 117108525703317) (lf 139648446742556) (lf 117108525703317) (lf 117108525703317)) (lf 3691405331) (lf 53331750412305) (lf 2056419)) (node (node (lf 981886983818403986) (lf 125358687682646) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341787) (lf 1117015867454570708) (lf 3260675)) (node (lf 106113677893777) (lf 12953575611) (lf 53332690001999) (lf 3350935))) (node (node (node (lf 756688309476966532) (lf 3391869) (lf 756688309476966532) (lf 756688309476966532)) (lf 15906349229) (lf 745551) (lf 1941739)) (node (node (lf 47830433718291) (lf 12080971828) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447603) (lf 5839151123) (lf 16711884985)) (node (lf 121506840682645) (lf 33539064504349) (lf 14832853203) (lf 3408153)) (node (lf 55528894341157) (lf 1581121) (lf 17114603743) (lf 3162443)))) (node (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 565315) (lf 123710025113761)) (node (node (lf 13892706439) (lf 123154966773776) (lf 13892706439) (lf 13892706439)) (lf 16040583343) (lf 14832771277) (lf 69826438094895)) (node (node (lf 14429642887) (lf 125356405981236) (lf 14429642887) (lf 14429642887)) (lf 9076626847213796245654) (lf 52232641470487) (lf 1711436585126035516)) (node (lf 999903581619568790) (lf 139100906021021) (lf 105180088500219139439820828) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3424613) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 97926681115943859833552900) (lf 1603340847750348836)) (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 14027448519) (lf 1941681)) (node (node (lf 7969822190145161576584) (lf 139650862661696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 9076798002144061472918) (lf 140204578824415)) (node (lf 10805813393) (lf 9298023808193998979228) (lf 121510330736797) (lf 3522869))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 127008023044231) (lf 15504023721)) (node (node (lf 99516339626117) (lf 12215148598) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 15101206735) (lf 1126035161941164210)) (node (node (lf 10478164982626875817996) (lf 139653010145376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12819341499) (lf 1117015867454554264) (lf 3416479)) (node (lf 123708011454617) (lf 140200686117047) (lf 69825364418639) (lf 3506497))) (node (node (node (lf 9887797121270329483268) (lf 3539325) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 1794253) (lf 1941613)) (node (node (lf 47832446984211) (lf 1597608) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163571348) (lf 14295916691) (lf 8389615707)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 1810525) (lf 3522841)) (node (lf 99517413531813) (lf 1441187619047702560) (lf 140202699579599) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (lf 99517413499013) (lf 106115691421873) (lf 1843297)) (node (node (lf 112710479126669) (lf 3473791) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 1679437) (lf 16980484325)) (node (node (lf 118207768879251) (lf 15436415078) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680279) (lf 186923151433810) (lf 16980599003)) (node (lf 12819112087) (lf 33538661785629) (lf 51133398294557) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 1630403) (lf 1013431976714698912)) (node (node (lf 44533509398541) (lf 10939990040) (lf 44533509398541) (lf 44533509398541)) (lf 35737416605713) (lf 15906611405) (lf 17114718415)) (node (node (lf 153933775577110) (lf 105565330604086) (lf 153933775577110) (lf 153933775577110)) (lf 101717107974297) (lf 1540282755446259734) (lf 139105000063164)) (node (lf 18143888220177) (lf 139101174472877) (lf 123709890977949) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3408231) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 99516071190675) (lf 105563585773596) (lf 99516071190675) (lf 99516071190675)) (lf 11879653521) (lf 16040714439) (lf 811091)) (node (node (lf 1270064576834265106) (lf 2031811) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 136902151184537) (lf 136904298930391) (lf 1148553160883421374)) (node (lf 15100813465) (lf 69823350956087) (lf 9298167940976811344028) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3391859) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 5436383241) (lf 16711983273)) (node (node (lf 7822122132367603810436) (lf 15033720928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661834789) (lf 14027432081) (lf 17114783975)) (node (node (lf 121506840682651) (lf 2031851) (lf 121506840682651) (lf 121506840682651)) (lf 12550824091) (lf 6376087635) (lf 3178765)) (node (lf 417827) (lf 140200551866551) (lf 140202833862875) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 106115557171361) (lf 12986944728738600452128)) (node (node (lf 918828891648401540) (lf 85771570872336) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 5436448781) (lf 139104127590605)) (node (node (lf 100615582834823) (lf 16912810108) (lf 100615582834823) (lf 100615582834823)) (lf 1396149973036613654) (lf 121510599237781) (lf 9372081034554964132026)) (node (lf 12819062927) (lf 95509714830349899919622172) (lf 68725987057741) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (lf 11342766245) (lf 5704884293) (lf 106993846205060452603936802)) (node (node (lf 7674566190327676371080) (lf 13087473688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702697) (lf 5436465223) (lf 140203773255855)) (node (node (lf 88520954929301) (lf 139650191573046) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184567) (lf 119311441649815) (lf 2089087)) (node (lf 53328528777233) (lf 139100905971869) (lf 123709890928845) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3539303) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 5839052807) (lf 61029808136231)) (node (node (lf 117110136283283) (lf 123155772080156) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 8781650092566125265038) (lf 2056439)) (node (node (lf 12550627475) (lf 15772319828) (lf 12550627475) (lf 12550627475)) (lf 9150418326558640242840) (lf 123709622493337) (lf 3195139)) (node (lf 88521223381137) (lf 11732417495893935570990) (lf 1826911) (lf 3309885))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 180325276237832) (lf 909419)) (node (node (lf 7822230220957885309060) (lf 2031779) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 169328347856932) (lf 6107603027) (lf 16577781943)) (node (lf 121508719730843) (lf 35738222026805) (lf 8255135771) (lf 3277079)) (node (lf 1466531) (lf 17114325175) (lf 15101321431) (lf 3457353)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 869299194305052832) (lf 1585320401323032608)) (node (node (lf 9731956871) (lf 13087408144) (lf 9731956871) (lf 9731956871)) (lf 11745419407) (lf 7315628109) (lf 1957999)) (node (node (lf 14429642899) (lf 13087703092) (lf 14429642899) (lf 14429642899)) (lf 7010591510958326464662) (lf 990909030104334484) (lf 1711436586065690684)) (node (lf 14966841495) (lf 139101174472891) (lf 51132995575837) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (lf 12416524453) (lf 6778560517) (lf 1603340847750594628)) (node (node (lf 7674638256168252833928) (lf 10201423896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 7449731143) (lf 1958097)) (node (node (lf 7969714099905612644488) (lf 126456722931776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703145) (lf 8191327264458147414166) (lf 1720444884831944766)) (node (lf 53330676293657) (lf 9298023808194401697948) (lf 123709890863261) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 98531217821735768159698950) (lf 1612349146650951718)) (node (node (lf 99516071190661) (lf 1376291) (lf 99516071190661) (lf 99516071190661)) (lf 92484965266054652776169490) (lf 6510223437) (lf 2056403)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 3959840795) (lf 1008925627905638552) (lf 3293443)) (node (lf 123705863938193) (lf 140200686117051) (lf 69825498701911) (lf 3375425))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 30238247673863) (lf 12215189558) (lf 30238247673863) (lf 30238247673863)) (lf 103916265447573) (lf 6107586579) (lf 136905708208312)) (node (lf 121506840682637) (lf 68723570860085) (lf 16846135515) (lf 3424537)) (node (lf 55528894275589) (lf 35738356260897) (lf 140202699612375) (lf 3195211)))) (node (node (node (node (lf 872488965) (lf 3277149) (lf 872488965) (lf 872488965)) (lf 96218610196615) (lf 581699) (lf 123709890961569)) (node (node (lf 13892968591) (lf 125353990062096) (lf 13892968591) (lf 13892968591)) (lf 16040452239) (lf 15906513101) (lf 13503516619794991923246)) (node (node (lf 14429905047) (lf 126455917625396) (lf 14429905047) (lf 14429905047)) (lf 9076653869361651826838) (lf 52232641372183) (lf 139105067180253)) (node (lf 999903581619568782) (lf 106115557138605) (lf 105181121531399715726917660) (lf 3162411))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (lf 385069) (lf 125908377247941) (lf 15906676933)) (node (node (lf 14161191059) (lf 10940022812) (lf 14161191059) (lf 14161191059)) (lf 12953460909) (lf 14966989007) (lf 130857723101360)) (node (node (lf 7969822190145161560200) (lf 14228676692) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 9076798001593970114710) (lf 1148555360443678942)) (node (lf 12953329821) (lf 1564735) (lf 139103053717661) (lf 3359031))) (node (node (node (lf 1677795335) (lf 3309935) (lf 1677795335) (lf 1677795335)) (lf 3020201997) (lf 1035941177349128326) (lf 2040039)) (node (node (lf 117108525670533) (lf 12886237248) (lf 117108525670533) (lf 117108525670533)) (lf 12550856883) (lf 123709085573265) (lf 17114800375)) (node (node (lf 10478164998020239958042) (lf 16644866148) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 12685107379) (lf 1794139) (lf 3449251)) (node (lf 123708011454609) (lf 12953575599) (lf 12913153249393756520526) (lf 3522881))) (node (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 1695939) (lf 68726792429645)) (node (node (lf 47832446984199) (lf 14228455508) (lf 47832446984199) (lf 47832446984199)) (lf 828761849185206420) (lf 14698602707) (lf 8389615675)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 53332555817045) (lf 3244315)) (node (lf 95119098552453) (lf 11806208975238779502624) (lf 14967038159) (lf 3342667))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473749) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 106115691421857) (lf 53332690051153)) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (lf 4228243471) (lf 5436448837) (lf 16980484301)) (node (node (lf 10268893319) (lf 1376363) (lf 10268893319) (lf 10268893319)) (lf 1396149973036711974) (lf 186922681647172) (lf 16980598971)) (node (lf 14966841505) (lf 68723570810925) (lf 53332555767885) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (lf 8486322024707362447522) (lf 1728707) (lf 1013431976446263456)) (node (node (lf 44533509398537) (lf 11275534360) (lf 44533509398537) (lf 44533509398537)) (lf 1369121227842879504) (lf 14832738445) (lf 17114718383)) (node (node (lf 153933305790472) (lf 13087719478) (lf 153933305790472) (lf 153933305790472)) (lf 136901614297269) (lf 122610110881991) (lf 139104999932092)) (node (lf 35736342732825) (lf 139101174472861) (lf 139103053766869) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3424615) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 5839118407) (lf 1892455)) (node (node (lf 117108257235091) (lf 13087506460) (lf 117108257235091) (lf 117108257235091)) (lf 12953460881) (lf 13893165199) (lf 811059)) (node (node (lf 10537361555) (lf 117661971955796) (lf 10537361555) (lf 10537361555)) (lf 136901614182553) (lf 123709622509721) (lf 9408965512754617893054)) (node (lf 12953329809) (lf 69823350956079) (lf 9298167940976811278492) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3506547) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 180325276237892) (lf 2039977)) (node (node (lf 7822230220957885309074) (lf 15436374118) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387141674136125476) (lf 15101206673) (lf 17114783959)) (node (node (lf 86322065875085) (lf 16913465468) (lf 86322065875085) (lf 86322065875085)) (lf 16845856923) (lf 8255168603) (lf 3244301)) (node (lf 811043) (lf 17114325179) (lf 15101321435) (lf 3375433)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (lf 8412526040113556504708) (lf 7121298999747529801888) (lf 1585320401457348640)) (node (node (lf 918828892453707908) (lf 10939924496) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 6241755205) (lf 139104127590573)) (node (node (lf 118207768879239) (lf 17047027838) (lf 118207768879239) (lf 118207768879239)) (lf 11437260579116744491030) (lf 990910679573217476) (lf 2072701)) (node (lf 14966841499) (lf 95509714816837451367415836) (lf 53332555702301) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (lf 12416524455) (lf 6778626117) (lf 8634112179769926238370)) (node (node (lf 7674638247921714299016) (lf 116558433779736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 6376005711) (lf 9372022478413690945710)) (node (node (lf 84122774184073) (lf 13087801408) (lf 84122774184073) (lf 84122774184073)) (lf 101717107875993) (lf 118211661586583) (lf 69826438225983)) (node (lf 53330676293661) (lf 139100905906333) (lf 139103322218709) (lf 3309873))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 6912794631) (lf 1612349146651181126)) (node (node (lf 86321931657349) (lf 126454307012636) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 1712209) (lf 2023635)) (node (node (lf 14698111123) (lf 16644735060) (lf 14698111123) (lf 14698111123)) (lf 1531963) (lf 136903762026649) (lf 3227907)) (node (lf 106113677893785) (lf 11732696719620923932718) (lf 53332690034775) (lf 3211583))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 180325276221448) (lf 876643)) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 5704933395) (lf 16577650871)) (node (lf 88521223348365) (lf 35738222026781) (lf 104576584825608357357961242) (lf 3326231)) (node (lf 1859747) (lf 17114325167) (lf 140202833862863) (lf 3490121)))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (lf 10846928735012479320070) (lf 869299194036617376) (lf 123710025212113)) (node (node (lf 11745239183) (lf 116557896908816) (lf 11745239183) (lf 11745239183)) (lf 16040452263) (lf 7315496973) (lf 69826438291535)) (node (node (lf 118209782145171) (lf 116560312827956) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651925158) (lf 990910679573102740) (lf 1711436586065559612)) (node (lf 855771900466610318) (lf 103916399665309) (lf 68725718556701) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3375461) (lf 13221666949) (lf 13221666949)) (lf 11342749833) (lf 55531042086981) (lf 1603340847750594596)) (node (node (lf 1812127763) (lf 15771828248) (lf 1812127763) (lf 1812127763)) (lf 97318390276241) (lf 7449862223) (lf 1958065)) (node (node (lf 7969822190145161576596) (lf 16644571200) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 9076798002144061571222) (lf 1720444884026638398)) (node (lf 53330676293649) (lf 9298023808194401632412) (lf 139103322218653) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 127008023109831) (lf 15504007367)) (node (node (lf 117108257235077) (lf 1376419) (lf 117108257235077) (lf 117108257235077)) (lf 12282405043) (lf 53331750395921) (lf 2056371)) (node (node (lf 51131384602653) (lf 16644751446) (lf 51131384602653) (lf 51131384602653)) (lf 8254873627) (lf 1117012018962530456) (lf 3326211)) (node (lf 123708011454621) (lf 106115691372719) (lf 69825498701903) (lf 3408193))) (node (node (node (lf 15944059559941) (lf 3441021) (lf 15944059559941) (lf 15944059559941)) (lf 8707709976289488437388) (lf 1695949) (lf 1925347)) (node (node (lf 47830433718279) (lf 12886278208) (lf 47830433718279) (lf 47830433718279)) (lf 103915996881045) (lf 14430150867) (lf 2056315)) (node (lf 121508719763613) (lf 68723570860061) (lf 14832853147) (lf 3473689)) (node (lf 10773132750418740527108) (lf 11806208975238779502624) (lf 14967070935) (lf 3244363)))) (node (node (node (node (lf 2483101701) (lf 3342685) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 680003) (lf 1013431976714764496)) (node (node (lf 927837190414786694) (lf 126453501706256) (lf 927837190414786694) (lf 927837190414786694)) (lf 8781505959783715618958) (lf 14832738501) (lf 13503584176538449985582)) (node (node (lf 118209782145159) (lf 16644472884) (lf 118209782145159) (lf 118209782145159)) (lf 9076653868811560468630) (lf 1540282755446358086) (lf 139105067180221)) (node (lf 999903581619536014) (lf 106115557138589) (lf 105181121517887267174711324) (lf 3195179))) (node (node (node (lf 1543577607) (lf 3506533) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 117111747289221) (lf 15906676901)) (node (node (lf 12013756563) (lf 11275567132) (lf 12013756563) (lf 12013756563)) (lf 11879686289) (lf 16040730831) (lf 1007715)) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 123709622509781) (lf 1148555360443678910)) (node (lf 15100813469) (lf 35738356244535) (lf 139103053652125) (lf 3408183))) (node (node (node (lf 1677795333) (lf 3342703) (lf 1677795333) (lf 1677795333)) (lf 7315234853) (lf 1035945575395639430) (lf 1892521)) (node (node (lf 117110136348821) (lf 1597603) (lf 117110136348821) (lf 117110136348821)) (lf 12282388627) (lf 14027448465) (lf 16712130791)) (node (node (lf 85837127663781805736280076) (lf 15435915366) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12685107355) (lf 6376104027) (lf 3514795)) (node (lf 8265006124671490523280) (lf 140200686117039) (lf 12913288357932669026382) (lf 3547567))) (node (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 1794255) (lf 68726792429613)) (node (node (lf 10256777044238822162438) (lf 14362673238) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 846776247694688404) (lf 14430134419) (lf 8523833435)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 68725987057755) (lf 3277083)) (node (lf 125905692598437) (lf 1441187619047604256) (lf 17114587351) (lf 3457359))))) (node (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 106115691389105) (lf 53332690051105)) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (lf 7449600047) (lf 6241787981) (lf 16980484269)) (node (node (lf 12282175639) (lf 1925288) (lf 12282175639) (lf 12282175639)) (lf 1396149973036711958) (lf 1531274456545771588) (lf 17114816731)) (node (lf 10403111055) (lf 68723570810909) (lf 68725987057749) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 1859779) (lf 1013430876934635680)) (node (node (lf 82209907429036952849072136) (lf 98966247473176) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783081) (lf 8707854109071898083468) (lf 16040714415)) (node (node (lf 1261025489527685128) (lf 126456051843126) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115288719529) (lf 135804653084887) (lf 1139548160517701820)) (node (lf 53328528777241) (lf 103915996946589) (lf 121510733455517) (lf 3457327))) (node (node (node (lf 10134560903) (lf 3457383) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 6912860231) (lf 61029808365607)) (node (node (lf 99516339626131) (lf 116558702215196) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 16040845519) (lf 679987)) (node (node (lf 12550643867) (lf 123159530176596) (lf 12550643867) (lf 12550643867)) (lf 7084382990303170461848) (lf 136903762043033) (lf 3162371)) (node (lf 15100813457) (lf 69823216705591) (lf 9298154428528259072156) (lf 3391803))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 1477224662940811272) (lf 136354878750888)) (node (node (lf 7822230218758660702340) (lf 1925283) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136125476) (lf 1728595) (lf 17114783927)) (node (node (lf 103914386186381) (lf 17047683198) (lf 103914386186381) (lf 103914386186381)) (lf 9224227824150620029082) (lf 6376087579) (lf 3244303)) (node (lf 1351843) (lf 12819292335) (lf 123710025162959) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 869299194305118384) (lf 12986944728738600452128)) (node (node (lf 1171471) (lf 11275468816) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 7315497029) (lf 139104127393965)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 101717107859607) (lf 990910679573217428) (lf 68726792364093)) (node (lf 12819030159) (lf 106115557187765) (lf 68725987057693) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (lf 11342766217) (lf 6778691653) (lf 1876069)) (node (node (lf 7674638256168252850316) (lf 117657945423896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460911) (lf 7449747535) (lf 1958125)) (node (node (lf 119307280507029) (lf 116561118134336) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297257) (lf 122609976533143) (lf 1720444884832075870)) (node (lf 35736342700049) (lf 7084401006900703232156) (lf 123709890928797) (lf 3309875))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 56630687948871) (lf 1612349146651181094)) (node (node (lf 99516339658901) (lf 16644276252) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 6510223439) (lf 2023603)) (node (node (lf 14698373275) (lf 123159664394326) (lf 14698373275) (lf 14698373275)) (lf 4228358203) (lf 136904298930329) (lf 3252619)) (node (lf 123705863938201) (lf 106115691405495) (lf 69825498701915) (lf 3277119))) (node (node (node (lf 756683911430455428) (lf 3375485) (lf 756683911430455428) (lf 756683911430455428)) (lf 12684992653) (lf 745549) (lf 1007723)) (node (node (lf 30238247673875) (lf 17046986878) (lf 30238247673875) (lf 30238247673875)) (lf 169328817643556) (lf 6107619411) (lf 16712130745)) (node (lf 103914654638229) (lf 68723839311931) (lf 14967087323) (lf 3375385)) (node (lf 1351717) (lf 9371810785588751548590) (lf 15101321423) (lf 3539273)))) (node (node (node (node (lf 873787397950718084) (lf 3359067) (lf 873787397950718084) (lf 873787397950718084)) (lf 10847144907794593103878) (lf 869298094524989600) (lf 123710025212065)) (node (node (lf 13892722831) (lf 117657408552976) (lf 13892722831) (lf 13892722831)) (lf 12819226767) (lf 14027432133) (lf 69826438291503)) (node (node (lf 12282159239) (lf 123157382692916) (lf 12282159239) (lf 12282159239)) (lf 9076653869361651925142) (lf 1761367) (lf 14020088513050138345532)) (node (lf 999887088542466190) (lf 139100906021045) (lf 68725718491165) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (lf 12416524425) (lf 55531042021381) (lf 1603336999258325028)) (node (node (lf 10134659219) (lf 16644243480) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 100949364644900102929432590) (lf 1941713)) (node (node (lf 7969822186296669536392) (lf 138551351017536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 9076770979996205891734) (lf 14093884496544365527102)) (node (lf 10805813401) (lf 9298010295745849426076) (lf 139103053717709) (lf 3506485))) (node (node (node (lf 7305658333200028598407) (lf 3244399) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 118211393151111) (lf 16040911047)) (node (node (lf 117110136316053) (lf 12080930868) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 6510223377) (lf 1728691)) (node (node (lf 10478020867438799962124) (lf 16644833376) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 94905178124558541550665754) (lf 1117015867454570648) (lf 3350935)) (node (lf 123705863905425) (lf 12953575607) (lf 69825364451415) (lf 3440961))) (node (node (node (lf 42333143965709) (lf 3506557) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 1679555) (lf 2056427)) (node (node (lf 47832447000599) (lf 1376323) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571364) (lf 14698586323) (lf 8523849851)) (node (lf 103914386137229) (lf 35738221977645) (lf 9224371956933029675162) (lf 3490073)) (node (lf 10773348923200854310916) (lf 1441187619047702576) (lf 17114587355) (lf 3260747)))) (node (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 811075) (lf 8302034753247350751392)) (node (node (lf 1187857) (lf 16644177936) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 15906480325) (lf 17114718439)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 106115288719541) (lf 1540282755446358038) (lf 139104127525053)) (node (lf 999903581216882830) (lf 139101174472885) (lf 123709890978005) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3539301) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 125908377182341) (lf 15369543845)) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 14027448463) (lf 1007699)) (node (node (lf 50031738724379) (lf 15033983072) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 136903762043093) (lf 1148555360443547838)) (node (lf 10805780625) (lf 69823350956091) (lf 9298167940976811344076) (lf 3424567))) (node (node (node (lf 1677860873) (lf 3482023) (lf 1677860873) (lf 1677860873)) (lf 7315365933) (lf 4765294601) (lf 2040037)) (node (node (lf 117110136283269) (lf 14228414548) (lf 117110136283269) (lf 117110136283269)) (lf 6863008549520194945170) (lf 15101206733) (lf 16712130775)) (node (node (lf 10478164998020239958028) (lf 16644882534) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 12819325083) (lf 6241869907) (lf 3547567)) (node (lf 303139) (lf 17114341567) (lf 12913288357382577635406) (lf 3227973))) (node (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (lf 4228243495) (lf 1794243) (lf 13429720636300764741676)) (node (node (lf 10268893331) (lf 15033761888) (lf 10268893331) (lf 10268893331)) (lf 846777897163456660) (lf 1744981) (lf 8523833403)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 53332555816989) (lf 3293467)) (node (lf 99517145063557) (lf 1441187618913386528) (lf 17114587343) (lf 3375445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14724b4c4490a39 0xc6a4b5c44f0ba2 0x209a189c3130d9e 0xbfa18dc77310d2) (w 0x25b606c8203074e 0xbfa4b7c2d5062d 0x1cca4b8c0d903fe 0x13a428f49738dee)) (q (w 0xf4c1ee824c92eb 0x25de35f873287a7 0x148a4bcc873106d 0x25ee3b787611016) (w 0x1284045497d824e 0x260616482e892ff 0x260e37285f90a61 0x1f944c2c87d1015))) (q (q (w 0x262643e87ba930f 0x48c183898b8ede 0x21cc438498d8592 0x1c444c8c825131f) (w 0x162c4cac60d1327 0x1e340fb49978cf6 0x266600287470e92 0x1cea4cdc0f70245)) (q (w 0x11024cec6cd0da6 0x14342878683006a 0x267e27b87030e42 0x147c4d0c9850edd) (w 0x1ccc36083069347 0x1d7444087c3134b 0x269e40788130eb6 0x143a4d4c6c70a3d)))) (q (q (q (w 0xc1a4d5c7210da6 0x1c0439049ad8592 0x26c62748502935f 0x4244d9c6e50a69) (w 0x26de43e887a936b 0x41400b49b990de 0x1b3429c49bb81fe 0xde417445338a66)) (q (w 0x5424dec6c70a73 0x23d24dfc2dd05b6 0x24824e0c935068a 0x4e24e1c91f135e) (w 0xf6c12649c58386 0x70409c49c787a2 0x272e314864c9393 0x1e124e6c33f1391))) (q (q (w 0x274641289cf90e6 0x143a4e9c7010e49 0x21f43ff49d581ae 0x72449a49d79016) (w 0x21a43c349d992ae 0xb940af89db8f6a 0x277643987d485cb 0xd0c4e047858f0a)) (q (w 0x2786352829c93bf 0x24224f1c86d0fe5 0x27064e089df067e 0x21ec4efc87d1045) (w 0x14124f3c61113cb 0x218436449e993ae 0xcf448448618ec2 0x21a43da49eb8672))))) (q (q (q (q (w 0x23fc4e6893093db 0x2042498c1390386 0x1ec24e6c84710be 0xfac18949ef9312) (w 0x1b9c1f5831693e3 0x27d6439880093e7 0x277c40549f7904a 0x20aa4fcc51d13bf)) (q (w 0x27ee3ec882b905a 0x50a4fec9dd0f65 0xc5a1aac56b06aa 0x27cc491456b8dda) (w 0xd0445b49239272 0x22a64e088a51152 0x1e1c49cc8691005 0x14d24ffc15f0a0e))) (q (q (w 0x1afc3974a018bd6 0x28164fb860a9407 0x27ac47883451239 0x27ae3808722868b) (w 0x1cca503c2d513e5 0x21f43e94a098786 0x28364c487d29417 0x15862b385610c15)) (q (w 0x283e45f80d7118d 0x932508c6cf05f1 0xa041824a138566 0xb0420b4281850a) (w 0x28560db8196850b 0x23c250bc2c905d5 0x253250cc8fb01ae 0x1ca250dc91d01ae)))) (q (q (q (w 0x1b543914a1d8d06 0x1e263ae8788943f 0x11cc3d188210ff1 0x1b7c3794a218486) (w 0x289637086f29447 0x32c513c2d905f1 0x28ae160840e9453 0x1c92516c1f905fd)) (q (w 0xf7c20a4a2f873e 0xda43924a318382 0x1d5c3d24a338af2 0x13d428747a58486) (w 0x28de3738316946b 0x18da51cc21f0625 0xeac3924a3b8d8a 0x28fe382824c947b))) (q (q (w 0x4ca4dac5fd1369 0x34448a4a41836e 0x143a48aca0f019e 0x1d5c3b64a0f8b76) (w 0x290e131824c8edb 0x5a522c8730f65 0x1ca24a1c8eb1286 0x29262de8a478d0a)) (q (w 0x292e403882d0f6d 0xb24526c50505d6 0x20ec42f8804949f 0x294e31b850514a3) (w 0xbe252ac9f70c25 0x8641894a578756 0xf8e1f1824c94b3 0x142243dca0b10f5)))))) (q (q (q (q (q (w 0x20b44034a0b94aa 0x297633c872894b7 0x14ca52fc1cf0265 0x21f44204a618bd6) (w 0x298e37e87329083 0x299636686d70631 0x1872533c7030aed 0x1b1c2824a698b62)) (q (w 0x1e8e3d1824294d7 0x274a536c6db0de5 0x17c43124a6f8b5a 0x16d451e4a718386) (w 0x29d64bb851e94e7 0x26ea53bc58f02bd 0xc624ddc93b11be 0x7ac46c8a798dda))) (q (q (w 0xb5452b4a7b83d2 0x7341d2841694af 0x283650683f894fb 0x1eee3b087bb0611) (w 0xba453fc9ed10e9 0x163c1c38a818e2a 0x2a1643488749507 0x1c52543ca7f0e29)) (q (w 0x1f4c1fc4a898b1e 0x27764ee88709517 0x33409d4a8d87f2 0x2a4636382e8951f) (w 0x1a6c23989e310a9 0x2a56434880e9527 0x21a43f44a979102 0x11ac54cc8270fd3)))) (q (q (q (w 0x1c0439d4a9b8c22 0x220443487be953b 0x2a7e39983050f7f 0x1e7c550c8670e99) (w 0xea41264aa3800a 0x2a843fa4aa5872e 0x1c52550c473000a 0x1c52553c75910e2)) (q (w 0x2aae3098aa99322 0x1472556c2d505f5 0x21cc3f34aaf8ba6 0x16a42bb4ab19002) (w 0xf0c1fe4ab38292 0x2ade1648304956b 0xe661cc83ad0499 0xfba55cc9e50e65))) (q (q (w 0xfbe0ce819706be 0x2fa3aac7570ea9 0x1b0c319475785b2 0x200441b85011577) (w 0x9a412648378eb2 0x25bc17d82f907c2 0x20ac3044abd85aa 0x20b44094abf910a)) (q (w 0x289a561c7c31583 0x1bd43994a27818e 0x1c541f98972958b 0x208c43788810c1a) (w 0x202c40787610eb6 0x161c37b84e90a3a 0x203e1e18ab68ec3 0x1c52563c5890a05))))) (q (q (q (q (w 0x26443094ac98dee 0x2b361e784109597 0x18344fdc9fb07f1 0x27e64fc860c959f) (w 0x1472568c3690825 0x2a3438a4ad389d2 0xba44fe83f895ab 0x2b5e554860c93fb)) (q (w 0x93256cc9df0c19 0x27743894adb8e12 0x2b76561830893bb 0x66256fc82d0fd9) (w 0x1d7c3bc4ae18372 0x14d2571c1290ef3 0xe844e34ae58bea 0x2b9e0dd8417082a))) (q (q (w 0x21d2574c42f0a01 0x1afc2814aeb9272 0x21d44038aed8e2a 0x1ed43db875b0eba) (w 0x1d3c3a680048ebb 0x1d6c40185028e9b 0x1c5417488750d8e 0x1dc4094474f8eba)) (q (w 0x140c4eb8aae8eb7 0xa2c20747b589d2 0xa2c20948038522 0xf5c18b48078522) (w 0x2bc60a3819895df 0x1d3a579c42f1231 0x123c3884af586f6 0x2be614f83fc95ef)))) (q (q (q (w 0x1b6257dc2d505ed 0x1d7c3e24afd86c2 0x2bfe0a3817e8f8b 0x90a3afc75f0f71) (w 0x81457d47b99546 0x2c061928aac9547 0xba2581ca990c25 0x2c1e3608b058eba)) (q (w 0x23c457acaf506f6 0x1e7c1214b0991ea 0x2c2e36283048f3f 0x11ca586caeb0a05) (w 0xe3c12647f58fea 0xe9c1ca824c961f 0x2c4635f8714872b 0x1d6440088710a02))) (q (q (w 0x184c54c84649627 0x2c5e0a48576962b 0x282a58cc7070bee 0x21cc3b84b1b8b12) (w 0x25e43f34b1d8f66 0x2c860dc80b2963f 0x1c2591c03305f1 0x9a417c4b258052)) (q (w 0x1fae42f87ea964f 0x2f416f4b298eea 0x2cae5948128817b 0x1422596cab10a09) (w 0x2bea597c7591002 0x1f5c1fe4b31864a 0x2cd602f888e9667 0x4a459bc31b0c25))))))) (q (q (q (q (q (q (w 0x2cee192896e9673 0x2cf60d981a71185 0x1dc259fc6c10e65 0x16142804b4193ea) (w 0x1d243a380049687 0x1d6440085028e8f 0x2d164c287b08e93 0x3dc4cd89a10a41)) (q (w 0x16243064b4789d2 0x2d2e0d3860c9693 0x1d8256ecadd0a41 0xfac3a247618ba6) (w 0x2b6e33b8ada969b 0x140c5a7cb410245 0x1dce434877296a3 0x2d560918b538fae))) (q (q (w 0xc2a5abc7010e79 0x6ec4034b598776 0x1740944807874a 0x2d760dc818096b7) (w 0x1b1c2904b5f8102 0x1bdc1e18ad496c3 0x1d64438871096c7 0x2d9e0a2817c96cb)) (q (w 0x1c525b4c081015d 0x21c45b5c2e90d82 0x18423acc7590f66 0x49a3d9c52313be) (w 0xaf405748719652 0x2dbe21f851496db 0x2dc647e85d31219 0x2dce27c82dd0db1)))) (q (q (q (w 0x3245bac145017d 0x2de61f2874496ef 0x2daa571cae3105d 0x2aa5b5c8770f6e) (w 0x1b40584b7b80ce 0x2dfe0a4817c96fb 0x14d2582c3871609 0xd8c36c4b8189ea)) (q (w 0x134c3044b8386ca 0x11cc4f1881e970b 0x2dea2efc5df13c7 0xd741d84b7b80f6) (w 0x2e1e0bd82650763 0x2725bcc70916f1 0x5140cb4b898526 0xc3456185209717))) (q (q (w 0x2b0e1cd8b0e861b 0x2df2134c2690769 0x91c1dc4b0f8586 0x27bc17443b38766) (w 0x27be25c861e8773 0x10bc38c8aeb0a01 0xe040d283fe96fb 0x2c162ca8b04971b)) (q (w 0xc5a5c7c87d1069 0x1d3a5c8c331020e 0x1c525c9c3870b2a 0xe1c2ca89b115d6) (w 0x1484361864c972b 0x10441568ac2972f 0x16544d84b99882a 0x1c8c31e82f69737))))) (q (q (q (q (w 0x18f637986cb0d9e 0x104420b82b907a5 0x2e7e2a18a22973b 0x1c8c36a826305ed) (w 0xabc20a4ba184ce 0x2e9616284149747 0x140a5d3c0950161 0x21a44404ba98b2a)) (q (w 0x2eb62a486f29757 0x2ebe20a82650821 0x11b25d8c7e708d9 0x2a1441c4ab19562) (w 0x2a162f385309073 0x2c8e16a8b231661 0x2ece27d85e10a61 0x140a5dac1151285))) (q (q (w 0x9325dbc97513ae 0x1cfa5dcc3910742 0xaec1264bbb8be2 0x2efe15d8416977b) (w 0x1654586cb0d0e29 0x248a5e1c6f71783 0x82c17b4bc581da 0x210a5e3c24705ae)) (q (w 0x15418c4bc990e6 0x2c7c2344bcb80a6 0x1a5434b8a20963f 0x2f3e3618650979b) (w 0x299418b8291044d 0x15d40a84bd18dae 0x26c44eb85208aeb 0xbea5e9c4e90892)))) (q (q (q (w 0x2f56069813b0052 0x1b1441688490ca1 0xf545dc48139026 0x2b325ebc415082e) (w 0xaec157824d1772 0x204c1864acd97ae 0xe6c5df430d8a42 0x2efe57587169027)) (q (w 0x29443194bd98a0e 0x2f7633c872297b7 0x271a5d5cbab1089 0x2f7e20884170576) (w 0x2002423c85f108d 0x2bcc28248019792 0x17ac3124af389d2 0x2f860878a7a9793))) (q (q (w 0x2f8e26c85e70c49 0x18825f2c5b30c4d 0xc625f3c5e10b46 0x20ea5f4c20f01da) (w 0x9c09a483b90be 0xd641344beb8272 0xbfa134c2fb05f2 0xa2c20a4bed819e)) (q (w 0xe6c56189c717df 0x105c15c89c697e3 0x25414e4bf38822 0x2b0c5f889c7055a) (w 0x18e25f8cbf30736 0xbe40f786d517ba 0xf545de463985fe 0x2ef62088417079e)))))) (q (q (q (q (q (w 0x9325eecbcf0a41 0x51c1b34bf5879e 0x1b9c1ec831497ef 0x2fee29e8b8097f3) (w 0x2ff6013802905fd 0x202a5ffc6830e45 0x10bc2908637171e 0xbda405c6290892)) (q (w 0xa345214b8f943e 0xbe417f82d71487 0x1fb42354c01882e 0x35c28847ed905a) (w 0x301657587109807 0x1cea603c3d31745 0x13d46014c098d3e 0x1d563aa80049817))) (q (q (w 0x14ca606c5e10a65 0x2fbc18a4c0f8bd2 0x88c18c4c1187aa 0x304e04a819c8447) (w 0xf8a60ac0930161 0x165438a43e387d2 0x306612483b4982f 0xc5260dc20705f5)) (q (w 0xfa439e8c1d852a 0xc6260fc6e70e02 0x308616a896f0522 0x932611c6cb0e45) (w 0x309636587051842 0x25ba613c6290c9d 0x2c9c17d4c298dd6 0x30ae2f489b2964f)))) (q (q (q (w 0x1f6a596cb2d08d1 0xa4c0ce47db8fba 0xc4a616c3e70626 0x13940594c2f8516) (w 0x112431486509863 0x2af66108abc9867 0x30d616a8c1f1549 0x2a261bcadb0e79)) (q (w 0x105261cc049009a 0x38a61dc1c9138e 0xc5261ec00f000e 0x21a44224c3f80a2) (w 0x21a61808be0908b 0x2e8a5f0c5ad0a1d 0xe8c1c9824d07aa 0xe8c1c9824c9747))) (q (q (w 0x91412483b69883 0x31041478b56876f 0xf546178414851f 0x2ede2748bb6985f) (w 0x4d2621c02b0a21 0x1bdc3984c45820e 0x1cfc3528ada988f 0xeec39f4c498e86)) (q (w 0xb5408389f29897 0x9341f2873e989b 0x19c43914c4f95b6 0x104417c8c010daa) (w 0x1b2c3a14c01873e 0x9ac10547418e82 0xc44bf402f805e 0x25fe0268b888e87))))) (q (q (q (q (w 0x8a2017c1e7005d 0x7a4112422983d2 0xb7e0f582de844b 0x1ab233bc6770e15) (w 0x108c22d46738ce6 0x18b6213862c88b7 0x89a220c4210881 0x108c22e422783d2)) (q (w 0x19c6338869088bb 0x822105c1e70415 0x79c106420983ce 0x1a463708b3a841b) (w 0x313205ec3630179 0x150460543638646 0x1c2e0f38a428d5b 0x19fa340c6690d01))) (q (q (w 0x78410a467f8cd2 0x7860f08216842b 0x10e20f1c1e305a5 0x106c22942178832) (w 0x7d60ef81f485a7 0x1a6a21cc66b0d39 0x19b431544538cd6 0x7de0ef81f68c57)) (q (w 0x2e4234dc3251645 0x72c5bd469d8dc2 0x2c8e1d48ba09487 0x2f1a59dc0f71789) (w 0x7145f9424b8496 0x2e263668bd096f7 0x2f324cfc47f133d 0x7145f84b918cd6)))) (q (q (q (w 0x77e0ef89989743 0x123a9c7530009 0x1d44002474b8e96 0x1d463cd8242800b) (w 0x90a3cdc79d0485 0x1e9c14442438f42 0x78e3d781e28513 0x11ca1abc7c706ad)) (q (w 0x1fcc239479d8fe2 0x1e9e3fb84728f43 0x11ca3d7c7f908e5 0x1ff425b44738ff6) (w 0x15b640b856c896f 0x18aa3e3c8310c55 0x218c364462b9066 0x1b2643286c88fe3))) (q (q (w 0xd5a2b6c87d0ad9 0x21cc3f8435790e6 0xa2642f82888fe3 0x1dda25bc85f096d) (w 0x1f743c54777905a 0x1da63ee87688f17 0x1e723a8c86b0ea1 0x21b43a5479d90d6)) (q (w 0x1e6e436879a8e97 0x1e3a3d0c86d0f41 0x219c3ca478f90ce 0x1f7643387de8f2b) (w 0x1f823e3c8670f8d 0x216400247df90b2 0x90e42c8242800b 0x1dfa3d3c8590f4d)))))))) (q (q (q (q (q (q (q (w 0x20843a9477f9042 0x1ebe41087ae8ea7 0x1e623c0c7d10f01 0x11ec00b47998fa2) (w 0x1096212801688f7 0x5a210c421002d 0x109c00b44238846 0x11de23b8016884f)) (q (w 0x5a23fc47f002d 0x24ec00b47d191f2 0x1fce49680168fc3 0x5a3fbc93d002d) (w 0x22ac00b47f9924a 0x1ff649f80168ff7 0x5a40bc913002d 0x231400b48219126))) (q (q (w 0x5600a8480802f 0x1202416c8dd0901 0x44240400d801a 0x1206473882c8023) (w 0x2f2316c1ed0c59 0x7b421340bd83d6 0x18ae0f2862a884f 0x1f420f2c1e50f8d)) (q (w 0x237c3f047c791aa 0x1f8646d87f28fa3 0x1fe23f9c8e10fed 0x228c3fd47f791b2) (w 0x1fee47187fc8ff3 0x20823fec8d7102d 0x22ec00b4817911a 0x208623c899e802f)))) (q (q (q (w 0x1f82147c403051d 0x1ee2201c10b0202 0x82a3dcc2cd0596 0x20b617d8b270052) (w 0x3400880151285 0x1f14183483192c6 0x1c9242cc8871067 0xed417c485f84e2)) (q (w 0x218e36a8709164e 0x1f1a432c3e3146d 0x246a433c0c501aa 0x112c3a6486b8892) (w 0x21b628f852309e2 0x21ce16a81ff05f5 0x17b443ec4d90c39 0x224e27c8420911b))) (q (q (w 0x1f1a451c51513aa 0x25d2455c10b0202 0xf7420a48c5934e 0xa3e620828f07bb) (w 0x104415682b917e9 0xf5420a48dd882e 0x237462082ad11cf 0xa3e147841091f3)) (q (w 0xb5c489c03305ed 0xa34126824b8496 0x300420b84111646 0x13b42758aa0924b) (w 0x24ee5a08508925b 0x24fe2c4893d8252 0xba24cccb0308d9 0x267e52289f514d6))))) (q (q (q (q (w 0x1ca43928267147d 0x1d3e583874e84cf 0x28fe36f853f0de5 0x25ba535c7010e7d) (w 0xe7c4924aa18236 0xcc136820a924b 0x1c9436a82f705f2 0x92c17c4b038e52)) (q (w 0xab4126424b85ae 0x3bc3a642b98572 0x298e2e78a62960f 0x502591c0c70fa1) (w 0xb5c5fb4141816a 0x1a4c2e5873a978b 0x17d427d8ab2978f 0x44c05f4ab38e06))) (q (q (w 0x31c0a282d909fa 0x258c15c889e979b 0x143b54bd191d6 0x3bc091476b81fa) (w 0x2fce4f2860c97e3 0x2fd62bd85cf14c6 0x3bc600c2d1060d 0xc7c08d8aee9817)) (q (w 0x2bbe49486ed05aa 0x1832626c57b0a01 0x314e2bd8c518b9e 0x24aa62ac6e514d5) (w 0x140a495c3d707be 0x208c4fa89b712ee 0x20c262bc60d104a 0x1c143924c598be6)))) (q (q (q (w 0x31763b9812898b7 0x317e2fe83df18a9 0x82a628c57f18a1 0x3742874c6184c6) (w 0x128c2d2883098c7 0x128e38089eb0e4a 0x20c2632c0df0a1d 0x1cba633c5fb0bea)) (q (w 0x1ec05948839106 0x31ae360830498d3 0x2a2636c3df0825 0x31c60498c6f8102) (w 0x1dba583c0f3160d 0x26dc4d24c73936e 0x269641788230f8a 0x1f3a63ac5870c25))) (q (q (w 0xf361a783cd0486 0x144c25080310881 0x1c423e7c0dd0302 0x17ec2994c778cde) (w 0x31ee37d871498f3 0x4644a14c7d86ea 0x4745da4c7f8226 0x9ec13e8730976b)) (q (w 0x107420c85009903 0x32161f58c549907 0x1a02643c1bb18d9 0x1224644c79d109a) (w 0x3222645c66904ae 0x323612b8c898cd2 0x9ec13c8c6b1901 0x323e12b868098d7)))))) (q (q (q (q (q (w 0x324616a831f05f1 0x11ca649c3eb14d5 0x9e4185476d8eda 0x19a463b4c9584f6) (w 0x325e129871898ef 0x10d441b4c998cfa 0xdbc63d4c9b8cf6 0x10e0218650993b)) (q (w 0x327e13e8279184d 0x140c28484351259 0x12d43264c839906 0xe7c6484ca18962) (w 0x10e02080429947 0x1fd2652c6290c65 0xe7c57d4ca7899e 0x46c18e4ca9863e))) (q (q (w 0x1b543924cab8dda 0x19ac3974cad85fa 0x1b143194caf8cde 0x32ce24986329963) (w 0x10a65ac69f0e81 0x13d42894cb78c52 0x32ee33c87209973 0x175430884af0e5d)) (q (w 0x32fe1df83f8997b 0x11b2660c0370841 0x1a1c1054cc389ae 0x331e33f8710998b) (w 0x48a64bc257192d 0x71460a4cc98eee 0x13d406e85129997 0x33060f38cc0999b)))) (q (q (q (w 0x20de2428489106d 0x1cca42bc85708a5 0x1bfc3984ccf8baa 0x334e34389ea99a3) (w 0x13740574cd58752 0x11542654cd7812e 0x17ec04b84dd0d42 0x312415d84128997)) (q (w 0x19fa350c3df0376 0x114a66cc7af10a2 0x1a1c13a4cdb90ba 0xdbc65f4cdd8102) (w 0x3400887f2997f 0x103a3f9c953002a 0x6e444f495387aa 0x2cae595846d09ae))) (q (q (w 0x2a663088a9908d9 0x1cca62ecc5d0fad 0x24f266fc7d3136e 0x2ed429a4ce1885e) (w 0x1f6c1fc4ce38dda 0x339e4fa850499cb 0xfe2674cc5d07f1 0x2b8c3084cdf99be)) (q (w 0x33ae275850095c7 0x33b63b987d707f1 0x33be1fe887b0e69 0x33c62de85a91061) (w 0x33ce63f8c670a65 0x11b267ac3d31891 0x135c67bc7750fd6 0xf4c61b4cf9824e))))) (q (q (q (q (w 0x11a261bc2bb055e 0x3746484cfb8866 0x7142094c91873a 0x29244184cfd858a) (w 0x144424e844099ff 0x240658d018a1e 0x17140dc80aa9a07 0x341623e809709ba)) (q (w 0x1c8a546ca8d1591 0x2fcc4b94d078e0a 0x3426256860c97e7 0x315454e8299189d) (w 0x1a6c1054d0b99aa 0x1c8a686c32515f6 0x343e1268aa50d0e 0x1102688c6f715ad))) (q (q (w 0x144424e8d13801a 0x1f144254d158a1e 0x34661f68c489a2f 0x2b5268dc3a7072a) (w 0xfe256ac58f0702 0x173c3d749dd93ba 0x173c3fa4d1d8baa 0x162462b4d1f8baa)) (q (w 0x31362758c4c9a43 0x143a691c8610ffd 0x1cd2692c4f50a7e 0xeac5244d27910e) (w 0x34ae08d89f29a53 0x2aa696c5790c19 0x2b0a697c18f0306 0x2dec5d08b990532)))) (q (q (q (w 0x161c3064ba1838a 0x34ce1ef840e9a63 0x161426ac4d50c25 0x34de2c7860c9a6b) (w 0xaee15d82af0499 0x34e60f581e705ed 0x5a69dccd507a5 0x105a69ec0dd01be)) (q (w 0xe7469c4d3f858a 0xac40574d419176 0x1f4c4c483069a87 0x34f60658d3c9a8b) (w 0x1422599c7731665 0x19d43164d4793ee 0x19d64fb85028c5b 0x244c17c49f78c1a))) (q (q (w 0x15ce2b986769227 0x1cba6a4c4fd0849 0x1cba6a5c60d13ca 0xcdc3794d4d8dee) (w 0x34ae16a8d2a9a9f 0x177a6a8c0830301 0x16dc4d74d538afa 0x2540574d558d0a)) (q (w 0xfb439e4d578562 0x30d46864d598d4a 0xe5417c4d5b864a 0x24c0544d5d81ba) (w 0x1c8c1368b309abf 0xc943808c351ab6 0xbc36b82fc986b 0x244c66282f69ab7))))))) (q (q (q (q (q (q (w 0x331636586cf0e46 0x49a661c05f1985 0x327c1fe4d6188c2 0x10b433d86329ac7) (w 0x359e24f84409acb 0x184a6b4cca10c21 0x8441824d099a12 0x84c1844d6b8782)) (q (w 0x1e7c3a98b071adb 0x12ac3264d6f8f46 0x35a66b484af895e 0x10e26b8c4630251) (w 0x94057485590aa 0xa8c1ff4d738162 0x35de10c83149aeb 0x7d26bcc5f30a61))) (q (q (w 0x10dc2844d7b84ba 0x1d14349864e9afb 0x35fe38a86f50d7a 0x116a6c0c37b0e25) (w 0x195e32b8d838986 0x1bca1b0c3610ced 0x24026c2c6df0a8e 0x11e42e14d878cbe)) (q (w 0x135c30845c38b92 0x9404645c98362 0x2d22012c0af0162 0x3b4189408d835a) (w 0x362606782f89693 0x6640cb82970139 0x362e3738b56813b 0x363607f81050f8d)))) (q (q (q (w 0x363e4c285cb0a39 0x14526c8c54f1449 0x1a0c3904d938b5a 0xf64373828e9b2b) (w 0x2e8e5d18bbc851f 0x240a5dec6b70e41 0x1bac1114d978cb6 0x36662a786f28447)) (q (w 0x2f6635e86c317b1 0x1afc41e8a5b0a0d 0x2f665ec87170c66 0x29b26cdc04b08b5) (w 0x1ae43914d9d8a9e 0x26443074d9f882e 0x264635f851e8c1f 0x277e30689df0a3d))) (q (q (w 0x27aa6d0c10f0a69 0x1a94620840f0d62 0x2a9c43f46b196ae 0x163c1c389730dee) (w 0x368e3438728954f 0x4ea6d2c6bf15ad 0x2540ca4da780ce 0x22ae03388aa9b53)) (q (w 0x36ae0878a650a6d 0x36b629a84c108b5 0x1b7c27e8daf8a6e 0x41403387c69b63) (w 0x41409c4db381fe 0x10426dac061037e 0x82a6dbc81307a6 0x4ea6dcc0370c7e))))) (q (q (q (q (w 0x277a6ddc135008e 0x1c626decad70d7e 0x2c9c1054acb9596 0x2040594dbf85f6) (w 0x2f3e5e789689b83 0x2ba26e1c6af0e75 0x1d826e2c96913ae 0x240c6e3c90d0892)) (q (w 0x19426e4c6dd0db6 0x263c42387150d7a 0x13a44b4880d1022 0x1cfa6e5c4490b0e) (w 0x19c0984dcd8daa 0xa2c0544dcf819a 0xa6460e4dd1812a 0x44408b87c6983b))) (q (q (w 0x375627a85369ba7 0x1f1a6ebc0c70f8d 0x1a426ecc0df0196 0x30fe16a86e1187e) (w 0x1aea6edcd3b0d61 0x14226eec679099a 0x11242914ddf885e 0x378e02882269bc3)) (q (w 0x37961d285bb13a5 0x1bd46f3cab90c19 0x32226f4c7230af2 0x27343264deb84ba) (w 0x1e3c3fa4ded8a46 0x37c64e686509bdf 0x29aa6f9cb2f0fcd 0x2c9c6dc4df58db6)))) (q (q (q (w 0x18a42178a529b73 0x37e629e8a349bef 0x2e5e4c28841172d 0x1ca26fdc28b044d) (w 0x2eac3984dfd8b5a 0x2f6e5ed85049757 0x2a8a47cc1db11f1 0x36460d4aa3874e)) (q (w 0x150c08e8a609bff 0x380637082d51796 0x375a701c2650151 0x13bc4ef4dd781b2) (w 0x381e2be85cd1c0b 0xdfc64bcc9707fd 0x382e07b85209c13 0x1eda706c3330509))) (q (q (w 0x11a2664c2e91992 0xd42874e0f8fd6 0x211c3284e118a1a 0x69c49f4e138f82) (w 0x385649d8122927f 0x188270bc1a70b12 0x69c3094e1983b2 0xbe416c8cc09c37)) (q (w 0x199447b4cc185fe 0x387e0d981229c3b 0x1422660ccc10a25 0xf0c4d34e218b12) (w 0x174c0464e238ba6 0x389652582e8811b 0x672713c6a50e81 0x275214dc7410536)))))) (q (q (q (q (q (w 0x13943114e298a96 0x38b63b180789c57 0x3022717c09b0339 0x15044da4c098dc6) (w 0x179c4f749b589ea 0x1a8c2f6874093df 0x38ce26b89989c63 0x28c271ac3a50e51)) (q (w 0x19042894e378582 0x38be2f78e2e9c73 0x1d0271dc5f10e81 0x1c8a71ec6a30bfe) (w 0x38fe34687010746 0x3562720c8331029 0x136c3124e438e02 0x391e3af883e9c8b))) (q (q (w 0x14da724c1c10821 0x14d2260c5350982 0xbe2725c6df0a7e 0x276c0ad4e4d867a) (w 0x150c5004e4f85d2 0x394e19b82f89ca3 0x388272ac3431b09 0x144272bc7d513ea)) (q (w 0x392a72cc50f093a 0x35141fc4e5b8bf2 0x3976349864c9a8b 0xd961b2835f0e7d) (w 0x1bca72fc6f71411 0xe045b14e618686 0x39960ea86229cc7 0x30aa733c1c70c49)))) (q (q (q (w 0x14c29a4c2b8232 0x115c2994e698a62 0x39a2736c1191cd7 0x39be36f84f50a7e) (w 0x14da738c1190a75 0x137c3134e7380a2 0x39de0e786209ceb 0x110273cc1bd0c41)) (q (w 0x49a73dc6830d0a 0x174c72f4e7d80be 0x3a063d482a49cff 0x283a741c4570a75) (w 0x3a1627a854101a2 0x39a2743c38705d1 0xfe2744c6cb0da6 0x4140984e8b834a))) (q (q (w 0x4cc19a80e89d1b 0x17c43114e8f8272 0x3a4e1cf8e0c9d23 0x30c16c84fd017d) (w 0x17a430e4e958206 0x3a6627c850e9d2f 0x1892683c6831a0d 0xa3435d4e9b8bde)) (q (w 0x39ae0868e6a9d3b 0x141274fc5e114cd 0x1b4c3904ea19c4a 0x125c24d850d1d47) (w 0x3a961e183068937 0x39a2733c5f11ccd 0x1f146934ea789f6 0x3aa64f387349a4f))))) (q (q (q (q (w 0x138c755c0830165 0x3abe3728e429d5b 0xfe270ece1d1281 0x116c2984eb1835a) (w 0x35c2a08a349d67 0x2b9627d8ae4946b 0xc6275ac4fb0a69 0x1bb418e4eb785ba)) (q (w 0x3aee3808d949d73 0x27ca5a6c6e71699 0x1bca6e6c3eb1b9a 0x15e465d4ebd8a9a) (w 0x1b5c18b4cbb8c66 0x3b062d6850c9d7f 0xc62761c5ad135d 0x35c17d4ec58442))) (q (q (w 0x3b260e181349d8f 0xd60158035026d 0x1bb4024804b1b55 0x2e063768b80826f) (w 0x36ae18b82c705d1 0x3af2649c6e71925 0x4c2765c6e10662 0xfac18e4ecd839e)) (q (w 0xc8417c4ecf8dce 0xc841008aac9da3 0x3b4e1bd83f8955b 0x1f4276ac9a90611) (w 0x252c008800d002a 0x2f161f28bc49297 0xac41268adb072a 0x34c3e84ed7857a)))) (q (q (q (w 0x11646a447d18186 0x352637485330a6a 0x11ca509c2a71425 0x288276cc4930aba) (w 0x85276dc3c70792 0x3b7632686510506 0x3b7e2c386f71a95 0x1fe2770c5871625)) (q (w 0x22d40068011002a 0x13e40658756916b 0x168427d8e9e9dc7 0x3b961af81509d3f) (w 0xc1a6c5c3e31b15 0x26144c480f71352 0x3ba61ac824c9dcf 0x3bae392872104e2))) (q (q (w 0x3bb601980270471 0x35e23dcc7b905d1 0x29026bcc6e509f6 0x3b940cb4a41820a) (w 0x1bdc1c38a889dcb 0x3bbe3d28cda9513 0x4d2778c3850e29 0x15142994ef38aa2)) (q (w 0x13a44054ef5821e 0x30cc4e685229017 0xe0456b4ef78892 0x33b40914ef98b1e) (w 0x3bee132823899db 0x35da77ec2651dd9 0x5b40564eff87aa 0xc946c8416d8162))))))))) (q (q (q (q (q (q (q (q (w 0x3bd62f48ef49e03 0xc4a781c42f0c6d 0x3c1e10c8f0587ce 0x3c2627281d70161) (w 0x27aa501ca030a3d 0x1b5c17d4f0b8d0a 0x1a7c3718b569e1b 0x3c4619e8d849e1f)) (q (w 0x234a789c7bf0e61 0x150c53648d38cca 0x3c5e19e8ebc9e2b 0x3c6637b85d30e5d) (w 0x184a4d8c5871361 0x68c0944f1b89ae 0x204c6038ac29e3b 0x1940984c079b6e))) (q (q (w 0xcc46c84db78216 0x392619f8e489b23 0x189a78fc6a51881 0x1bf43f84f218976) (w 0x3c9616d8bf69e47 0x4ea793c5870e9d 0x1892794c33f00d6 0x14f45f04f2b89ca)) (q (w 0xe945244f2d89ea 0x52433b86d89e5f 0x23a205ecb83017a 0x107c0f248d391a6) (w 0x107e20f862a83cb 0x392a315c325187d 0x35c3e848e989ea 0x30fe19088728fa3)))) (q (q (q (w 0x126a725c4f51cb5 0x1b7c728449b8932 0x396e36d873e9ca3 0x36da76cc6691db1) (w 0x16944104db7865a 0x218e38088629043 0x36c264dc5911935 0x35c4514db1801e)) (q (w 0x2b560d68ad49147 0x3412798c1a71635 0x69c6904d0588ea 0x39400480ea9a43) (w 0x3ae27c8d0281cb 0x342a41bc487106d 0xc947004d038dca 0x38060fc8ca89a17))) (q (q (w 0x3cce2bd858508e5 0x1ca465686d31c71 0x3741d585bb0e4a 0xdc119820a9c73) (w 0x1b54136851305f2 0x28f465687290da6 0x82e2dd80dd0756 0xc0c3aa841f10c1)) (q (w 0x25cc225844901f2 0x26144db851d0a3e 0x140a119c8d31c3a 0x10bc21882330ffe) (w 0x97c777423389d2 0x1114224834f0792 0x1cbc65787110e2a 0x26dc43b851d12e6))))) (q (q (q (q (w 0x14043ff8a5b130a 0x8ce46984e90466 0x1402136c1f305d5 0xc0e274842f1562) (w 0x107e38185a91479 0x30ca558c62d0db1 0x199447a48019002 0x3bbe24f8728995b)) (q (w 0x3b1a512c3251449 0x1b343678c031b72 0x153419e80d70de6 0x26244c28ed49807) (w 0x13c407885209b73 0x18da79ac4491dab 0x1882723c2eb1c8e 0x26844ba4f378aaa))) (q (q (w 0x34c20149a18246 0x3ce607b8bd28807 0x1b1c38a8aeb1751 0x2c2c3274f3b8d82) (w 0x1102585c27d04f6 0x193279ec0370c7e 0x3cfe314864d8892 0x3d0634383a90e51)) (q (w 0x362201fc03f0429 0x1c07442158672 0x207c2ee4d89801e 0x112429045dd8f42) (w 0x261e4c38e0a903f 0x345e6198d170611 0xb4607c82d10611 0x27d42c88af70a01)))) (q (q (q (w 0xce47794af7931e 0x369e0698da69e87 0x3d1608180c30269 0x4ea7a3c0ed1ded) (w 0x8e27a4c54b03b2 0x3c84310421b8436 0x137c2d986229e43 0x157c2b186089e97)) (q (w 0x3d3629e8ec08abf 0x3b427a7c3df1775 0xdfc38a4ed185aa 0x35d60d78d749ea3) (w 0x5f414b826f1dd1 0xa5e0cc8a1502f6 0x234c2eb85d91441 0x3d4e16582e89dd3))) (q (q (w 0x3d5627084db0019 0x121e30884870c19 0x1d1a5c8c8d31721 0x234c002474791a6) (w 0x1d2e469874a800b 0x1d52496c8d31259 0x234c3a6475591a6 0x1d4e46987528e9b)) (q (w 0x1e923d1c8d30f45 0x234c3cf47a591a6 0x1d4646987508f3f 0x90a3cdc8d30f35) (w 0x234c436424391a6 0x320e4698c8290db 0x28823b5c8d30ed5 0x234c1e64a2191a6)))))) (q (q (q (q (q (w 0x2c1e4698b06879b 0x3b6a6b7c8d31add 0x234c3dc4edb91a6 0x234e2678a208f73) (w 0x3d5e45b854112a9 0x3d5c29f854d115d 0x30406689429eaf 0x1d4c3cb81e09eb3)) (q (w 0x3d763d3881a9eb7 0x221a7afc7530f45 0x8641264ce599ca 0x1b2c36a87050632) (w 0x3d8e3a987909ec3 0x227c0e5806d0271 0x315a7b2c8cf116e 0x15ec4fb4f678ba6))) (q (q (w 0x3dc4d04f698b9a 0x3db63aa84729ed7 0x3dbe267844508c9 0x104a69bc1ad1a6d) (w 0x3c4c55b4f7183a2 0x3c4e10886970792 0x13f437681150a69 0x127624e8eee9ee7)) (q (w 0x1c82777cf1f16ad 0x15143134f1f8daa 0x1b045824f7583b2 0x9c40c04f77972a) (w 0x2c7c3194f7984e6 0x3dee1918c20963f 0x16625c0c10f1701 0x14ca2ccc79d1032)))) (q (q (q (w 0xeba40ccd4908b6 0x2bea7bec2450492 0x17343fa4f7f8642 0x10ac7b64f818ba2) (w 0x1bae3758ec49f07 0xc1a762c0df0a25 0x39c27c2c2c901ee 0x174c119445988b2)) (q (w 0x3ec7b642338dee 0xb7c36c4e7181f2 0x3e1e3bc81249edb 0x1b7c73784f51d65) (w 0x3e2e36d873c9f13 0x378e18a8de3062d 0x1d327a4c0d51e91 0x3dc2914f8d808a))) (q (q (w 0x336e3d28cda9f1f 0x6627c8c4f10fe1 0x3340984f93827a 0x3e5e07c851e9f2b) (w 0x20ca7ccc5c70c41 0x43c09c4f9b81da 0x174c71185229f3b 0x3e862d786229f3f)) (q (w 0x38427a6c4f51e99 0x14d27d1c5ad09ea 0xf045104a6594ca 0x3e9e08481309f4b) (w 0x28827d4c18d02f9 0xddc3d24fab850e 0x25dc4b44fad86d6 0x348a7d7c985136e))))) (q (q (q (q (w 0xe045d485951e76 0x3ec62c38af49a47 0x2f3a7d9c37f1441 0x3ec5ee4bcf8892) (w 0x6cc1fe4bdd88a2 0x241c33289629f6b 0x258e1f58bba920f 0x14ca7dbc5ad1b29)) (q (w 0x1b3c17b4fb98212 0x14dc6cd81329f77 0x39ce02a8e729b37 0x2f3e4c28841179d) (w 0x3e127dec05508b5 0x216439a4a0d941a 0x3dc1e18e231352 0x261440f4fbf8ba6))) (q (q (w 0x3b743a987969f83 0x26a43258a9e9f87 0x3efc2e98e231f3e 0x2e4254fc0f70786) (w 0x1fb44244fbf8afa 0x25a4361864c8fdb 0x3c644408a95108a 0x174c3044fc58ba6)) (q (w 0x3f2627485009f8f 0x21664d389a910b1 0x269e1e180f71cbe 0x1c44575caeb15d1) (w 0x3f36027845a9f97 0x2c1a7e7c42f0a09 0xf5c20a4fd180ba 0x82601982089fa7)))) (q (q (q (w 0x3e3a7eac36905d1 0x35ec3194f8f8ba6 0x1a543974d7b8c6e 0x10bc4cf4fd78baa) (w 0x17ac29e861e9fb3 0x16046754fdb8b5e 0x1d444264ceb885e 0x3f7e1dd8ed29fbb)) (q (w 0x13e416e811116ed 0x11b4246861296ef 0x32cc3094fe189a6 0x1eaa7f1c4d3085a) (w 0xa9402e805b0e96 0x3f96278874c8e97 0x3f9e07880f50ea9 0x3b4a7f4c32112dd))) (q (q (w 0x163c5a54feb8366 0x3fb619384149697 0x1e4a7f7c5850c25 0xeec1fc47938f36) (w 0x1e4e3c981e09fe3 0x3fce1e283bf0f45 0x2bda7f6c3d71fd9 0xac28a4af789d2)) (q (w 0x2dbe06d8b6e9feb 0x3d0a7fbc0611481 0x314c6444f43819e 0x3fee35e864e9ff3) (w 0x13527cac06b1f29 0x3ec3a644d58b16 0x2f761098bdc9ffb 0x193e13f82870c9d))))))) (q (q (q (q (q (q (w 0x8e2645cc8b0c65 0x1a027ffc20f03de 0x2dd2800c74d109e 0x1984106500385ba) (w 0x14e43638ac6841b 0x324a802c75f13ea 0x114429050078be2 0x89a804cfe70eaa)) (q (w 0xa4e0ce804d0526 0x402e0de8ecf07d6 0x32ce21a8cb30a01 0x23064608ecf11a1) (w 0x3532805c5f12015 0x40362ec851d0966 0x166e3d3881b0b35 0x1d02807c5f11c55))) (q (q (w 0x1a7c2f8901187d6 0x405633e8712a027 0x328c654803301c5 0x40667f38f32a02f) (w 0x1cba80dc39f1605 0xf0c398501d8dea 0x148422f8124a03f 0x1f2222fc4e90a0a)) (q (w 0x1a021c5c38b0486 0x1d4c0f147c990a6 0x1a841d08c4883c7 0x3f9c22284728d43) (w 0x7c4177441b8836 0xdfc80a502186ee 0x1aa41f68b56a02b 0x241c61246a98dc6)))) (q (q (q (w 0xf540f4824c8dc7 0x241c18b8319079e 0x19bc3368860984b 0x15e04980568cdb) (w 0x2d5c6c583d911b5 0x1fd25abc9070dce 0x104a811c5910b02 0xac414e5025874a)) (q (w 0x40a60268226a04f 0x40ae37383d914d5 0xc52816c2e310c1 0x1cfa817c1eb03d2) (w 0x2442818c6e707b2 0x40ae490890f2056 0xf4a600c0f91801 0x241c12643d3920e))) (q (q (w 0x271e48389c6849b 0x2b9a55ec9071579 0x241c1cc4ae7920e 0xe5648383948733) (w 0x2ee2561c9071585 0x241c5eb4bb9920e 0x2f7e4838bde97af 0xf8a385c9070e15)) (q (w 0x241c5bd43e3920e 0x30ee4838c3a96f7 0x2a92620c9071881 0x241c6274aa5920e) (w 0x2e664838b98989f 0x32432c90710c9 0x241c492400d920e 0x237648388dc924b))))) (q (q (q (q (w 0x99a5cec9071739 0x241c15c4267920e 0x4648380108573 0x340a00ac9070029) (w 0x241c61b4d03920e 0x343e4838d0e986f 0x33d268ac9071a29 0x241c68d4cf5920e)) (q (w 0x344e4838d129a37 0x376a6aec9071ab9 0x241c3584ddb920e 0x2e864838ba08d63) (w 0x30d215dc9070575 0x241c6034c35920e 0x34ee4838d3a980f 0xa3a5d1c9071745))) (q (q (w 0x241c566428f920e 0x23e648388f8959b 0x362a775c9071dd5 0x241c5094d8b920e) (w 0x3b5e4838ed69427 0xa5a7aac9071ea9 0x241c7774297920e 0x241e4838f609ddf)) (q (w 0x1bee37d82cf10c1 0xc4a7b0c00d0ff9 0xf043d15033822e 0x3400a87f6a06b) (w 0x40e60e38e2aa06f 0x284a81dc6a51585 0xf7c20a8411071e 0xe740ea8e0ca07b)))) (q (q (q (w 0x41060e08c06a07f 0x1192821c9f515d1 0x30ea822c4b1095a 0x103a823c2c11026) (w 0xe6c1e9503ba076 0x412e4eb881ea093 0x2ee2826c2191585 0xb043a08c870d4a)) (q (w 0x447b04c8787be 0xacc1e94f61802a 0x3732827c411082e 0x17726e6c6e7020e) (w 0x159635e85651942 0x41464e38a130819 0xe7c69c8d3b1455 0x3400a87c69457))) (q (q (w 0x41565098414a0a7 0x413c1d1839307a6 0x10441e78a12a09f 0x284c4735057882e) (w 0x239e82b83931882 0x389a6accd59189d 0x416e552905987da 0x67282ec3ed0499)) (q (w 0x3b9608280991dca 0x1e8a76ec0431db9 0x22f282fc36b06ee 0x6bc44550618702) (w 0x41962258520a0c7 0x419e0f581e705f5 0xa6a834c6290c6d 0x3ec832429b87da)))))) (q (q (q (q (q (w 0x6dc0e188caa0cb 0x41b60db8ef2a0d7 0x274a837c1b71179 0xadc11c505ba0b6) (w 0x11c18a83e303f2 0xf8c1ca8a2ca0e3 0x3b44f9507387d2 0x41de04a80a8a0eb)) (q (w 0x93251cc10b1471 0x93283cc2ab056e 0x5f4040907b828e 0x413a83ec3990302) (w 0x8047bf504f8382 0x28440fc8c248403 0xf84126507f85fe 0x1b54539508187ce))) (q (q (w 0x301a10ac3ab042a 0x130c39d50838342 0x3d0e0db8f42a10b 0x2a9483c86a50d75) (w 0x1c843918499072e 0x3dfa843c7010d0a 0x51414b508983f2 0x327e64f83faa117)) (q (w 0x228406380d90ff1 0x423e2f8905aa11b 0x42461bb81f105cd 0x3b459d892b146d) (w 0x28de00890529257 0x93259dc011206d 0xb5437543cf879e 0x300413f81e08dd7)))) (q (q (q (w 0x51c82842d185a2 0x22a828c17d206f 0x5e420684a5057e 0x22e81b89c720a2) (w 0x12960f38ca911d9 0x18d2476c21f2065 0xd9c1264a5194a2 0x41468408a58a06f)) (q (w 0x424e1d49053954a 0x3a3284ac1c911cd 0x3fc8454e8d80ca 0x425e15989c6a117) (w 0x30ea724ce49082e 0x284e1d183931426 0xf541e750999c92 0x8361068238879f))) (q (q (w 0x1fea1eac4311f05 0x422a7c1c111022e 0x70c84c508b8026 0x426e12e82e6a133) (w 0x93284ec4d90c45 0xfda84fd08115e2 0x6f456650a19902 0x42966208410a147)) (q (w 0x7da853c74d2045 0xaec20950a984b2 0x42b60e49046a157 0x415c5eb82a71771) (w 0x16541c38bbe97af 0xe547684bbf9752 0x3b260838ec8a0af 0x79c46b8b0111d5))))) (q (q (q (q (w 0xe548408d76a15f 0xb5437082f9164e 0x45c0888942a163 0x2844840896ea167) (w 0x30b41ca82ff03f2 0x30b643990b12166 0x42c640f89cd1865 0x415a85ac6651239)) (q (w 0x1b9c83983150432 0x207a82bc2d512ce 0x246c43589cb139a 0x73c2a7813490d7) (w 0x27360de8c2c9237 0x30844b783951f51 0x2c9c8288394985b 0x20c42d98c2d1422))) (q (q (w 0x273485985ef0bca 0xb5485781bd10e6 0x30b60888016939b 0x44418a904d0fc1) (w 0x3ea616a81172102 0x41b277fceff1585 0x145c27f8107139a 0xf141df8fb2a09b)) (q (w 0x3da47b38ad7132e 0x6cc2c3895f089e 0x255c37585d30ec2 0x22dc4e688732166) (w 0x256c4b286f7209a 0x25042748aad14ae 0x42041ca908890e7 0x42cc18989cd87ce)))) (q (q (q (w 0x31c06c8943043e 0x19d2439c8eb10e6 0x236274808d0b12 0x414a33ac6f71a45) (w 0x19d44b282f9164e 0x42cc375895f0c52 0x2ab44ad88eb05aa 0x19d646784e9187e)) (q (w 0x42040fc8efb1f75 0x19451c821f0632 0x41c06980c31286 0x2f0252bc8eb05aa) (w 0x3bb2556c6f70702 0x2a941cb821920f2 0x23ac16a90b31226 0x2f062748aad12ca))) (q (q (w 0x42043718a59206d 0x3dfc07181f90172 0x13fc5e090931226 0x259452b88eb05aa) (w 0x19d427488cf155a 0x41c418c467590e6 0x31c06c8943043e 0x1b9c47582d520ae)) (q (w 0x42ca439c67512ce 0x295e16a89f3187e 0x172c42088771afd 0x2ea45db87ff14b6) (w 0xda455289650b2a 0x257c48988eb09d2 0xc5410782190442 0x3b405b80e307d6)))))))) (q (q (q (q (q (q (q (w 0x233c37382d509fe 0xd8c52b89f31783 0xb5433a896710e6 0x8644e683148ceb) (w 0x21ce37082d5072a 0x1b84840822b0629 0x4be09786f28457 0x27361888efd2101)) (q (w 0x38a33ac6650ce9 0x295e05b80070216 0x348e17c8aa504d1 0x35fe1ce89712165) (w 0xf3a77dc2d520fd 0xc641898fbb03f2 0x3bec0638943043e 0x24d41ce89711afe))) (q (q (w 0x8aa6bfc2d511d6 0x21cc59881f905aa 0x8ac6a088da8457 0x8ae33a81531afe) (w 0x86437b8bf912cd 0xb541b48ac30e2a 0x296c43b8ed111d6 0x328c4b285951752)) (q (w 0x236e4ec904690e7 0x16545db85d312ae 0x2f0480b896712ca 0x2dc52b894301a6) (w 0x21cc47584ff01da 0x295e2748935119e 0xe6c56183cf14b1 0xd9c05c89429783)))) (q (q (q (w 0x2964189824d043e 0x7e461283cf0d96 0x295c5e089131efe 0x23ac49a88cf10e6) (w 0x3ea205cc2d509d2 0x2c0417c8b2703fe 0x2f4a439c6e105aa 0x2a9449989370b2a)) (q (w 0x273418a82190442 0x100c05b80e30d36 0xb5427f88c310e6 0x100e07680b90dc2) (w 0x2c9c56183cf1aed 0x21ce37082d51ca6 0x38a4e6c2d51dfd 0x273434d812f825e))) (q (q (w 0x13fc2018873016e 0x419a201c0b90dc2 0x100c009800b025e 0x4be05c86e109fe) (w 0x21dc38a86f71245 0x24dc2ca8ba914b6 0x100e2748369154a 0x18b405d8afd0499)) (q (w 0x2cc410087e103f2 0x230c69184030d36 0x308434886eb0602 0x1b8418c821f03d2) (w 0x2cc205dc2d50172 0x2ec4e68c2503f2 0x1b84097831903d2 0xb5433a822b0172))))) (q (q (q (q (w 0xc8448e40b9a16a 0x2e605c80bb865e 0x83c10e90b112bd 0x1ac1ca82ab0472) (w 0x4144a181ff12e2 0x4be07688eb01fe 0x136c100c05f113d 0x16cc26688310606)) (q (w 0x188431285790b46 0x22dc2aa89a70b96 0x145c27f81bd025e 0x2bac564421d89d2) (w 0x250a115c3810b2a 0x24d2181c0ff020a 0x161c5db432191b6 0x87446744038ba6))) (q (q (w 0x87649484e90456 0xe744b88a2d0115 0x255c10e83208117 0x2e447580ed0806) (w 0x8d611a82fa843b 0x4c4035894305b2 0x20c2190c0cf1d1a 0x3d2c26c86758b46)) (q (w 0x172c375c6250c42 0xc8445b8555134e 0x24a40de851709fe 0x22dc067906c8fc3) (w 0x1f844ab840301ee 0x2e4494851709fe 0x8ac467421d843a 0x876274821d0457)))) (q (q (q (w 0x3dc201903f12ad 0x6ec04580cf116e 0x24d405c892911d6 0x23ac856408b843a) (w 0x100c11989568807 0x24d404588cf0b2a 0x22e05c8929043a 0x87626d84e11061)) (q (w 0x17c409785550dd5 0x145c27484ff037a 0x2b6c5e2440392ce 0x22c20144e1849a) (w 0xc860e783208807 0x15540de85f10dd5 0xc843f0c4ff0a2e 0x16cc418432192ce))) (q (q (w 0x1bac31385ed0bc6 0x266a439c1d309ca 0x13a428288c39682 0x22c201832091b7) (w 0x100e6b086128643 0x3b409788b70366 0x4bc6438934825f 0x3b429089750b96)) (q (w 0x20343b888eb09d2 0x161c2178b2f104a 0x6cc2018e0a825f 0x6d478d440381ee) (w 0x100e2018f651247 0x330c49bc2bf113d 0xf7c0dd88b7081a 0x24d41ce89571e86)))))) (q (q (q (q (q (w 0x2034412812f0806 0x10bc59787710fce 0x24a427484ff0aa2 0x255c2c381530a2e) (w 0x100e6f88e0a825f 0x259c05c8321025d 0x2d3c5d4412f8116 0x15945694321834a)) (q (w 0x1bd4604895f0892 0x203442188770e2a 0x2df45978a5b0cf6 0x180c274842f15d2) (w 0x230a2b2c9670be2 0x13a445b8ba9034a 0x16542b248c3919e 0x40f22b2c8cf0702))) (q (q (w 0x180c2b2893513b2 0x22c4b388eb1c3a 0x327c4af4565825e 0x1734510865d0782) (w 0x21dc7b78d3718fa 0x1f543f388251086 0x2cbc52d867d0cf6 0x13a42178ae916fa)) (q (w 0x255c1c081ad0b2a 0x4bc70e88cf0aca 0x420a4e6c0b91252 0x40ec3a04a2d91d6) (w 0x28b44ef85cb0582 0x233c2ca88eb09d2 0x22da516c3df12ae 0x23ac51680f72082)))) (q (q (q (w 0x4bc2b289cd126a 0x2e4494808b12ce 0x1c0c2f78cfe8117 0xeac5398e2b025f) (w 0x22dc0d7889f12ca 0x15960d08965042a 0x2544188aa5148d 0x139458785ef0bca)) (q (w 0x227c45b88eb1c56 0x159446781a9034a 0x15e44ab89650342 0x27362f788308acb) (w 0xeac539812f1e6d 0x854097c1bd12ca 0x255c4b2851709fe 0x3ffc8584a2d8af2))) (q (q (w 0x13a432e895f1016 0x30c11a4a478556 0x1ac032894305b2 0x23ac5528a47046b) (w 0x295e2f7909c948f 0x1ca438186851062 0x15e40e18a470e4a 0x3e341854a4792ae)) (q (w 0x1fd44c483c31802 0x12c421b876f0bba 0x2d1c7b588db0246 0x164c2c18a47116e) (w 0x25942b28a2d119e 0xbd410d89428acb 0x86e09880c301a6 0x23ac55282ab046a))))) (q (q (q (q (w 0x20c211ac9650386 0x1c9439487030d0a 0x70c4b28a57046a 0x3b407b88b7046b) (w 0x24a470e85790aca 0x19744af42f592ae 0x1ffc4c2881f0acb 0x1aea2eec4e915d2)) (q (w 0x1c7c15586a78d4e 0x3b944a1471f954a 0x1c7c31c80c301a6 0x16c441885ef09b2) (w 0x85447582350b42 0x177407689650386 0x10bc57488051076 0x85617a895709d2))) (q (q (w 0x22dc46781a516a1 0x8d42da812e846b 0xbd410a88b701ee 0x24a427484ff12ae) (w 0xc0a097c9650a2e 0x8561d58f4312e2 0x172c6048bd312bd 0x277c2e989670e02)) (q (w 0x854467858909d2 0x6b427f85170c06 0x145c3018215119e 0x1944a142f589fe) (w 0x3bcc10d80c301a6 0x2ba426b8a548437 0x18e62fb88308bbb 0x86c0df85dd113d)))) (q (q (q (w 0x23ac2748aa50556 0x85446781ad0b12 0x86e27f85170c06 0x7bc281862914a1) (w 0x35646048fbb12be 0x27ac2e086790bee 0x3354843821b13a6 0x3b42c488eb09d2)) (q (w 0xbd404689670e02 0x145c3018215119e 0x388c4ba421589fe 0x28f4467421b8ba6) (w 0x416217ac5790b12 0x277c1d584e10b96 0x13a466a82f5046a 0x1c0445b81b311d6))) (q (q (w 0x3dc10d8967046b 0x24a40978215116e 0x412c574412f92ca 0x2764749421589d2) (w 0x221456245dd926a 0x25d44ef8ac105ea 0x38342e983bb0342 0x28ac1608967081e)) (q (w 0x227a17ac39f09d2 0xbd449a471f8362 0x392217ac9650bba 0xbd407b88b70382) (w 0x25940978935073e 0x2e447589290116 0x4be560845e8117 0x1ef43e189f50eee))))))) (q (q (q (q (q (q (w 0x1776330895a85eb 0x18c638408b8116 0x28b61d58bec9457 0xf5251ec28d0339) (w 0x2bac38a4a4781f2 0x19408289c494a3 0x22e332808a938b 0x1d52119c5870465)) (q (w 0x29564b5847317ba 0x2966067839505fd 0x207c23285cd148d 0x4194224896912d6) (w 0x13a46fb4a4789d2 0x2b6e6588306958b 0x20ce40486c51065 0x236a575cf871029))) (q (q (w 0x84c1864afd834a 0xad4515430d88a2 0x2c3e2c38b509457 0x2d3e21a849317b5) (w 0x3ba2045c08b2169 0x16cc00a4b7d8cfa 0xf7c72d4bc18b46 0x14025eec5cb178b)) (q (w 0xa0c3984bed9976 0x233c0de86ea97f3 0x13fc2aa842f15fa 0xf0c46285cb0a2e) (w 0x24d449488b701ee 0x22c1a2833b0666 0xcec4ab895b0172 0x1f844ab4c718116)))) (q (q (q (w 0x24d43f0c8c312ce 0x2bf2461c33b0666 0x1c0453988cf085e 0xccc49a88c312ca) (w 0x259c4ab895b116e 0x24a41a28c710676 0x230e045833b0172 0x13a457489d720c9)) (q (w 0x1404419863693af 0x3dc2748b0e9067 0x24a419989350366 0xcec45b88c30172) (w 0x2592638c08b068a 0x86c4b38c71046a 0x3dc19989351186 0xcec4948345116e))) (q (q (w 0x411211ac0b90116 0x8d2461c445130e 0x17485342358cc2 0x302c09290651186) (w 0x1f143bc89851dce 0x10bc57988090ffe 0x387448c80f709d2 0x2e44878345114e)) (q (w 0x7d24c3c2350116 0xc2c41981e10476 0x1f1441d87910f2e 0x275c40488050ea6) (w 0x13a4217821515d2 0x1de4605812500ba 0x261c28188090f8a 0x229c07b8e1d09d2))))) (q (q (q (q (w 0x22c05c890f068a 0x49a0f0c2351232 0x74c715479199ee 0x1f1433c8ada9067) (w 0x3b9c40a89c3106a 0x261e07b8975118a 0x166c18386c5169d 0x20242ae88c30f8a)) (q (w 0x10bc5798afd130e 0x15e448c80f709d2 0x243c1a288a71c3a 0x22c1a089110172) (w 0x166e11a891d03c2 0x22fc44885b51c55 0x6840d281af0b96 0x247c2cd8b51176e))) (q (q (w 0x229c07b84e903c2 0x244405c890f068a 0x245c045891d0682 0x1a7c43541e1846a) (w 0x17c43a0869309d2 0x7841dd83c31242 0xd1445380f71232 0xd0448880b9121e)) (q (w 0x8d448b808b123a 0x2a7414c8eea83c3 0x166e3f5846a8533 0x782435c5b51cf1) (w 0x78611a891d0cc6 0x1c04392836919d9 0x6cc2bc8587123e 0x24440f0821b1242)))) (q (q (q (w 0x229c07b891d0682 0x2e4487808b068a 0x34646274663846a 0x230e1cc8cd29123) (w 0x6cc274866316a1 0x3dc1a0891103c2 0x243c0458345114e 0x198e11a891d0172)) (q (w 0x1c043928e430731 0x161c2c4891f117e 0x245e36d88d70af2 0x172c6fa8b0f123d) (w 0x198c1dd891713be 0x78410d81b31242 0x229c1a080f71222 0xd1411a891d121e))) (q (q (w 0x22e27480b90116 0x272a05cc1d517ad 0x30244af41e19082 0x16cc33a421b8b96) (w 0x178c2f68830846b 0x85410d89748cc7 0x13a457487ff130a 0x18e62ff86388437)) (q (w 0x356233ac687138d 0x16245a848a78b96 0x1a344e34911917e 0x207a48bc7230822) (w 0x10bc48cc4e913d2 0xc1c67387bc923f 0x293a4c3c2c90786 0x408c3a689c383e6)))))) (q (q (q (q (q (w 0x397c54b8ad293af 0x275c4efc5d9088a 0x261a4ebc0f901f6 0x13a44eb498789d2) (w 0xf1485049d7885e 0x40840f987b915b7 0x21fc404875f05de 0x2bce282899f0faa)) (q (w 0x1ffa57ec05b0249 0x2d3e2828a53205a 0x2f5e2ec844f1bd9 0x250a638c1af113d) (w 0x36dc035822f1d6e 0x5144a14c9f8262 0x1fd440f81e49947 0x17642eb87f11582))) (q (q (w 0x23143de87c30856 0xb242748307130e 0xba20f2c3c30dee 0x16041ea49878ebe) (w 0x202443c85051592 0x3ec07c89df130e 0xb241bd84e903ca 0x1ddc52d845e9963)) (q (w 0x117e3d887b7130a 0x30cc4af4cbb9302 0x1c4a67bc20f0442 0x263c3f882e70c62) (w 0x275c5284cff948a 0x2eae5d58c2693af 0x3e92613c4e91b89 0x1fac1838f6f077a)))) (q (q (q (w 0x202440281f10f8a 0x16142bd8505149e 0x293e27482c9085e 0x13a421789e912d1) (w 0x26143f58a4693d3 0x5f2523c7ff100a 0x1f147c24d198312 0xf3613f83cc9a83)) (q (w 0x257a6b0cfdd0cfd 0x19740f7895b1bee 0xf8483c82390cc2 0x3044a18a39043e) (w 0x73c7ca88eb0262 0x327a51cc32d12ae 0x3040a280bf0d9a 0x28e4032894305ba))) (q (q (w 0xcb44ab81cf1f2a 0x13a40838b95119e 0x28e604589650dee 0x7941838cff0f79) (w 0xb2437b837b09d2 0x275c65841e58786 0x79437b837b09d2 0x25944a08a391252)) (q (w 0x17c46e641e58116 0x7944b3832d13af 0x79645b8957126a 0x2bc251cc91f0ac9) (w 0x10bc7504af187ca 0x327e274866112b6 0x327a658c4d91061 0x79449482c906f6))))) (q (q (q (q (w 0x7960458965126a 0x327e2c38af50115 0x26e656489b91cfd 0x259449a8c9f03c9) (w 0x327e26f883083cb 0x189c3108f210bca 0x6f408f8cff8aaa 0x2bd42bc8aad119e)) (q (w 0x145c045896709d2 0x3f642ee4d7789fe 0x227c0d781230ee2 0x13a419088cf10e6) (w 0x47c28b855506f6 0x8b4767432189fe 0xfac39f86d520ea 0x1b9c19080ed0be2))) (q (q (w 0x22c08f87e11252 0x25944ab8d770e56 0x24d47d8893503ca 0x15920f2c9650116) (w 0x2812190c51d0892 0x7047f6456589ae 0x2b9c46747e1916e 0x1f8449482c9160a)) (q (w 0xb041f888a911d6 0x1f860f289650116 0x17bc41882351ce9 0x3892375c6eb0bca) (w 0x233c439cba9070e 0x3fb449482c90dd6 0x155427482c10392 0x281627f811f0a2e)))) (q (q (q (w 0x1c4430486931bb9 0x35de37b85d31e32 0x24a46bfc3691301 0x31b61608fed18da) (w 0x1584090841b08d5 0x17c26b807700ea 0x227c1c3815f02b6 0x6840dd81c5119e)) (q (w 0x1e2c3af877918da 0x259c40287eb1012 0x209452d88771aee 0x140c3ff89b713ea) (w 0x28144ab858709d2 0x7944b2808b0582 0xc9c05c40758fc2 0x2e6083892880ef))) (q (q (w 0x32ea03ac66500e9 0x2c744c041e581ee 0x1f8607b8b508837 0x3502502c14902f5) (w 0x141446d880907e6 0x236e274842f03ca 0x2cb2636c3850799 0x153c0ec813900b2)) (q (w 0x7345dc84169977 0x35de3ca8f809a83 0x2c26dbc01d08d1 0x3c8c43f4dc5812e) (w 0x1d5421b89c29bbb 0x37c672089749387 0x1b143608b4f15e5 0x140c21b901895e7)))))))))) (q (q (q (q (q (q (w 0x18325a7c4e90a0a 0x1d7c412826d2032 0x6cc5a7880913ea 0x294c36282ec969f) (w 0x16842d888309c1b 0x24d445490989c4b 0x1c8a715c8b711d6 0x41e435c890706b2)) (q (w 0x38340f78239056e 0x188c2da88cf06f2 0x11a418984cd00b2 0x21043f58cf708ca) (w 0x20243ff88050ebe 0x13a4196842f0a0a 0x146c07685cb11d6 0x241e45b89571c56))) (q (q (w 0x16d431184cd08c9 0x20141bc87eb119e 0x10bc4ab85051d42 0x70c48389290592) (w 0x255c7158a390a36 0x22dc03a808b09d2 0x293c10d49078b96 0x114456e421b9282)) (q (w 0x86c4944a398426 0x1d438085cb1926 0x86e04585d312ce 0x23ac49a88a9209d) (w 0x35ac21c4a4f916e 0x259c604895f1396 0x20243ff87c51082 0x3ccc23984350a02)))) (q (q (q (w 0x270c164894110ba 0x86c28d80fb01f2 0x1c046498929149e 0x174c2e885cd12ce) (w 0x22c27485cb120e 0x3a9210dc94100ea 0x27d47e744398592 0x1ffc4c283208a37)) (q (w 0x86c274842f0a0a 0xc86343824c8437 0x415242ec3bd2069 0x39241d18393138e) (w 0x86c2ee49078382 0x1a3634689ea8437 0x13fc0de85550dd5 0x255c10d811f0a2e))) (q (q (w 0x13642aa86248dd7 0x16842d888310bde 0x270e28b84ff19fe 0x10bc4cf805f0eb5) (w 0x71c44f81a506f2 0x255c08f80751386 0x86c37588cf0116 0x2d3c3f58f6e8dd7)) (q (w 0x10bc2828af3100a 0x174c4d080f509d2 0x1bac04589410366 0x1a144d7475b8436) (w 0x259c64986390b7a 0x1d6e49480750eb6 0x172c28e84610c15 0x26144128c930252))))) (q (q (q (q (w 0x1ffc4fa89670ef2 0x2b1c2c4808d1012 0x1d4274875b119e 0x86c49486eb0366) (w 0x324c4b3408d8bba 0x21aa2eec5cb0ba6 0x145c27f85cb0aaa 0x2602375c957023e)) (q (w 0xfcc40a875b8ebe 0xb247b589751be2 0x2c744cd43f381ee 0x21ae16481a50a72) (w 0x21ac46786eb07e5 0x1e941bb89808dd7 0x3ccc1de83c1148a 0x17444c68b510ee2))) (q (q (w 0xfcc37581b31c3e 0x1d4274808d01ee 0x236045821b1282 0x1d41f9c3272129) (w 0x1bae046893511d6 0x47c28b84ff1e6d 0x21ae4ab81c90b96 0xafc4e1c3bb15a1)) (q (w 0x1d7c44f8f851302 0x233c40481a30f8a 0x15e42da8b510a06 0x255c27481c910d6) (w 0x9641c5486b81ee 0x285c13f8155069e 0x1f143af83091302 0x25d45db8df1102a)))) (q (q (q (w 0xb2407b886b1ed6 0x1c344ab86eb1252 0x24d4045821b00ea 0x16242b24155811a) (w 0x6ec44f88cf158e 0x239c0d084e9038a 0xe2e2ee88eb064e 0x15962c481a716a1)) (q (w 0x172c2e98c8712cd 0x24dc20945dd91d6 0x37c40d081b10776 0x233c1d285dd1ed6) (w 0x24a416480f70aca 0x23449a81550716 0x1d404584e90436 0x22e26b846a80eb))) (q (q (w 0x1d20aac7490f79 0x153c312421b8cca 0x17763b781228717 0x1d4c42187971db9) (w 0x7cc67380f101ea 0x37dc2178629123e 0x2cea375c44909d2 0x2a723a4c5f70bfe)) (q (w 0x2b4c79f85cb0d26 0x10bc673880d1086 0x1e5e22486db09d2 0x35da435ca3305d1) (w 0x11944b48edd09a6 0x146c3f3880d1086 0x25d684b8410926f 0x9643928b912039)))))) (q (q (q (q (q (w 0x22144c08a1706d2 0x161440a8ac10ebe 0x147c1e385790af6 0x13a42e98df1176e) (w 0x1d7c6bf42598592 0x147c2bc88150e4a 0x552519c4e9176e 0xeec4c68f850c0e)) (q (w 0x1b6c51985cb0e7e 0x105a0aac4e90e02 0x25d60e48a1312ea 0x361a509c0fb1471) (w 0x13a4557880d0a36 0x3b465d4a398892 0x1124274891f085e 0x21ae4358bd2949f))) (q (q (w 0x229447f8a4f1b0d 0x99e1468266949f 0x293e3328a39149d 0x293e52786651b2d) (w 0x293a568ca5b158d 0x293e33288f51152 0x30da579c6651149 0x1ae453e46b58d6a)) (q (w 0x17042b78dc29677 0x1c044f58f0b13a6 0xd0c6cc89eb1676 0x29ac6c787fe9677) (w 0x23fc45e83d3158e 0x2cec1d183a511aa 0x36644868d970892 0x19941a184e909fe)))) (q (q (q (w 0x2d3e36d890c9677 0x293c3328af31676 0x1a8c2ff8a9c949f 0x131c5354af38db6) (w 0x23d259dc7010e7a 0x2c0a527c665149e 0x30de1cf89250c36 0xae42094c878cbe)) (q (w 0x227447283a51977 0x96438283bb119a 0x23142b281a10362 0x3dc7b58e1d1466) (w 0x23ca12cc5d309d2 0x196c12cc2590cca 0x154c37948c5949e 0x13fc462832b1467))) (q (q (w 0x180c527811f0a2e 0x28ce19b8a32918b 0x47c28b84ff11e2 0x2dc18c4ce78c06) (w 0x23146734cf7844e 0x207a462ca4f0cca 0xeec65d4aeb95d6 0x6847c2888f0e0a)) (q (w 0xda417a805f0e4a 0x7945758579168e 0x23cc07b8f390892 0x196c274890311aa) (w 0x10541c982b883cb 0xbd61eb81c511ba 0xf5246ed02f2149 0x30bc46e43d58832))))) (q (q (q (q (w 0x2bac07683d70392 0x23fc47c888f00be 0x794195890311aa 0x1bca0f2c4e90cb6) (w 0x235447f8337190e 0x199446281e511e2 0x96452741e5949e 0x9660f286e10dba)) (q (w 0x33144d081a1122d 0x23cc19b839f01ee 0x174c12c88f111aa 0x1b843658a4f0cca) (w 0x117c435425983ca 0x23cc48180f70592 0x1b743658a4f0cca 0x331220cc1e50dc2))) (q (q (w 0x245a22fc337073e 0x28bc22f863d0c36 0x235447f8337073e 0x1b2c12c841911e2) (w 0x378a0f2c66503ca 0x234212cc3151006 0x3dc0aa44198aca 0xcac1ec86b082ab)) (q (w 0x243446a815511e6 0x5560f28a4f0cca 0x1c04490839f1ca5 0x6ec20c45658daa) (w 0x24844778337124a 0x186e5ee8bb68833 0x1b7638089d30af2 0xe7c45f85890c35)))) (q (q (w 0x106438086dd074a 0x5540f2866509d2 0x18f220cca4f01ee 0x3d8230dc3370aa6) (w 0xf4c5358b3b0ade 0x235c78589d31c7e 0x3daa30dc61b1242 0x24842b281a717ba)) (q (w 0xe941cf80e5117e 0x145c27f84190c36 0x180c0f28a4f023e 0x6ec2e040e582aa) (w 0x274c195828f0ade 0x235c487902b1e16 0x145c27f8a331242 0x147c603023e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,515044718053547161499015979150),(23,125355601207437),(26,7969880750134456926341),(31,1324087980348203017),(33,1612345298024325127),(43,7305658333200229924999),(58,1116985623434682453),(59,8301904128514037399709),(69,1477234008789229576),(70,9150346227176918655041),(78,67102983767830900373586054),(92,136349710737462),(93,101717107875892),(94,5152356035464600899818151333830811),(114,5132066198219495523044698786103351),(117,1026939476591943827),(151,129669839200694831606341654),(155,65289927187904617560219783),(160,1270064574820999191),(170,5132066198219495523044698786103349),(182,62870636581021727692275848),(239,30225580658762184805892100),(240,1860047126156582982),(241,163425616602537183589726994436),(242,76473745438438555566907456),(250,1315079681447600132),(251,1315106069726666756),(256,136349105725449),(260,810742502202318997),(261,1139536064345972893),(262,455616342612931225477283119236),(266,3800484193329906098198),(267,11953940565911115702276),(269,92915846799445),(270,1117016417277452433),(273,8523224525002509566087),(274,1035927981531660455),(275,1035923583082487942),(276,1035927981128999046),(277,614065412278549587094468706369),(281,4686035998007800537143),(282,1117016417478754461),(289,1806001728584532012),(293,8412562077158187901096),(294,102266259734690),(300,4990042273254063605149242020479144),(307,9335043398231032996002),(308,623979815286658158755778363540),(310,1387164214124494853),(320,1396146124410445839),(322,869298094524932256),(324,128452426897000134244352014),(327,23112771417942039945683642453720785523603203850265),(329,69521425837986203972141206),(331,4503239674595355761083128193663124),(332,631425893818114609917518667938),(333,1148539962515521686),(348,869296994543485073),(349,106115355779234),(360,93702598165064096694820870),(361,12027736550504854511622),(367,837769598330101906),(370,227799103071384261606997467148),(378,9334921797192467628177),(385,136349710737540),(390,31133049957874784706674695),(393,855785096552431766),(397,2892057),(400,1139541010336301218),(418,12416393268),(426,155039394127890),(427,126035017979635242799349786),(432,1144052860663316671),(433,140200014946457),(434,1148553159809392795),(453,9187491980683265704089),(458,851279847053607069),(460,1139514621251829917),(472,9298023808193998979227),(473,1135012671898681500),(475,1135011022027219100),(476,170978085085234),(486,38085074315869460290175015),(487,869299743725289634),(489,1148524020670759074),(490,32039855016569794759639046),(494,9408708773486836179104),(497,1148522920622260386),(503,628940642424331266672850813070),(505,9335065917328345866402),(513,255045269985471697525504524313),(525,154485410684981),(527,139102919237789),(528,887298196832829572),(529,896305396087570564),(530,950348591616016516),(531,124804368744580),(540,11437553318590417379350),(544,125358017388676),(553,1648378493358686254),(556,9076838537839242788999),(557,126457663250566),(558,126458200121478),(559,76473745681688467896443048),(569,15053020595190753755202),(571,923326993851793540),(573,932334193106534532),(575,986377388634980484),(576,119860593524899),(579,1585320401457225760),(589,1139529467276435661),(590,139101979844796),(593,9408979024651333779644),(594,869295345544487036),(599,1612345298024800335),(603,128452427041132916653998094),(608,9076770979996205965462),(613,127008023109777),(618,12987070831176427241489),(624,77075957791451526288654493),(653,229254953082962),(665,999917878962077846),(668,1387144422915194909),(687,1585320401255948368),(688,12986944727088527310875),(693,7932955736791659724950),(694,124826092304153396034289690),(697,1144052860663341242),(698,995397782700515474),(716,2150173130585465956269840052797468),(717,233651590184968),(737,1135030266232471708),(740,1585320401456799761),(750,226501543010326),(751,311992929939422362203222278210),(775,14056855885013754445856),(789,1121500773102297223),(790,15436906723),(796,140204377366732),(798,76473745600617077198487733),(806,1612349146651181143),(807,1612345298024652847),(811,16040648838),(817,1148554259522642124),(822,227056332455986),(824,1135037413527748780),(825,1144045712428351662),(826,1139541010806202530),(827,1144052860663316666),(831,1639370194458083372),(832,1639378441399271468),(838,1148557008569860269),(840,1121500773102297238),(845,1121499673590669445),(846,1121500773102272665),(848,77078097798422107887255709),(851,1062963875161702575),(852,140204712976559),(854,968391031027835033),(856,77078356160925530878050466),(858,1148553157863153826),(868,1927607717301207090),(881,626473526762809314453939830934),(885,255046176679849917097177423897),(893,15237573608719084118071),(901,105015844151461),(911,1116971878934913049),(928,140203706269886),(929,108313439240333),(931,1751936540138848260),(932,1148540514217672758),(933,163422896224259102404061036553),(934,1787965337157812228),(935,563000536660934709),(936,1751958533056086060),(937,1823994134176776196),(938,1842008532686258180),(939,7748447747163028619411),(940,1878069770264739893),(941,238048294395957),(942,1391681010508931132),(943,3547445),(944,38388006895679902000398401),(948,3547409),(949,25994340335139282386731012),(950,10293760624173689438274),(953,3449113),(955,3514649),(956,3547417),(959,3318043),(960,3350811),(962,2629917),(964,3514653),(965,3547421),(967,3252517),(968,2951785314162053398536),(969,32040297616812779986280454),(970,3252519),(971,77078356174386845763428437),(972,3350823),(973,1769972931565568044),(974,14352044320389790793794),(975,1783483730447679532),(976,14499618272979467206722),(977,1819512527466643500),(978,1842030525603495980),(979,14794766178158820032578),(983,14942340130748496445506),(985,29319919505397767626555414),(986,4685909894469455093830),(988,6247244621162532862840330510188548),(989,1860016886029533206),(991,3137847),(994,3547447),(995,92368775725188),(996,1837536825003573292),(999,564567156693471044646867304605),(1000,815235655193903188),(1005,3547457),(1006,3252549),(1007,3285317),(1008,27808503967456348474703897),(1012,3449161),(1013,3481929),(1014,197367706468360),(1016,1878068121400131634),(1017,981902380337037398),(1018,14610298737421724516418),(1019,819735405523927094),(1020,684627416702812184),(1021,1008886589873487968),(1022,810728206269186100),(1024,1535784104560877606),(1027,1139516820342235293),(1029,3800484190580992409622),(1031,11437553318590417379366),(1033,869295895300382880),(1035,657604719426961424),(1036,549710667369995814319500083332),(1039,1540287703248683030),(1040,139102919524565),(1045,3514721),(1046,68915560935102388437680265),(1048,136354073264332),(1049,1013431976714281105),(1051,1878056575655616589),(1052,3121509),(1053,3481957),(1056,3383655),(1058,3449191),(1059,3481959),(1066,1765480330611507246),(1067,1783486482179801134),(1068,115759333124481663594061846),(1070,14905446628856175190060),(1071,1139548160584810669),(1072,1860053722890649650),(1073,77078282130749907755303060),(1074,77075810226508334890238102),(1075,959359089875525766),(1076,968375087236669593),(1078,119998505593084561080893444),(1080,1481701871268839432),(1081,4612068869479248314397),(1085,3137857),(1086,1013431976714764495),(1089,1909596069181636702),(1094,1148541614803321039),(1096,1148553159809269922),(1097,7859263343234412232836),(1105,544758907138954726934582444164),(1107,9408965512750188216415),(1108,12415664152),(1109,6752265019837868286089),(1114,981897982155882520),(1120,53803323994527483543601180),(1121,9408978983966718836893),(1129,2150175605558518084890695901233196),(1133,30528587061579918269128729),(1139,76471679362600695279927456),(1140,1121518367436087446),(1142,855785096552456327),(1155,9334921797191528104089),(1160,3651219995269145156427320763031574),(1161,846777897163571333),(1162,689132662241525788),(1164,463918596079779862),(1165,75263934134592488791523476),(1167,463926292795531286),(1169,1585320401322909713),(1170,626466575771392427262316134560),(1173,42372874782151121582560242882410913815),(1174,262468981064678267941168398340),(1176,65288783350142316036489280),(1179,9683596973185317406807864378629764853796794974231),(1180,3449173),(1181,154487558414404),(1182,3394583752916427022344),(1183,3579051193653321211912),(1185,136349240836228),(1189,981901280825409620),(1193,7121289990349184696495),(1201,1148555360443572407),(1204,1540287703718486098),(1205,12618036870511105556559),(1206,828761848849604741),(1207,9076653869361651949718),(1208,6936804533563372576901),(1209,1720444885033271358),(1210,9335065917328412975266),(1211,1720444882952806462),(1212,3416421),(1213,1265563178176659478),(1214,28412966809682178847457288),(1215,113260906021007),(1216,169328817659957),(1217,9408812373322977894598),(1218,3383639),(1219,238048294379570),(1220,3383607),(1221,2547993),(1222,2287643992258695602198),(1223,3416445),(1224,1540298698834763798),(1225,1589839396126687324),(1226,37783433354953239219109920),(1227,37783433323428041827393568),(1228,3579082725450399875080),(1229,1261055728110796825),(1230,140203706269907),(1231,1878047778421571637),(1233,1265563178176757782),(1234,13023973324872827199510),(1235,38388006882169101775986713),(1236,1540282755446104086),(1237,9335115471769868869780),(1238,1396149973036736534),(1239,140204713017564),(1240,1531292599292977237),(1241,9408839395470833500310),(1242,140202162692249),(1243,3383679),(1244,314474552489432276284576596023),(1245,954847243776589908),(1246,1387154319325175837),(1247,981885336094474395),(1248,12416393280),(1249,869291495843684413),(1250,8302007711855222661255),(1251,106115691282594),(1252,7969862735735947444360),(1253,1612349146651205702),(1254,1117016417613070540),(1255,3416349),(1256,2892061),(1257,140204712886460),(1258,8117540287063797440665),(1259,1148541612387131545),(1260,136350247157824),(1261,2531613),(1262,37783433354935644885319712),(1263,38388006850642805812371511),(1264,9408695258289840373902),(1265,12950091770787864870978),(1266,3137889),(1267,1724931989905735712),(1268,463926293265309781),(1269,140204713017532),(1270,3449141),(1271,68010194893611054185111712),(1272,1148519072331514006),(1273,1148519072331612310),(1274,3416405),(1275,3579091739247865643040),(1276,29319919527919614859722784),(1277,1589806406750928928),(1278,2398355985748044693536),(1279,227806659927749087301925576716),(1280,9076811512942943682710),(1281,115465033918161135642271766),(1282,8117553768722064375948),(1283,1148519072331636886),(1284,14093884496543291547703),(1285,3579082728199984545824),(1286,215421214167891416914290016281),(1287,9335025395928627650708),(1288,1112492474403037332),(1289,3800421137435417001991),(1290,8191061518541202309262),(1291,169328482099236),(1292,756688860037677108),(1293,1116976830227316788),(1294,139103590645948),(1295,139104060145843),(1296,262470492037476332793191841836),(1297,136903694934200),(1298,136903694672053),(1299,846777897163399315),(1300,959370087072440467),(1301,6383334645811997974663),(1302,9334881263145278742681),(1304,1148524020201029785),(1306,990910129817165977),(1307,119860593524904),(1308,75261830949033216569958485),(1309,1603336997244919844),(1310,8191151602079091572878),(1311,136903627808952),(1312,7969700589106596216967),(1313,7674552683927042113669),(1314,3416373),(1315,6916564149266967030471194399227959),(1316,139101979771037),(1317,2793781),(1318,3136315825087020679204),(1319,9335173945438708957208),(1320,37783433323425292444385340),(1321,3726683702387559399460),(1322,32704912707004740883904877098631510030087232831492),(1323,123709823770784),(1324,55617266207344130883035289),(1325,3514709),(1326,139102986403949),(1327,68010047053911997807755400),(1328,1013428677844189334),(1329,1720444883154198590),(1330,609133602681357522099328303254),(1331,9335052421375286984858),(1332,9335065933273479381197),(1333,1148557009710989502),(1334,140204444418232),(1335,1148557008301629628),(1336,1148541614534819993),(1337,1139548159779184797),(1338,115465033918152339079282710),(1339,85838345315539250143535116),(1340,7932928714643804045462),(1341,968375085894385718),(1342,9334921797191997825177),(1343,3121461),(1344,4612235508163488948274),(1345,4612235510911798231069),(1346,74357239914028594649227462),(1347,1391681012522254396),(1348,14020097521897922011165),(1349,1855518784765788192),(1350,38388006873149807692054560),(1351,65288783381671362859958405),(1352,169330361204789),(1353,274854729019115366590001463342),(1354,3449175),(1355,3137879),(1356,3579091732649654616072),(1357,3579091732649788833800),(1358,1148557009711120606),(1359,314473646016451012195346997273),(1360,9076766462650938220725),(1361,8449437548707872874653),(1362,1139514621721690274),(1363,38388006895683748747452445),(1364,1589839396126556220),(1365,37783433305410893599178784),(1366,4686035991410395062301),(1367,12618144956902162448454),(1368,9224480048822248685746),(1369,139102919516317),(1370,11806488200064608370720),(1371,1396149973036736550),(1372,1589840495638200382),(1373,1603340847750471748),(1374,74355727132377067843403924),(1375,1724931989905834064),(1376,3514711),(1377,869298644079460514),(1378,463926292795531300),(1379,1531277205324840989),(1380,1711437685778513980),(1381,37782916796576829731733536),(1382,7121271975399509983389),(1383,29319919527907518889558048),(1384,1932097572160815133),(1385,1540282755446382662),(1386,4612235510912603635741),(1387,37783433305411993916112928),(1388,1544788004811014176),(1389,115464222261428487545389103),(1390,26297162157928486757777430),(1391,3514697),(1392,8191210138978240086161),(1393,3579091732647238639624),(1394,1108005919353659542),(1395,869295894964748445),(1396,1531279404817883218),(1398,14021056788618216644668),(1399,1117010918041362486),(1400,9408839379524223475862),(1401,140204713124047),(1402,563000536660975669),(1403,15385147574503235821645),(1404,1441249191900200992),(1405,846777897297813668),(1406,153933305790471),(1407,8117414171977224265868),(1408,1121496924677243028),(1409,76472970796818191319736488),(1410,562996686222671901),(1411,14647012062339038109700),(1412,7084360464604760604757),(1413,108210298300736012535848998),(1414,4612235508165166907452),(1415,37782510914158511813500950),(1416,1711436584052219964),(1417,15385147558010427047996),(1418,3579082725450534387744),(1419,9224371956933029675165),(1420,1148538865957093533),(1421,3579051200253008281629),(1422,2531609),(1423,3984951637364395507720),(1424,7674638254518985392264),(1425,64079746868077093224218708),(1426,756695457309204614),(1427,828761849185280148),(1428,2695449),(1429,614066924542502630868444717064),(1430,382851053001408520),(1431,229254349103172),(1432,1121499673590669476),(1433,1265547233580154912),(1434,92368640614409),(1435,1265564827779727392),(1436,3579082725447983898632),(1438,864776896871931929),(1439,1720444882952634419),(1440,2793753),(1441,12544222866021097775172),(1442,2810165),(1443,3210116313280386695193),(1444,855785096552431639),(1445,12987070831177568067609),(1446,1148555359906676919),(1447,136905774923902),(1448,3394583760613008416790),(1449,2629913),(1450,176473763946518),(1451,9408979019151762096192),(1452,1396220891536605206),(1453,153933775577093),(1454,8117414155483744444556),(1455,8117414164280441471121),(1456,1540278906014556182),(1457,38388006873149807557795872),(1458,1878069772278399068),(1459,8117414157133615890579),(1460,62870636653085369849487502),(1461,1927609366165815349),(1462,7674624745369370738828),(1463,8449599696438547423365),(1464,1144031964371361887),(1465,9224480046622218576019),(1466,7748434238013413949587),(1467,117110270566547),(1468,1148553160883421371),(1469,869298094524874897),(1470,172884213794315999365151217887529065201710),(1471,8117553784115428565140),(1472,8191327264458348617881),(1473,1108009767241474203),(1474,1585320401457348685),(1475,41875144472763756836151099224833032332),(1476,569516195697485668369336287366),(1477,8191075030989150511246),(1478,11806479192864883712025),(1479,9335115454175535079588),(1480,314470321470415540720478142508),(1481,563017029335293981),(1482,4612235505416387600413),(1483,15237506057473788264470),(1484,58337681387915715420618897),(1485,1531292598621872157),(1486,77076142290422957662797969),(1487,136904298913976),(1488,869295895300292753),(1489,9334921797192467628192),(1490,869299194036486289),(1491,7674638264415596716168),(1492,1531292598487629853),(1493,38387896273771052065603622),(1494,1121531562246709432),(1495,869299194036592800),(1496,228703787843592),(1497,9076811514592278274246),(1498,1117010917370028164),(1499,423388948346871830),(1500,869298643609600157),(1501,1148555360443572414),(1502,139104999932113),(1503,37783433354946641343717405),(1504,1013431426018943123),(1505,4686035991410395021341),(1506,1148555360644874433),(1507,1148555360442638431),(1508,1013428677844271264),(1509,9076694401758298259591),(1510,118209647976595),(1511,1860043277261791270),(1512,1116998822943662096),(1513,463921344993206294),(1514,65288783476258500376731781),(1515,38387453520385335926317078),(1516,940872212773703600151911235644),(1517,3984951637365402255428),(1519,869298094524874912),(1520,9335065929974743187604),(1521,1013428677844263072),(1522,8302007725051778171037),(1523,8302021240249377882269),(1524,9076626847213795205143),(1525,7969822190145161576581),(1526,7221379694600490647091747077374020),(1527,7121298997547902492832),(1528,1261038134381191187),(1529,38388006895683750760792096),(1530,4685909893919564873760),(1531,9224227824150620029085),(1532,14093884496541143916583),(1533,9076811516241478590614),(1534,846777897163235461),(1535,139105000005820),(1536,1396163717401862163),(1537,1121513417351692441),(1538,1535796200598241372),(1539,9408708773487171616928),(1540,140204511650014),(1541,1396149973036507155),(1542,8302021240249378193558),(1543,9408852906269715513494),(1544,74356059178275094828277920),(1545,8191210148874247389329),(1546,7674638256168252801159),(1547,14020088513048594579485),(1548,9298023808193663434908),(1549,8449437547608159715461),(1550,9076874545743393079471),(1551,9408978989464948195503),(1552,9076626847213997645974),(1553,139104798736572),(1554,74356059178275094828253334),(1555,3800484194429753286741),(1556,8523251547150365401238),(1557,9408852906269715611783),(1558,6752210975541687255068),(1559,7121271975400382398614),(1560,8301827554674377588872),(1561,1612345298226176038),(1562,631425893781140035533712720034),(1563,5132014198391870860210784898973858),(1564,6494006103054195196039),(1565,8301904129064263057570),(1566,954848893111279751),(1567,824258248953725061),(1568,1139516821281816738),(1569,7969952822021810364549),(1570,7969822202790015082644),(1571,1720444885033402430),(1572,9408947485158747242658),(1573,1148555360443547711),(1574,1531277205727518788),(1575,9408947485157673500834),(1576,12987079838376621506589),(1577,12987079838376621940768),(1578,1148557008100319422),(1579,38386973864503724162400288),(1580,9408956492909435797708),(1581,139102986404027),(1582,176473763946504),(1583,140204712845505),(1584,1026918033095172228),(1585,8117540287063797440669),(1586,8117540287063797440645),(1587,136354408882380),(1588,62870636594536924620849285),(1589,14094708658021262041135),(1590,311998672742776795077575876647),(1591,53199119357155448965939336),(1592,1116971876787429401),(1593,3137817),(1594,12987070831176964505632),(1595,208915598762076),(1596,972895730905170070),(1597,1711436584052031547),(1598,1711436584052023325),(1599,136353871487108),(1600,1720444884831576111),(1601,841831266974935055394060419076),(1602,1148557008100319415),(1604,37480722203628425615786028),(1605,59153161081313119090358125309091921969),(1606,37480722203628425615786033),(1607,1639378441399271473),(1608,959372835784401053),(1609,140204712902839),(1610,1396146124343336982),(1611,940931148534558564588571697184),(1612,14020088501504192159789),(1613,1878069770868924493),(1614,1711436584052072507),(1615,1117016417277452494),(1616,1612345298024915023),(1617,1116979029653635204),(1618,1603340847884836932),(1619,119687567288490562035482690),(1620,1139516820879220900),(1621,968378385771675814),(1622,16711680064),(1623,210015244607582),(1624,1117016417277452492),(1625,107606942186589563183054925),(1626,140203236507838),(1627,1612345298225651719),(1628,990910129817288852),(1630,115465402853049207104331808),(1631,11806488233050628382752),(1632,544758000333941088814342766726),(1633,1477234008655077393),(1635,940944446718709452741915803692),(1636,2213848007115335213078),(1637,7674714826158011121799),(1638,8117535783463230546077),(1639,14093884496543492988990),(1640,1720444884026376251),(1641,140204712624301),(1642,140204712566957),(1643,932341890627543180),(1644,269902968788186869195566759980),(1645,33551602663459632861003820),(1646,76471494859125663271723153),(1647,38387896201692564689485856),(1648,3726656680786439381000),(1649,74961592143371466979074180),(1650,1724914395572043808),(1652,2398355985746635202568),(1653,1531292599561445461),(1654,2398355985746635202582),(1655,38387453479834795660148768),(1656,1139547059999326365),(1657,9150557956290641444996),(1658,9408947485158948569250),(1659,40878426280212252357081494363776901254),(1660,29318960026977715433381896),(1661,1477236207812411397),(1662,106115624304785),(1664,8412688192243149996164),(1665,9408979010357816631458),(1666,76170591772475986719899784),(1667,139103590383803),(1668,1585320401323024416),(1669,9187491976833297457287),(1670,75264044833085625088704680),(1671,9335178503470605254818),(1672,38388006895683750760775712),(1673,1026940575633998021),(1674,68916815471344631917691028),(1675,31133566489222998084861974),(1676,66497967581805463070761108),(1677,77078097798419908260020381),(1678,122408425186410819356295234),(1679,119688342092277903713206338),(1680,38386973864499874327928857),(1681,3894695592613393962026910663016596),(1682,1121517267924459668),(1683,1400689310483333182),(1684,139101979713693),(1685,1148536114828992693),(1686,1585388571379613728),(1687,7674705805214861066376),(1688,12987070831177568526368),(1689,1148524020469530800),(1690,12986944723789791100945),(1691,12987070831177568362525),(1692,103366442524835),(1693,9408978994413287415970),(1694,959366236432547868),(1695,869298094524858513),(1696,58337459990954185596313753),(1697,7674633752568625479820),(1698,19647332235249081641074710),(1699,194069977014340),(1700,69823657410009289765077124),(1701,38387896273767753061204000),(1702,1720444885033402462),(1703,1121531561642565813),(1704,66498484090639526938181777),(1705,20937876497285489741964483696322510914),(1706,140204712829133),(1707,936844940499099788),(1708,9408965512753543741602),(1709,68916557090809215412502669),(1710,64382089111547529435299997),(1711,6493974569610130817159),(1712,32947139744644019507281964),(1713,886461785994385625646570528800),(1714,1603350193599430733),(1715,130307430326404),(1716,108211847827261846859669536),(1717,11437445232199360462895),(1718,11437445226701466550279),(1719,3456759802610970293228846808983953707041439748),(1720,1261052430515437593),(1721,7674638256168252850309),(1722,11806208974138261053457),(1723,89162190343223924555874370),(1724,1148538315999994054),(1725,107605171299158485925003268),(1726,1531279404817883141),(1728,14020088513050138124341),(1729,131407076188294),(1730,136903627571353),(1731,16711483492),(1732,954862087519248519),(1733,9408979019151762096290),(1734,92369245626500),(1736,136904298651801),(1737,9335065929974743072916),(1738,139105000005852),(1739,16711483494),(1740,1121531562246471833),(1741,40878426359450087458638480498427609236),(1742,1148554809278136473),(1743,9335178507319365796000),(1744,74357129233564152391721113),(1745,139102986404013),(1746,37782510954696409440813088),(1747,65288783476248604302254213),(1748,7010550965915685666961),(1749,762645420148292059988551499829),(1750,609136020532996765652402487430),(1751,74357424381469331744276614),(1752,9187514495383337353363),(1753,756688860172394633),(1754,972878684850626695),(1755,1477219165248200709),(1756,15237433991081509568534),(1757,7969822190145161560199),(1758,309514329740872988338164072470),(1759,68915560935102388437680260),(1760,62870636653085369849487496),(1762,7674777876553801015432),(1763,628924319453546936595252944961),(1764,616568796932149592303285739585),(1765,309516143240291881925116133414),(1766,1148539963119689881),(1767,55616491367525793297211525),(1768,6457112614906776092808),(1769,100616589467780),(1770,9076770979996407218326),(1771,815243902068105350),(1772,959366237707739270),(1773,77078356160925530475372706),(1774,14130777971496369930290),(1775,186923755470933),(1776,1540287703718486038),(1777,609136019573626447386241253544),(1778,1148557007496159389),(1779,38387896215219308503482400),(1780,5132034004222503398238868954660896),(1781,37480722203628425615786021),(1782,33249260510085932839911446),(1783,10810269458237556883522),(1785,180875837481028),(1786,1148557009912316094),(1787,463926292661288996),(1788,1013430876867567764),(1789,1035925232349929606),(1790,1139540463198052540),(1791,8449437547608159789189),(1792,9334921796642577686697),(1793,57128128270896396512624776),(1794,29319919527921814218211350),(1795,4612122917624860639254),(1796,114859759342597481028755488),(1797,12617964804669589348377),(1799,233650919079944),(1800,990910679573217413),(1801,1400676115538296870),(1802,3394583752916427022358),(1803,3579051193653321211926),(1804,8302034753247350628505),(1805,12986944727638283100185),(1806,67),(1807,1261061226339966998),(1808,1531277205324726301),(1809,103670074941846170930438166),(1810,1139547060267884750),(1811,140202632265903),(1812,8302025742199402438809),(1814,14315015698960621871108),(1815,8301967182757513920662),(1816,140202833731774),(1817,3579082718850914066440),(1818,1139540462862344349),(1819,1148524020200972441),(1820,1139536614101786781),(1821,140203706294462),(1822,17114456254),(1825,140204713099439),(1826,8302034751047723122833),(1827,3726683693039764258852),(1829,9408960992110882447510),(1830,9187325324955051303060),(1831,27807507699143586353487898),(1832,1121520016703504534),(1833,9187347846801680384148),(1834,136903627645081),(1835,1445708812404686877),(1836,972894631594926228),(1837,1148555360644874430),(1838,1612420065151172678),(1839,14093884498192558989367),(1840,1121531561642565785),(1841,38388006873149807222063133),(1842,8302034753246813757597),(1843,1148541614534819985),(1844,9076798002144061571207),(1845,8191327264457945718919),(1846,999917878962151559),(1847,1121518367436087431),(1848,2150158273491163044391432973639684),(1849,9076770979996205637767),(1850,1013430876934611104),(1851,8302034753247350333593),(1853,139104127328388),(1854,1261025489527685137),(1855,115457101809195093984813111),(1856,1747423596542001168),(1857,74357129229057803783684231),(1858,1139528917520195737),(1859,1387177408264028189),(1860,1130525566757953671),(1861,11806208975238779346969),(1863,35893456234921920675547322936431018116),(1864,1148541614803255456),(1865,1139516820744904864),(1866,968373436022988947),(1867,9408852908468806017232),(1868,990910679572709523),(1869,1013428677374501024),(1870,1071986467646464175),(1871,1139534415481462938),(1873,139104060408019),(1874,11437553318590417354774),(1875,9076798003793396162695),(1876,38387453493361538668937248),(1877,62871706577752443885592712),(1878,7563957791726800871560),(1879,140204712845487),(1880,11806353092076257116189),(1881,609136020754362200886062203014),(1882,9076798003793396162710),(1883,9076626847212990808211),(1884,7932955736241568268438),(1885,140204712960220),(1886,1121531561441165465),(1887,9076748448252428738710),(1888,9335065929974743187652),(1889,1148557009039925461),(1890,8117526774614708363397),(1891,7859141737249454194841),(1892,8302007711856162185364),(1893,136903493345433),(1894,68008866462291280396451976),(1897,11806479192865823432736),(1898,1540278906014343187),(1899,9408654726442077364369),(1900,15053034108739421585474),(1901,2576128490155799620174094440783916),(1902,108209708004949294739537943),(1903,38388006954232195318456352),(1904,15385147560759206117436),(1905,959366236768223379),(1906,549711271537550547573542109319),(1907,15237433991081979469849),(1908,2576128491667288936085707345477676),(1909,9335178522162974015650),(1910,6789194545579406041221),(1911,77078356160925530878091426),(1912,14020088513049064284205),(1913,5030592243528567713122289458528404),(1914,9408852905718818726041),(1915,3800484194429417340950),(1916,37783433305411992103944221),(1920,1121520014555783321),(1921,1603336999258464292),(1922,828762948495523990),(1923,828762948495548566),(1924,8301827550826086908040),(1926,950360688592978068),(1927,140204712976574),(1928,136903627546777),(1929,4686022490505305563183),(1930,1148554809278390456),(1931,1121531561441140889),(1932,14093884498193632993367),(1934,1261023840260202504),(1935,139104060407987),(1936,1013430876934627488),(1938,9224227824150620070045),(1939,563003285440004149),(1940,65289115463598735545761925),(1941,1013431976445870225),(1942,1139534415213011092),(1943,139101979811997),(1944,3579051200253008257049),(1945,123314344747336099095494722),(1946,1540287703248216083),(1948,3800443658184346230809),(1949,4612100396326377119773),(1950,13691822245),(1951,1612349146651205719),(1952,139102986346669),(1954,65289927187903518518485139),(1955,5571380636553549897766),(1956,68009936535594184767242373),(1957,1013431975707672733),(1958,1139534415213011140),(1959,1148555360443572417),(1960,14020088513049064382509),(1961,169328817692725),(1962,1013429776952729733),(1963,119311306506264),(1964,1116979029519540358),(1965,30830043577577798159613956),(1966,12876304794493026664514),(1967,262463237744553761983627837444),(1969,1319590975911280644),(1972,3579078225700204462112),(1973,3468379745757912367129),(1974,619044376919470616649068347538),(1976,7121298999746992775313),(1977,999917878961954963),(1978,8302025743298779947161),(1979,562997787881807901),(1980,8744747577974843482260),(1981,9076622342514455814294),(1982,864795044384989340),(1983,846777347407683748),(1984,119687567288493311217205314),(1985,1008906931979452512),(1986,11437373172956055117849),(1988,75264118773202451481403598),(1989,1148555360645005502),(1991,103367843486942513972305945),(1992,15385134050510213890067),(1993,999903581619535899),(1995,12617996332616565317651),(1996,5111724360241326109880549926764700),(1997,1950141655940522034),(1998,65289927187904618030112904),(1999,38386973832966430800666646),(2000,8302034749398522790045),(2001,9335065929974877429893),(2002,17614096554156082120668585983862038572),(2003,7932928701997742456968),(2005,2251609936497372893390938420232236),(2006,15089914069593136472110),(2007,15237582618667923464254),(2008,563003285440045109),(2010,11806353092076257017881),(2011,1139548160047980757),(2012,999917878962077849),(2013,1112492474403037348),(2014,126457663250599),(2015,21104030009139818081447655068085469228),(2016,1860043276791988246),(2017,7261357683376656222105742725922820),(2018,4686036005155699957847),(2019,12987079838376689066064),(2020,1531274456680013892),(2021,37783433354955438108090450),(2022,126457663250575),(2023,186923755413586),(2024,14647012062339038109705),(2025,869295895434625184),(2026,169337474687026),(2027,14093884496543895789647),(2028,1878056575655444533),(2029,8302003224201131196573),(2031,11806776463426780045344),(2032,12987985061900783452168),(2033,107607384908447333017559072),(2034,14647106653327127003140),(2035,15089828501747556081668),(2036,9076653868811761819798),(2037,96718677692073663508422681),(2039,12986944723789992796192),(2040,1441256888481579040),(2041,14905541226988472623148),(2042,8117540287059636330629),(2043,7969700589106596290695),(2044,479138676634403133196872564140243677446176),(2045,1612356293946564646),(2046,119989097627488584571437060),(2048,307042075775561167789715668996),(2049,7748456756011550802067),(2050,130881604994736979389620253),(2051,140204712927415),(2052,8296352310013454361379438493581316),(2053,631418941572030871145016434838),(2054,115465033918169381509677135),(2055,1148541614802862225),(2056,140203706269879),(2057,140203236532407),(2058,14020088513049668362285),(2059,626461740068109465145184551058),(2061,76472970796820940098805928),(2063,14093884496544365289527),(2064,1387164214929825837),(2066,9334921800490532733085),(2067,8781505959233355653262),(2068,1035923583082487951),(2071,1107989974287311011),(2072,1148555358832697527),(2073,855785096552431751),(2076,123709958094993),(2081,1878056576125411410),(2084,9408708777335999340706),(2092,17114579119),(2093,9408979010358152175778),(2094,1148522920823586978),(2095,14905446628856040955950),(2096,756690507694350397),(2097,5756032705080064180249),(2098,1540278906819895303),(2099,101167217795220),(2100,1603338098971279396),(2101,88520954478620),(2103,92369782513692),(2107,6494042131851214160008),(2109,783720904035377307),(2110,626464157218677832465591206033),(2112,105015642783906),(2114,9408965512753544028359),(2117,67103500276666613709832339),(2118,6678405983748827086872),(2119,9408979012007419617442),(2120,11363649248705133297709),(2125,11363685274753373192237),(2126,1013431976714690720),(2127,549700692219197857197966205078),(2129,8301904129064732737693),(2132,1315106070867517444),(2133,7121298999747663904928),(2135,100616253898804),(2137,136351724003460),(2138,12080980020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720959,get4 s2720959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d5c14a8b491221 0x69c62083e30656 0x22fc49088d7121e 0xa3c1d183a5073e) (w 0x79452780e509d2 0x7943328b4f02aa 0xe7c69c8dda81cb 0x1b6c7a74155866e)) (q (w 0x39448688ff0e02 0x396656866503ca 0xfb4552868d189d 0x10bc5ed41e594d6) (w 0x106634383d2851f 0x103a2b2cb1d0249 0x27aa2e0c7230cea 0x1d448444198832))) (q (q (w 0x1624467407581ca 0x19d662084128c37 0x241a346c3a3138d 0x258403a46dd867e) (w 0xf5c209407581ca 0x200e70083ce81cb 0x2602435c9c72155 0x1e3445fca172152)) (q (w 0x235e1eb902e918b 0xaea46ecb1d05dd 0x8141e7840f1a0e 0x16a439248ef873e) (w 0x241e1f2824c91f3 0x362a487c2b1174d 0x24461cc83ad0d4a 0x324a48bc87b167d)))) (q (q (q (w 0x1abc6c549218c72 0x28be0d288ca9343 0x2e424d0c6871341 0x28ce399872f077e) (w 0x672527c3e520b9 0x18a449b4aeba102 0x196c4818449123e 0x10bc47b890509d2)) (q (w 0x1bac6cb49378602 0x24dc47f8d91114a 0x2432375c8f70602 0x146c3cb880d155e) (w 0x1e5e6cb84e90892 0x70c26685cb0715 0x1f9c40684650a3a 0x196c48184490a36))) (q (q (w 0x236c452879711fe 0x13a421786eb11e6 0x24246c388f100ea 0x1b8419886f28a37) (w 0x1e5e2f7861c8dd7 0xcc446dc1070271 0x2cee1988c44926f 0x2cfe34585bd0e41)) (q (w 0x3daa5a4c5f7146d 0xeec5dd4b4f8366 0x2e9e1658a2096af 0xe64126868f0e51) (w 0x2eee16485388d1f 0x2e0248bc91713f9 0x14f47d14b818a82 0x2f760e3900e97b7))))) (q (q (q (q (w 0x24b2622c1bd1fb5 0x17f4681492d883a 0x324e29f8f88990f 0x1382532c6ed14c9) (w 0xc9c47344e1872a 0x2af68338abc91cf 0x3b9265dc5951e75 0x3ec1864cc5801e)) (q (w 0xa5e0db8296861b 0x3da2585c2111615 0xf7c3504ce789de 0x24ae180892a8d43) (w 0xb4267fd0671a45 0x1c6b342d18006 0x1b5c28986411982 0x16ec17c86d50e4e))) (q (q (w 0x19061d580dd05fe 0x127c31d8e110881 0x1c842a486cd0a1a 0x18ee5d686cb0b5a) (w 0x28aa105ce390415 0x11f466247278372 0x3306060908a9457 0x378a495c72b1255)) (q (w 0x1b841928c1f07d6 0x146c4868c1f85aa 0x1d246ac4cc58cb6 0x29ac4c48b588e93) (w 0x2d3c70f85cb0ede 0x29525acc0f700ea 0x2fb46598c01086e 0x261442083bb1202)))) (q (q (q (w 0x7944fa89791312 0x19243b8876f14d6 0x387c2e585cd168e 0x13a45a781b316b2) (w 0x2354482870100ea 0xf9468741e581ee 0x13a44008fce8c93 0x69453988bc9003)) (q (w 0x1d40f28b4711fe 0x32220f2c7010db6 0x9742e885cd09a6 0x37dc4f48a47051e) (w 0x361c2748fcf0c52 0x229419e8d9d11fe 0x240c479844903ca 0x331470e890d120a))) (q (q (w 0x79628d870d0cb6 0x27a61d585b51605 0x38c122800f19ed 0xc9434d82f91a1a) (w 0x2f3a071c2d50dc2 0xb5434e469b841e 0xea484083148d3b 0x27a440080e3041e)) (q (w 0xc9446a84ff1202 0x364448182d50dc2 0x240c51c88ff0cbe 0x7d2071c8f30cb6) (w 0x1f1412e8c011ec6 0x2cb4404801d051e 0x10bc7e78df70c52 0x361c274830d0892)))))) (q (q (q (q (q (w 0x38c1e1865b1206 0x146c17081e511ee 0x1c1419040e380ea 0xe640f2c7250e52) (w 0x38e33280e2851f 0xc360d7805f0251 0xc8636586d50639 0xa3a28dc5e51399)) (q (w 0x2344844801a0b2 0x427a03ac96100ea 0x27da046d0811826 0x192478749cd89d2) (w 0x1d2324c7010d52 0x694091407581c6 0x1aa63dd876e81c7 0xfe23ddc3291745))) (q (q (w 0x6cc4504917922e 0x1b1456e4a39835a 0x313a201c0f70806 0x2a7435186a50902) (w 0xe5c1254a478db6 0xe5e03381328497 0xfba52ac4db0c45 0x146c31143ef947a)) (q (w 0x349c6b54a3d837a 0x1882535c3c30d2e 0x1922539c5a10bca 0x316c126464991b2) (w 0x196c4844b2d954a 0x3c44d18122969f 0x13e45ba49a389e2 0x25ee4bd812296b3)))) (q (q (q (w 0x408417781f30f71 0x2fb67f983f88f73 0x30062d285b7146d 0x283e06484f9141d) (w 0x18ea609c32b0de5 0xc6c0914c5b8656 0x33de2dd8e34998b 0x26ba681c0330a29)) (q (w 0x310242fc70110be 0xc624d7c19d012a 0x3eaa0f4c1eb03d2 0x36c0c04d078966) (w 0x3d540554d2380f6 0x672693c149030e 0x362e2f78d7f812e 0x363e2d085b11295))) (q (q (w 0x105a6cec9bf0329 0x2d3a133c41104ce 0x16dc4184dc38cba 0xa341264ddb8b4a) (w 0x317602c8c5c851b 0x349a2cdc59b0ee9 0x1ee2693c07b037a 0xdf43d14df1a0be)) (q (w 0xe0c3d14e0186da 0x10cc51d4e0d86e2 0x110251dc1f304da 0x7c31b4e2b892e) (w 0x38fe1508fb49c73 0x2d9a720c4f11eb5 0xf247204b678192 0x26147738db90a3e))))) (q (q (q (q (w 0xffa720c0f71c3a 0x39261bb82ef04a2 0x12ec14e907b0335 0xe4c15d4e79897a) (w 0x3c8424d8a369d1b 0x3c7a539ca730c4e 0x542104ea18d6e 0x10fc21d84810022)) (q (w 0x5421285129d9f 0x1204008800d1a26 0x21b425988569a27 0x25f242bc5231406) (w 0x99a225c05b0896 0x1da4417426783aa 0x112e07a844a8ed3 0x280c28f828712ed))) (q (q (w 0x13dc58b485790ae 0x28f2436c5bb0e06 0x1147c749779962 0x3dc4c28db91c82) (w 0xe9413340458ba6 0x388c3df8a7484cf 0x1efe2e983c30872 0x215e4c289b710ad)) (q (w 0x292253ac1af1cf9 0xac0554e419222 0x3b962208ed18062 0x147e2eb84ef0a3d) (w 0x41f277dc4f11f2d 0x31446534efd8372 0x2aa653c4870c22 0x10847604eff8126)))) (q (q (q (w 0x3400a8481084a 0x3c8441084df0022 0x10862a585ad0c4e 0x1a1c4354f0b8386) (w 0x21ae39287290e0a 0x143278dc4411d81 0x48a791c5a509ee 0x2544f04f378836)) (q (w 0x3dc0d38cc893c3 0x26a41744f3b8592 0x1dc43b78a45130a 0x6ec43549a98246) (w 0x1b5c18a4f438b76 0xccc2074f4f8d9a 0x15347304f5b8582 0xe8c1e98eee9cc3))) (q (q (w 0x120427b86d89ddf 0x10620f5c1eb03da 0x1b620f6c6db1dde 0x3cec452435b86b6) (w 0x10941ad4419917a 0x540068011049a 0x38f42fb862d0902 0x390c3808df51e1e)) (q (w 0x17fc523435b8db6 0xd6c77581eb08fa 0x1c0475d885f0e4a 0x7ae36d8e431aaa) (w 0x16946aa8e3d146d 0xfac16f435b83d6 0x19941ad43e587ca 0x120421286d907ca))))))) (q (q (q (q (q (q (w 0x3400884270db6 0x169457980150e02 0x144a1f2cd5503d6 0x34008842501c2) (w 0x1a2c7678481002a 0x291e46a82ba8d17 0x291c20a88d5138d 0x7046cf83a30726)) (q (w 0xd0e1a18e610d96 0x3d1a523c6c7155d 0x2abe18a8317041e 0x9b413f8d6f0089) (w 0x29144c48db91dce 0x268c09187710ede 0x69c1c1837101ee 0x22f448088a50832))) (q (q (w 0x145c4868b71120a 0x21aa022ce1d0592 0x16ec0dd83a511aa 0x166c0944045808a) (w 0x240c02f84d70892 0xcac17a865b111e 0x22f447988a5034e 0x235a17ac04511aa)) (q (w 0x1c9446c86cb0656 0x16ec0dd83a510d6 0x197c1a1804505ea 0xbd646e8128808b) (w 0x148c40a87791c3d 0x11aa20cc44901ee 0x1b0c709459b90e2 0x22d2435cadd0612)))) (q (q (q (w 0x35540f58af30b4a 0x300c45c86db1e2e 0x55636d815483d7 0x21c622480f712f5) (w 0x1c0443888d5114d 0x82c59e8cd50db6 0x23920aac1eb02aa 0x5546cb41eb8cb6)) (q (w 0x307c46c874882ab 0x335436d87010c8a 0x30d432489268e93 0x197c0aa874903d6) (w 0x1b1c43541559aaa 0x18f422f41eb8806 0x100e1cf83370de6 0x142c72986d50b81))) (q (q (w 0x100c1258b030576 0x197c1cf83371a72 0x54070424b995a 0x117e0ec84208807) (w 0x100a285c5ad14e5 0x208426f8d13001a 0xe9420586271e42 0x1aea201c45f0b5a)) (q (w 0x102e26c909d098e 0x82632182090a25 0xe4c62082bb0d4d 0x17062f18c08898f) (w 0x79231ec5ff20b1 0xe947a141e59882 0x148c5f48c328c87 0x192622489851082))))) (q (q (q (q (w 0x38f2353c4ef12d1 0x3dc79b474987be 0x26ac3428d1290d7 0x384478d48719042) (w 0xb3c7af48a78b5a 0x7ae07b81ea916b 0x3e1245cc0b701c1 0x1b8460943b98772)) (q (w 0x1a1436988a691b3 0x16b42018dfd0e4a 0x359c3698ec08807 0xbcc06f8dfd0e4a) (w 0x249e4d08ec291bb 0x132402f80ad111d 0x187458f802b0062 0x19e435c84291ace))) (q (q (w 0x21c44d58d9309b2 0x1e5c51b49a18b5a 0x20842d686850d6e 0x99433986ba8d6f) (w 0x229c1d784750936 0x5bc36987051efa 0x268435b8dfd0e42 0x235428589270892)) (q (w 0xd1c31483f10b5a 0x196c31d83f1023e 0xebe32d89030a92 0x21c424dc4d90f2d) (w 0x16b446e450b8b5a 0x1a2c7518ec08d6f 0x1092345c5ad1d9e 0x2cfc00887978902)))) (q (q (q (w 0x3b045078b6f0da6 0x1a2e2d68ecf0d16 0x1eea438c4d91d35 0x137c4a548a783b2) (w 0x249e7a08b2c91bb 0x241a4d0c4d9098d 0x184a31ece3d0c7a 0x92483c4d30b1a)) (q (w 0xf5c12c49ab812e 0x2bc137802494e7 0x18341dd8ab8804b 0xac6158824c84df) (w 0x60255cc1a71335 0x1672579c7cf1ab6 0x1840984b2d9eba 0x2cfe03d8440967b))) (q (q (w 0x148a5b7ce0d05d1 0x25a422486c31dba 0x30261918abc97d3 0x13bc3ca8fd70fe9) (w 0x26144b48be90d7e 0x2fa64db8caf1082 0x257207cc0f91ff9 0x21524aec66b1e7e)) (q (w 0x3cfc61987a10506 0x7c10b485592ba 0x38e210bc46b08ca 0x3d6a609c12903e6) (w 0x3802401c39f1006 0x72447a4c1f8ea6 0x32be068850e986b 0x2c6221cc0f70871)))))) (q (q (q (q (q (w 0x37c3fc4b1989ee 0x33ee02e8cfa9a73 0x356e2248f351f85 0x26145cb872d0a45) (w 0x2d6e5ad87528e5b 0xd0e484834311e9 0x6b41e18379159d 0x23fc5b8890d117a)) (q (w 0x24866aa89209b27 0x298a6cfc3e50ccd 0x39c26dcc4ef1bba 0x28dc0f9842d0952) (w 0x19e43428635194a 0x364a6eec629120a 0x364e28b85790b76 0x364c709cfd50e51))) (q (q (w 0x1ec441a8db91bba 0x18a41e187bf1f5e 0x240c5b88901121a 0x3874164851711fe) (w 0x199c2a6882111e2 0x1bac4798d9f0686 0x396a1a1c6670a9a 0x69c4bd81ed0b96)) (q (w 0x24243808de5117a 0x11407b88f511aa 0x240c45288f50892 0x23c41a188ff1212) (w 0x7b60f686b08dd7 0x23cc19586e1008a 0x23fc48488d511ea 0x2422022c8f10dd6)))) (q (q (q (w 0x2dc420c46b187ca 0x23fc28b8903114a 0x10661a180450d62 0x208c4c288411ab5) (w 0x2a6c308805b00ba 0x248449446b18892 0x1ea21f2c41907ca 0xf14375c2a50ea2)) (q (w 0xfe41ff81f1077e 0x1c9433c83690c6a 0x3f9c3e44d5b8e42 0x10a465281232042) (w 0x304e3148c130a1a 0x22045968a950d4d 0xeec1fc873306f2 0x1bd460986f1155e))) (q (q (w 0x15e46ad86d30daa 0x1ec441188350c1a 0x135c5f487d30ede 0x1b8435884cf09a6) (w 0x2dc448686290366 0x240447b88a511e6 0x1c344848903120a 0xf9447f80750a2e)) (q (w 0x23c420c8343008a 0x11478588a4808b 0xebc20188f48687 0x242448085490c76) (w 0x2292022c343008a 0xebe48483439806 0x2abc32483bb1515 0xebe1d7804487cb))))) (q (q (q (q (w 0x3e7a0aac1551219 0x34b4581441981ee 0x19241f283691046 0x23cc19282d50dc2) (w 0x6cc0aa85d30832 0x92c22488ff1202 0x240c02283af0cce 0x2a7c711899082ab)) (q (w 0x142a125c5d301ee 0x199c2a4863b0d6e 0x2d3c022c155008a 0x6b40da888a82ab) (w 0x24341e188f2875f 0x1bfc1e3873287cb 0x391c3638a528833 0x19267de83128a17))) (q (q (w 0x199e4b086651209 0x1a9e27a853d0a61 0x1aea35bcebf0a69 0x46c5fd488b983a) (w 0xeec08d83169323 0x2c0e276876a953f 0x2b5a5a7ca910a05 0x69c5f4c58f070e)) (q (w 0x125624a80789827 0x116a696c1b50c21 0x2eaa6adc5370bf6 0x2fda5d5c3c90422) (w 0xaea5fbc6cb0d9e 0x2f7c61d8d93871e 0x296c0974c3b9026 0xa445f7412f8eee)))) (q (q (q (w 0x1c0c2d08bbc8523 0x4a25dec5a10c3a 0x15418e4bef807a 0x367e1d18da280ab) (w 0x19d604a82b90ce9 0x19d44bf8ea11d71 0x53c1eb811b033a 0x16843118e9f08fa)) (q (w 0x2ef42a188eb0bc2 0x22b2311c1c90bc2 0xcac4aa46758c76 0x188c4708ba30c46) (w 0x237c5d146238392 0x239c484497f80ea 0x239c47d4db991d6 0x1bcc2a488d71bbb))) (q (q (w 0x7246dc86e10656 0x2532311c62300ea 0x249246bc8b708be 0x3772492c8e7063e) (w 0x239c022cdc3008a 0x2ffc34189a09b73 0x2534195897e8d07 0x36e43418d8e92ff)) (q (w 0x1042341cdb91b2a 0xc7c1cf8205079e 0x3edc34142059952 0x102c76746839b72) (w 0x1c7460882090812 0x239c31183a31882 0x81436a86d10d96 0x16b450e86d30b5a)))))))) (q (q (q (q (q (q (q (w 0x239c022868312fe 0x237c62d88ea808b 0x8140e48044840b 0xc7c4778ca8808b) (w 0x405a102c70d094a 0x16b430b89451ee6 0x24944f4901b186e 0x1c34252831f040a)) (q (w 0x359c6fe4205808a 0x30941d1894d1e9a 0x243768b9f022a 0x316c4aa400985ba) (w 0x260228009128a 0x2514104cb9f1299 0x3845f043a3808a 0x102627a853d17b6))) (q (q (w 0x16b462d826712aa 0x81402280090746 0x127479084808013 0x10242d683a503aa) (w 0x238446f853d1e9a 0x14f420140138026 0xcac4a6832b12aa 0x11410280130012)) (q (w 0xcac5cf40098c46 0x1144a2894d04cf 0x338c2f3868a8747 0x255427a853d17b6) (w 0x241d1862318b6 0xfca004c045040a 0x114004820591c2 0x1c3425288028747)))) (q (q (q (w 0x101424e80148817 0x4547b983170bce 0x1dc473840905ba 0x14f47a6840b0026) (w 0x11431183a30dda 0x822009c009064e 0x240098945064e 0x19543164009808a)) (q (w 0x3292009c5310db2 0x23ac1f94045885e 0x1aea03bc327173e 0x1dc10242098986) (w 0x23f203bc00900ea 0x1dc004820580ea 0x99c03b89088013 0x19e455d40098012))) (q (q (w 0x27d44bc87290a0a 0x99e453800880ef 0xe8e470807511bd 0xfce3f980751295) (w 0xca413388690745 0x13fc46b42678012 0x246c8811f04ce 0x12e4008845a8013)) (q (w 0x1bc0848e8e84cf 0x7640088015001a 0x16842da85b10a8a 0x1be2a281d917c6) (w 0x178479088dd1ee9 0x10160ec85450c42 0x3c847ba8e55193d 0x7642a286210bc2))))) (q (q (q (q (w 0x2062037c06f0813 0x3d5400884810212 0x16c42a284db0c2a 0x7645e4440b8b42) (w 0x102c037449d8a8a 0x102624e840909fe 0x363c2f38e4500dd 0x10242a281d90b5a)) (q (w 0x1bc210840480df 0x52037c1d90812 0x3a4096845b181a 0x117c106865d1b12) (w 0xa441228e930a8a 0x1bc19f82a714fa 0x137c7ba401583b2 0x54096c5b101d3))) (q (q (w 0x1ef45228980802b 0x1fdc3fe82c9060e 0x4d46dd80ed0206 0x3a4c2a28009002a) (w 0x10541dd841706d2 0x764037833f054e 0x547768f28802b 0x15140ec82a70522)) (q (w 0x2ef200ac06f067e 0x3104142420d8bc2 0x83400a812d0902 0x151403781d9067e) (w 0x562a281d917c6 0x1de4094801f0a11 0x1be41289f5105e 0x1172096c5a71631)))) (q (q (q (w 0x11440f542858a56 0xdbc77441eb8426 0x294308429186fe 0x3b9c3b78823024e) (w 0x331426a40a581ee 0x1e9405285d108e6 0xff41bf836f0542 0x2d5407b8e0707f2)) (q (w 0xf464140a581ee 0x10166be81230252 0xed2204c3d70ad5 0x15f4239440b8296) (w 0xf400f892c88a3 0x48c09485090a06 0x117e06e8df888bb 0x13f416e8115017d))) (q (q (w 0x108c2128530893b 0x135616d82ba894b 0x2a6a26dcde3082a 0x199447d456b89ae) (w 0x2e5c5e385228c2b 0x1b844b14617930a 0x207c2b188548c47 0x25e44c288411aca)) (q (w 0x166c3b8876f095a 0x18a4322897d024e 0x2b7c67d45638892 0xee232acedd1092) (w 0x26f440f43b98592 0x1dc43b78a45130a 0x168c240465d81c6 0x18ec5cf83a28903)))))) (q (q (q (q (q (w 0x1a0e19e86f28747 0x1a2e475866511a9 0x1202368c5450c49 0x124c2cc44818b66) (w 0x176e4f185da8b33 0x1bb40878d5b1701 0x119238ec54109ea 0x2882257c4af088e)) (q (w 0x134c51044b18962 0x27426281968fe7 0x116c29d409d8a66 0x1d0436986a30fef) (w 0x116a3fec6e50e7e 0x17a436848038972 0x21a668e8ff28da3 0x48c453cfd10251))) (q (q (w 0x23766a3860891af 0x382a473c3c719a1 0x16bc28a48ef968a 0x25162f48bfa924b) (w 0x18824a5c1c91791 0x167c31049638932 0x117e2d7845e92ff 0x2324d0ca5d0c65)) (q (w 0x150c29849e38236 0x42453049e98dbe 0xdec6a24a1d8a8a 0x14fc2884a5d8592) (w 0x27a62f489e894c3 0x1ac255dc54914d9 0x1466361851901ee 0x28aa492c54b1249)))) (q (q (q (w 0x39a2515c5ef0386 0x1afc2904b198bc2 0x2d5606b82f8968b 0x24b25dec0cf1d99) (w 0x11b42348837089a 0x193c6b14837885e 0x23bc4c04bc78c52 0x3cf428848ef89d2)) (q (w 0x2f8617f85119cb2 0xbb436086c71619 0x35dc77d475d8eba 0x165c51042d185a2) (w 0x2fee37a8ad4961b 0x2ffe269858b0c25 0x340a2b9c5730db1 0xa8c42e4037806e))) (q (q (w 0x174426787b2981b 0x84c35481269823 0x13d453046a980b6 0x309416d824c94c3) (w 0x167c2d58266984b 0x32133c6210c4a 0x2a1261bc5b90b4e 0x39d2542c6e908aa)) (q (w 0x6dc6604c5b8b56 0x5ec1d881809907 0xda436189a08763 0x27d44bc899f0a0a) (w 0x17862f08eb49343 0x249264fc5a70a1d 0x153409a492581a2 0x32c2874ca98662))))) (q (q (q (q (w 0x40144124cc189f2 0xb244fe4cd1905e 0xe046adc3c31a07 0x20662f588189ac7) (w 0x224a6bbc6651215 0x36ec09d850f0056 0x224e0e785af124a 0x34423e4c7a50f91)) (q (w 0x19944784d118ba6 0x36e6415883c9b2b 0x355a6eec65f02a9 0x2cdc1864de589c6) (w 0x3b43c84b3789ae 0x46408984a49bf3 0x1c07044a59a92 0x22e645c8d009c47))) (q (q (w 0x14347088d6719ed 0x33de29f84f50b76 0x27a269fc1d11a7d 0x27a63698e890cae) (w 0x11a24c8c6ed1321 0x71420a444d889a 0x39161ec82c51c73 0x2732729c5d3176d)) (q (w 0x2aa430449cd8b0e 0x1a8272dc5871553 0x13542074e618bfa 0x7341ee8d4089ab) (w 0xf5c08d86b687bb 0x216642c89728d6f 0x2ee26a0c1490335 0x2b9c0dd8bdf055e)))) (q (q (q (w 0x23c685a88f095cf 0x39c62e980f710b1 0x184a747c14702f1 0x3a9c22d4e9b998a) (w 0x1bb429d4d799af2 0x16c3a64e9f8236 0x15042984ea180ba 0x1bb46d04ea389ea)) (q (w 0x3a9e0848eb49b43 0x12f425c899d1305 0x2960d980a4897b 0x3a9e36f85471d4d) (w 0x1b7c29f84f50a61 0x3afe4b58a209d77 0x11f425c8ebb0b7d 0x172c7dc4ec18932))) (q (q (w 0x10e0218d6c9d87 0x3dc26b6c6e51539 0x17e46b64ecd858a 0x10ac5a14d6d8d46) (w 0x3b760308efe9687 0x18224f1c1b913c5 0xc62773c5d5099e 0x3ba637682dd022a)) (q (w 0x1a544b48fe50fe9 0x3546214eed8ba6 0x3bbe06a8ff49887 0x14d422185cb1535) (w 0x359c3904efb8a6e 0x297e0688a5e9e1f 0x108a139c2730ce1 0x3aec73788e9016e))))))) (q (q (q (q (q (q (w 0x108e2d38b16816f 0x281258bc00f1c45 0x6c473e4a058b4e 0x39f668f8ca69c47) (w 0x2bfa057c093015d 0xab615682b91772 0x32e215cc6e51cc1 0xa6439f443f887e)) (q (w 0x2dc69242998e02 0x2bfe27a853f1c22 0x2fa278bcea10fe9 0x2a445634be98dee) (w 0x27d4417875f1523 0x3d5c2874f1b904a 0xce01980e69e43 0xa32073c1091391))) (q (q (w 0x492146c35904ca 0x191442a4359966a 0x27260d68ef890ab 0x10cc2778cb71dd9) (w 0x359431b89690a46 0x22044bc8a95108a 0x112431485d310fe 0x10cc6db4cb79f8a)) (q (w 0x359402084ef1dda 0x30cc4b48f3f0a46 0x25e42e98449196e 0x21143f48a9510fe) (w 0x2574020c6291102 0x22044228e1d0c8a 0x10f403f84a68867 0x32de3618e4692bb)))) (q (q (q (w 0x36de4568075115d 0x2c12102c20511f5 0x2c144674cbb9976 0x24764a6891d12ca) (w 0x2c164a6807512a9 0x2a5e5698a971411 0x2b4e2cf85ab146d 0x250a69cc0cb1a71)) (q (w 0x288277cc0c501aa 0xfe438c827b0912 0x3ca67048c9d07fe 0x251259ec1051679) (w 0x15f446949458dca 0x234e243860d0c22 0x1bd435e8e5d0e89 0xfdc12b87128d7b))) (q (q (w 0xa1c6a6474586fe 0x153c49b4e5d92e6 0x16ac41849378386 0x51c0cd4f3b8b3e) (w 0x363e2d68d8e9e7b 0xa1224ac2610929 0x17ac4c8428580a6 0x3a9e2fa8ea69323)) (q (w 0x362a69cc0d71a71 0x16d44194d8b838e 0x1b460ec86d09e83 0x2c62204c11b0811) (w 0x17e425e4b1989f6 0x297e2a58a5e897b 0x1a3a211c4f70845 0x1ba4252468f8b7a))))) (q (q (q (q (w 0x3b0625d8ec0894b 0x336a65dc3871975 0x1a545eb4cdb8cd6 0x2360dc808c97af) (w 0xab2222c4451821 0x6c459b42ad83a2 0x30462608d9a966f 0x2bca25fc4bf1cf1)) (q (w 0x3cc3544af381ba 0x107620e85188d53 0x170228ccc771e51 0xf8c62445c18e0e) (w 0x35d61bf8d7498ef 0x11ca63bc6e718ed 0x3dc7f381e30cda 0x9046c080f501e2))) (q (q (w 0x3f9c23986690cde 0x9061228c1883c7 0x19be37c855d0e29 0x25264a880751291) (w 0x161c37b8745198d 0x21fc4c788870fb6 0x25462698fee8e8b 0x17402d8bf10ea9)) (q (w 0x94431a4bf18252 0x3c08a87f684a3 0xf3c18a47f78dda 0x2040bf431f863e) (w 0x30661ed89c71772 0x407a663c5a31ced 0x33960d283c319ca 0x2b326cdc0c91d31)))) (q (q (q (w 0x258c5e44acd8656 0x12c40c4bc98bd6 0x15140e18beb0272 0x350a40cc109143a) (w 0x17ac7a04d4389ca 0x39e6750879e9cef 0x25fa74cc5e710f9 0x3a84226497f8bca)) (q (w 0x13b425787f5125a 0x13a47e7444d89d6 0x14dc7cd88869e53 0x1b1c35f84e7203e) (w 0x16bc3104f418786 0x353e6a78d949e87 0x15da6cac3251579 0x25922bbc1490b46))) (q (q (w 0x17dc39f45a39aee 0x1b5c5ea4f478e0e 0xa47864f559886 0x2cf2621c0d71886) (w 0x13b41ea4b3d837e 0x3d6e284850309d6 0x333253cc2d514f1 0x11845054ccd8b76)) (q (w 0x3d862e98e5c9ebb 0x2eca5a6c6f51699 0x6cc63a4f6388b6 0x19ec2c88fca9ecb) (w 0x3da62e989a69ecf 0x3dae1b782cf1a89 0x26244c28b61060d 0x3dbe21e851496c3)))))) (q (q (q (q (q (w 0xac260ecc1d1bc5 0x1acc30e42b1857a 0x2f960de8be48d67 0x2d8a7b8c5eb0c39) (w 0x2dc6804f758b2a 0x13ac4fb4f7d89ea 0x3b7c1b7837f1722 0x377a76fc6f715ae)) (q (w 0x20da7c3c82513ea 0x11f42df4837895e 0x161c7e445bf88ea 0x3e361e18eb09f13) (w 0x11ca7cac82512a1 0x3d447f94f9797e2 0x1bdc43f8745131e 0x326c7ca474590a2))) (q (q (w 0x133c2238b149937 0x3d467ae893c962b 0x27e27aec84110a9 0x166a7cac5cd09de) (w 0x351c7b24f9b8c0a 0x405441c8ca49a8f 0x174c0208a330cfa 0x2045b64a338dee)) (q (w 0x386e2c78e1a96db 0xe5a7b2c4cf0c21 0x14643094f9f819a 0x194a7d1c58f0702) (w 0x1c42329c27904fa 0x12262c586090912 0x1d54278881f05a1 0x6b47d140f981f2)))) (q (q (q (w 0x13c60798afc85a3 0x1052304c4c51f99 0x228a57ec4111b26 0x17b484e48a39eaa) (w 0x2b0e56188f09b27 0xd5a7aac39f11e1 0xd5e37f82cf078e 0x6e40cd81671aad)) (q (w 0x1a7c80843c7812a 0x30263668c088d3f 0x4cc09a806d0691 0x2ee415690768693) (w 0x2dfe2d38b7e9f53 0x6e40b38da91771 0x3eae0f782749b53 0x129a7d9c3db1771))) (q (q (w 0xfba253c4e30d0a 0x3dac0a143ef9dae 0x11cc2ed878101ee 0x397c2b38e630b2e) (w 0x1f4c4c489b71816 0x397e1e1838107f2 0x2cca62cc5f918b1 0x3dba599c0e3034a)) (q (w 0x218c47845ab8b56 0xb541918ec69cc7 0x68459a81289d8f 0x2f3c26d876f1c8a) (w 0x1914817820f052a 0x226a14ac6e707b2 0x1dbc711865f1c8a 0x3b46f686170c52))))) (q (q (q (q (w 0x365c22482950626 0x1ce434985cb07b2 0x10cc4b942958dce 0x204c4e38afc89b7) (w 0x1ce62c385028c2f 0x394c184866d0799 0x260407b8f85070a 0x1f1427485870592)) (q (w 0x26c43ff88090ebe 0x19b62fe8bc4879b 0x2f167438b1d1e39 0x2d425e7cb071a3d) (w 0x174c4e64d978d8e 0x15de2f285769f6f 0x1a5c1088b0b0511 0xa22585c3c90502))) (q (q (w 0xa0434b821118d6 0x7547a142818792 0x1b942f98eb48513 0xe1c2ca8a869d6b) (w 0x342668484049e87 0x3ee61138dfb20ed 0x3f0e0cc84c90329 0x9627c8c2cd1f21)) (q (w 0x11c189425989aa 0x324447844d58092 0x3f261d28cfc9923 0x231a7e5c7cd0795) (w 0x3efa7e6c5870b1e 0x1e6c7e54fbf8b16 0x3f46029819c9f97 0x1d7c54a8a4705cd)))) (q (q (q (w 0xb9e78c88871102 0x253a523c6c11b01 0x29fc6c04a9580ea 0x2b6656c85229e33) (w 0x24f43b8857900ed 0x22ac09d40778252 0xba2455c3311952 0x152446c4a47948e)) (q (w 0x231c03a88c89953 0x16540d2893c9fab 0x6cc662860c9fb7 0x11542fd853a9fbb) (w 0x3fb60d58be89fcb 0x38427f7c34111e5 0x46c3484ff5986e 0x2c8a7feca8d0776))) (q (q (w 0x25ca463c8c701b2 0x174c7f5887b90f6 0xf367d883cc9647 0x3ffe03a89b10b45) (w 0x19c2802c66f1f45 0x32c17e427184e2 0xd44510467185b2 0x3e7c0308424a01f)) (q (w 0x25c70150118266 0x3c3428743b18762 0x1432701c54d067a 0x3a1a80bc4f50a7e) (w 0x20ac5b550198ebe 0x407e07b80e2a03b 0x3e141848c6d05d1 0xb2407b87c30f6e))))))))) (q (q (q (q (q (q (q (q (w 0x3461b8f6e98db 0x408e1bd89809edf 0x1ddc4c787d9192d 0x29d264bc37f0ee2) (w 0x3daa5a9cd7516a6 0xdec6814f6b877a 0x26c64fa89b09a07 0x251a46ec42f11b9)) (q (w 0x258c1c54a95952a 0x42463c49638a9e 0x2e748248b9898f3 0x2e7619b901a9733) (w 0x3b7264fc4f7193d 0x34445e4edd837e 0x2cbe2c38b2ea037 0x2c6a815c42f11f5))) (q (q (w 0xfb40cd4b1b835a 0x204270502d812a 0x1e5a81ad02d02f2 0x41844854797801a) (w 0x40ee2ff873aa06f 0x11147038fa50149 0x23d4485888f1ed6 0x3e9607b8e1d120a)) (q (w 0x319406f80371e19 0x319681b88f4806f 0x267436a851105f9 0x133c75445118e76) (w 0x12d625a85da9e1b 0x38123cbc0110f2d 0x3fc2702c5cd0afe 0x1f6c7da4ff18fb6)))) (q (q (q (w 0x69c2c48d089f6b 0x4a458e826ca07b 0x32dc526503f80ba 0x133c34c8ea8949b) (w 0x41061b589fc996f 0x2f22822c793101d 0x23bc47e50478392 0x331463a48ef91f6)) (q (w 0x3b6c58389ac98eb 0x1b2433d84eb0fea 0x387437b8ee70e22 0x21dc4fa88250f8a) (w 0x7c4164826d14b6 0x377c404875f142e 0x157c51046c98b0e 0x26b63b8830c8abf))) (q (q (w 0x285e0d9837b1ab5 0x1c4c53fca7f1301 0xc2413f8792a093 0x2634091876f1312) (w 0x3a1a001c2c90006 0xe1c824427f8aca 0xe1484d8712a093 0x1cfc4f48740a097)) (q (w 0x27a62f485430db6 0x171a19dc33b11e1 0x11d430e8625039e 0x16bc6cd45c788fa) (w 0x29761e18a5ca09b 0x168a827c1a520c5 0x2eca5cdc0751736 0x17946634bb38dbe))))) (q (q (q (q (w 0x414626c8a36998f 0x73c2f88a7112c6 0x2b9a829c54f198e 0x415646a88f51382) (w 0x172c4b190510715 0x243437b9055152e 0x35dc2a78cc720a6 0x196c481844900ea)) (q (w 0x3644479438b839e 0x258a1c5c38b12c7 0x22f447888730592 0x13a42a7838b0d06) (w 0x188a341c0751aee 0x196c076900b0daa 0xd642bc8bdc8c47 0x148440a877917a6))) (q (q (w 0x240c22484e90c46 0xc521acc8a50cb6 0x4204592807b1f72 0x2af459381171ba6) (w 0x1b8432d88d51602 0x3092311c1b905aa 0xcac1eb8c2f175e 0x2f4c47980ed0dc2)) (q (w 0x2292439c8d51e72 0x60c6b949638212 0x1ae4491829d111e 0x343c39287230af2) (w 0x235400982d705e2 0x4e36f865f0de6 0x22a178c2b11ae5 0x249a045c88f166a)))) (q (q (q (w 0x1aec0c1871b053a 0x1c1404582b105e2 0x200c30486570026 0x14b432d844311aa) (w 0x1fbc297852b12c6 0x14c08987c7105e 0x14ae64388f08027 0x23544f583691302)) (q (w 0x2f1c64e8e788a5b 0x6cc70f812901de 0x26cc37884148a5f 0x17f41ef81c50da6) (w 0x22f232bc0ed0cda 0x1ad432b8e171cc2 0x14b4485852f11ea 0x3c0c447867904ba))) (q (q (w 0x20ec43b8cc3194a 0x1de43af88410fd6 0x1ffc4028a5b0fb6 0x241447b85091012) (w 0x240c31486df11aa 0x197c480842f0cb6 0x22f470b88fe8a5b 0x1a844f488fb2056)) (q (w 0x17f43a483df1926 0x240436f865b11aa 0x2cd467c452f8cbe 0x16e42864657911e) (w 0x12a42578a370852 0x3e44277875508e6 0x1b4c37a87070fe2 0x3a1c1dd88bd1f16)))))) (q (q (q (q (q (w 0xcdc47882c91f0a 0x7ac48288f714da 0x22d2277c65b1206 0xf4c6058307049e) (w 0x23fc0458e390776 0x33ec27785490de2 0x25e43f588471aca 0x203440887c50ebe)) (q (w 0x8442918693102a 0x11244858ded03d6 0x14bc47e81551dee 0x2404314890511ee) (w 0x1ad432d89030cbe 0x7ae2e586db11aa 0x2abc14a86d51f15 0xf6447f853f11fa))) (q (q (w 0x23cc65488d90656 0x196c48185cb03d6 0x7ae36d865f1202 0x3e2c2e586d5155d) (w 0xf6419586db0e82 0x23c480c88bc852b 0xb1c16a8bb91096 0x1a4c60e86a50c9a)) (q (w 0x9644818629052a 0x7b4485865b07b2 0x96636d88d50656 0x161c14acb351279) (w 0x23ec8158e4511fe 0x96447e8a3f1e2a 0x7b420a890b0342 0x197c480832b07b2)))) (q (q (q (w 0x13be36d88d50d6a 0x14b21cec39d11e1 0x242c4f488ff0b0e 0x23ec36d88d503da) (w 0x1d44462464d947e 0x84481584310f6e 0xe1456e8919025e 0x23bc27485a306e6)) (q (w 0xb2448288fb040a 0x1ae647e844901ee 0x235429185cb0d41 0x3b344f08bb88de7) (w 0x3e1418483bb041e 0x1c6e16280f70592 0x1c6c47883371731 0x1de4711888f03a2))) (q (q (w 0x235437988150f8a 0x196c48184490db6 0x1bce47f88fd01ee 0x7ac67a839b1a65) (w 0x1b6c46a83370d6a 0x69c5a388fb01ee 0x1ad632d89030892 0xeec6fa8c6d1215)) (q (w 0x25ec4c687770b96 0x69c35a88f11336 0x241447f86f3117a 0x240c224872b07e2) (w 0x1ad647e80f70cb6 0x3cdc59a81a11e55 0x100c485838704fe 0x2eb42a4865f03d6))))) (q (q (q (q (w 0x240c17082c90d72 0x23f407b86db0cb6 0x2d1c47d44038d6a 0xcdc6038bad0342) (w 0x1b6c46a840311e2 0x196c48188fd0892 0xcdc60344038d6a 0x15240f582888de7)) (q (w 0x75437988f10d72 0x3dc35a8403117a 0x23f432d890311aa 0x197c12c890083d7) (w 0x7ae47e81eb11e6 0x17442e68d6510a9 0x201461388411076 0x23fc7c485870ffe))) (q (q (w 0x240434186292056 0x3af432f890b11f6 0x7ac45288a903da 0xfc446a88f711fa) (w 0x1b6c395865b1206 0x1934378853483d7 0x3b433683df0da6 0x229427788f30a5e)) (q (w 0x1b6c0f58e550bfa 0x2c2c37f879e83d7 0x2c1c3e2884110c2 0x7cc40487ff100a) (w 0x40ac5298fcf03e2 0xb2448288f70c52 0x1a3448541ed91f6 0x7145bd8a89082a)))) (q (q (q (w 0x296c59a8877058a 0x22f42c48ddf127e 0x7ac48688d515ce 0x1fac41b8fce84b3) (w 0x1dbc3ba89f51082 0x24b2144c6290ee2 0x11a4236844709a6 0x161c2c286808807)) (q (w 0x27d44bc8ddf008a 0x2c1c42784030fce 0xa2409281ed01e6 0x7cc0f8890511ee) (w 0x40ac31482c91c8e 0x1ca448541ed91f6 0xda42bc86790e1e 0x25e47ec8509008a))) (q (q (w 0x4fc3a8428993ea 0x15b442688bd04ee 0x38d40f285cf0dfa 0x23dc4858c890d02) (w 0x7ac48688d5120a 0xcdc478413f8cf2 0x21841b482e316f6 0x97409f86f714a2)) (q (w 0x1ffc402883b1e06 0x241447b844d0a12 0x23ec59a805d11aa 0x210c314902b095e) (w 0x196c48181eb121a 0x1374263413f8fce 0x1c843948703146e 0x2354241867b1216))))))) (q (q (q (q (q (q (w 0x384407042e38cf2 0x23f429f8d251b62 0x48c09f80ed02aa 0x47c32d87710252) (w 0x69c39086d31202 0x38d445e865f173a 0xd4c3e4413f8cf2 0x57c0ad82e904c2)) (q (w 0x23c409f89cf148a 0x2e7413b8369034e 0x197c0f28729117a 0x2354482890b1c6a) (w 0xcac539413f8cf2 0xb1c16488f30dc2 0x235457343538cb6 0xd4c54188bd0807))) (q (q (w 0x131e0f5890d0dee 0x40fc3f884f30e99 0x19fc4128b910c52 0x347442688d31a96) (w 0xdcc3cf87a30ea2 0x2dc212fc6f704be 0x2b5c47d85cb15fe 0x243437b88d51e4e)) (q (w 0x3c4c354825e89df 0xd4c263832b11e6 0x241447b84ef06d2 0x4fc37b865b1206) (w 0xca12fc1eb121a 0x23f40c0827515fe 0x39c40408145031a 0x3b341dd89c71832)))) (q (q (q (w 0xb1408f81eb121a 0xce46a8acd11e6 0xb2401983691501 0x22f44478acd11e6) (w 0x97c0d081a70362 0x1bdc33c88d511e2 0xce0f5890d027e 0xcdc46a81a10c2d)) (q (w 0x63626b8b38827f 0x23545d0888f166a 0xce019813f066e 0x22f43f787791e39) (w 0x223c59a8e351986 0x19e433d82e31216 0xce0198d87091e 0x135c2c781ab1555))) (q (q (w 0xb141c8888f117a 0xda437b88d50576 0x377a09fc1eb121a 0x223a12fc8fb0b1e) (w 0x69c0d588a9174a 0x2e420d5c3f10342 0x265c7ca867d06ea 0xeec0d5899515ae)) (q (w 0x11247e2804112e6 0x241447b88fd16e2 0x163c0f5890d0dee 0x2a0a020c65b1206) (w 0xcdc47988f10592 0x6ae29f8a3f11b2 0x1bdc0d580411b0d 0x1120d5c1eb121a))))) (q (q (q (q (w 0x395441d88a50066 0x240412f8041100a 0x6ac47d85c30cbe 0x196c481870d0b1e) (w 0x2e3a019c8bd11fe 0x10612c88f1073e 0x26045ad8b0b1c19 0x3fbc47880ef0592)) (q (w 0x7bc020832b066e 0x20ec0228f030cf2 0x1f143bc875f1082 0x16c40487ff100a) (w 0x162449f8ddf1c2e 0x241447b88fb2056 0x240c31481eb121a 0x10645281a70cb6))) (q (q (w 0x2c5c70888b91b5d 0x1b7c32d8d151802 0x55447e853f09ea 0x110c67e808a8357) (w 0x17ec1748ebb06d2 0x1dc43ba8a450fd6 0x3b44c681230776 0x23cc16481ab0982)) (q (w 0xcdc6a78821034e 0x14fc45288bd0656 0x395467b8a3f09ea 0x23fc0aa88fd0dbe) (w 0x271a0d5c62f1216 0x7bc1628cfd19ba 0xb240f68a4d166a 0xcac19b8fef11e2)))) (q (q (q (w 0x240c0f5890d11aa 0x229447d902b0cb6 0x395402088bd074a 0x15e46f941ed840a) (w 0x23c44478b9d1986 0xe940f682591a7e 0x39544528041117a 0x6ac47d82052056)) (q (w 0x361c48588ff0c5e 0x1fac04a808a8083 0x1a4c1078811053a 0x3f1407b8d171f1e) (w 0x38443e3408b8892 0x46408985790357 0x135c0d88efb1556 0x7b627a888f166a))) (q (q (w 0x1f1a028c0510451 0x17ec08c81131fea 0x7b404a819b032a 0x22c47e84f5017a) (w 0x10045dc86f10dde 0x1c3446a8369027e 0x18bc31689030dee 0x6ec164865b1b0e)) (q (w 0xcac479833711e2 0x243447f83f11152 0x22e020803303d6 0x44c57f82df0ae5) (w 0x39c447e86df09ea 0x23541dd83d10326 0x2f648688f30e1a 0x1fc4417904b0abd)))))) (q (q (q (q (q (w 0x10b42238a45131e 0xd342cd87710ef2 0x135c0d88e230f22 0x104c4478b350576) (w 0x23dc07680bd1d9a 0x18b431488d5120a 0x3c4c1648d870c5e 0x6ec37b865b1206)) (q (w 0xcac479833711e2 0x243447f83f11152 0x22c020803303d6 0x29c3b485c8817b) (w 0x135c0d8808f0b96 0x223c59a81950332 0xaec1628407028e 0x23e0dd88d5053e))) (q (q (w 0x17d46d886771ed9 0x1b7c27a853f11d2 0xeec1e88e7111fa 0x22c05e808f0826) (w 0x22a419b88f30376 0x243438683f10656 0x10401988ff03d6 0x196c6c3862f0c5a)) (q (w 0x10401988d515ce 0x10420180328117 0x3fbc36488f08067 0xcc19588a9066e) (w 0x361c314808b11f6 0xfc448288ff0082 0x7ac486865b1206 0x1065f18a368067)))) (q (q (q (w 0x13342728b3508d9 0x10bc14487e71296 0x1ae42a1865f1202 0xcc32d890309fe) (w 0xcac47983f11152 0x28da045c33711e2 0x30d44bf8c5b10e2 0x23ec047c54907e2)) (q (w 0xca045c0330116 0x724019408f811e 0x23f45f18818814f 0xba43db8a5b1e52) (w 0xda46c888f30592 0x29c61d88f117be 0x23ec019865f1202 0x2f604588d5011e))) (q (q (w 0x242c09fc59510e5 0x22945cf88fd040a 0x29c57388bd017a 0xcc32d890311aa) (w 0x29e04788fb0116 0x2354573813f1179 0x2294045865b1206 0x81447e890b0a9e)) (q (w 0x23ec01980a70a86 0xfc40198c35011e 0x196c1338eba8067 0x1f1455b408b8a86) (w 0x29e60188f0811f 0x2f621b81f31c8d 0x17e44c184c31539 0x2ae4452413f8dca))))) (q (q (q (q (w 0xb1475541479432 0x17fc5a441d183a2 0x7b648988f083d7 0x2b4a12cc5ff1afd) (w 0x97e31286270bda 0x2b4c51b85e30c41 0x97e62d825f09b2 0x1042133c0331211)) (q (w 0x1c215dc4151d1a 0x200a16fc0b11ae6 0x2045b480a90096 0x2d9c3e342e38c12) (w 0x138c059432b9a46 0x10f45028d12866f 0x30dc03d8cb9087e 0x19bc28c434d8372))) (q (q (w 0xe461dd8c5486a7 0x16247108d710c25 0x197c139439f917a 0x9ce15886bb015a) (w 0x23d445e8c651ee9 0x406c45242b18e1a 0x100622f88f087a3 0xdec201c0dd11e1)) (q (w 0x104647a870d18ca 0x2f8c51b85b11ce9 0x123e0e38b3488bf 0x68447b80f70ac6) (w 0x131e32d89031216 0x38f43a08ad30d65 0x97a279c5f107d6 0x335c51b45198386)))) (q (q (q (w 0x157e26f8a688a5f 0x15b62f48d6d146e 0x15ce3528e9d0e79 0x161c0198af511e9) (w 0x23ca2f1c8fb0b87 0x22942c38a250a5a 0x23ec2f188f11e22 0x35f46f78d7a8bdb)) (q (w 0x185e4fa897919d6 0x20ec1b48fab1e05 0xaf4344880514a2 0x313437c84eb010a) (w 0x172c2ef9059189e 0x223c30b88251a62 0x18a458a8d4709ae 0x235448288f72056))) (q (q (w 0x1b7c28b865b1206 0x22940d985870e56 0x23ec2f188f11e22 0x178e01988f50906) (w 0x361a317c5fd1121 0x17f464945e38bc6 0x178e23a865b0bc6 0x405c80a843b1201)) (q (w 0x2b2439785791f7e 0x240c47b8879110e 0x245c1df86f70cb6 0x23cc08d88e90b96) (w 0xcc47a837b1ab6 0xb1c7de8eb88c9b 0xeec326875f05d2 0x375447485cb122e)))))))) (q (q (q (q (q (q (q (w 0x196c6ad88f30236 0x24341bd86df08ea 0xcc47a890b0bc6 0x6cc1e8464d8a7e) (w 0x13d472c864d035a 0xf4601988f50a7e 0x20c76e8db10f8d 0x22f44478f9f09c6)) (q (w 0x196c0d081ad036a 0x4242a3803311ea 0xf447d888fa8c9b 0xf46485803311ea) (w 0x14cc4478db508b5 0x3b7c41285cb1246 0x23ec8158587165e 0x23d432d890311ee))) (q (q (w 0x151c24184750066 0x3452336c109067a 0x11e423a84f501ae 0x19dc326866c8cef) (w 0x24342a3865f1202 0x2f1c01f464d8bc6 0x210c234865117e2 0x3d443ea87710fce)) (q (w 0x2404314902b0c2e 0x240c48288f70cbe 0xcc47a81b30cb6 0x11cc3ca88fb0b0e) (w 0x3b7c2e78d1f0baa 0x241447b88fb0b0e 0x23d40d9865b1206 0x1a441f2403f8066)))) (q (q (q (w 0x4642c78de70776 0x172c06e8dd9117a 0xfc27a8c931cb2 0x1bdc32d848308ea) (w 0x22940d985e3121a 0xcc47a88f10c9a 0x27d44158d08807f 0x21fc44287450ef2)) (q (w 0xdbc5c88731110e 0x6cc37b8a8d06fe 0xc9455046178b0e 0x347430b83bb07ca) (w 0x23ec2c38edf0b9e 0x22940d9803f0a7e 0x24341e888f10c9a 0x242c48288f70bc6))) (q (q (w 0xcc47a865b1206 0x281a01fc6df0906 0x23cc0768b71064a 0x2ae40918b4b07a3) (w 0x1f5c3ec87731056 0x17445a545e391fa 0x1de464b8a21105e 0x3dc1de81471c0a)) (q (w 0xeec13d862b11e6 0x163c2f183f907fe 0x376445288bd1472 0x23dc2088a1901ba) (w 0x23f401988f5120a 0x2c820a3c8f109fe 0x24344be80591dae 0x240c46a80f70496))))) (q (q (q (q (w 0x23d40d988f10cb6 0x188a326c8bd0066 0x19344798623864a 0x11242e4888f0106) (w 0x2d2c30888bd099a 0x51c478865b1206 0x23d40d9811f0906 0x3652326c8fd0066)) (q (w 0x3b407b88f30dc2 0x1944662864c8ca3 0x6cc4788483028e 0x193647e803311ea) (w 0x31944318c4b07f1 0x19b636d803311ea 0x2bcc2b181b91669 0x16e432f8d1b1202))) (q (q (w 0x1b6c2e988d50cda 0x196c481865111ee 0x2dc401988f50366 0x120c0a3864d0b96) (w 0xfc47e88f11216 0x2245ae8fa48cef 0x416468d84e1049e 0xfc47e848311aa)) (q (w 0x1b6c01988f50366 0x19345b885cb0b72 0x51c33b832511e6 0xfc478890b0906) (w 0x21741278c488113 0x22f46328e8b0776 0x19dc19288f30112 0x2dc42e886db0f5e)))) (q (q (q (w 0x1944703864d0b96 0x235448288f70366 0x23c447e803311ea 0x242c241803f028e) (w 0x23c2044c8f10686 0x3cd478b43438686 0x19447038127088a 0x26143b983430366)) (q (w 0x51c04487d30fae 0x242c48288f711e2 0x23f4241803311ea 0x22632d8903007e) (w 0x1fd438a8ea11f35 0x23dc2228523168a 0x3cd42248483120a 0x1dd40118e0e8687))) (q (q (w 0x3f9c750812905ea 0x241447b84730fea 0x1072326c37b0906 0xd0c326896b099e) (w 0xcc47a81b306f6 0x196c4818f350892 0x10762be8f948687 0x19de3fa8ea10251)) (q (w 0x19dc341c5d11ec9 0x21e443b87791056 0x241447b8f350686 0x6cc224841d0906) (w 0x196c481803311ea 0x48c078864c8687 0x26143bc88230d06 0x112420e8343102a)))))) (q (q (q (q (q (w 0x23d40d9865b1206 0x6c3a643438066 0x29dc07a80f11f02 0x1e2409181291696) (w 0x1d645b58771104a 0x25ac0f1464d8b1e 0xbbc2be86c7003a 0x29144c7875905d2)) (q (w 0xdec3e987d5130a 0xb2c13d8ebe83c7 0x15f47f583ff0d8e 0x26143ec82e91c92) (w 0x1dbc3bb8a450eb2 0x1a260d9837b0ee2 0x17342e88255201d 0x34dc53b815b04f6))) (q (q (w 0x20943c483f907fe 0x163c3ac8b6b0faa 0x29043e346a586f6 0x3442dc8f6f1b36) (w 0x241447b86a5117a 0x23d423c848308ea 0xd0c452854d0066 0x3d7235ac0590d67)) (q (w 0x11a454c87e50ba2 0x223c20e8a3309ae 0x10ec03084491202 0x366c28a87c70852) (w 0x22f406885b91ede 0x23dc35a86a50d66 0x11d401988f5120a 0x196c48184790906)))) (q (q (q (w 0x23f41a188a50a9a 0x366c6c690108877 0x3442dc8f6f1cb2 0x6b40da88bd111e) (w 0x22942a6843b0342 0x242c46a80890686 0x11e423a803311ea 0x242a044c03f11fa)) (q (w 0xd0e04488fb0b86 0xe221dc2151b0d 0x2ac4808497040e 0x13840768095042a) (w 0x2354033896d1b9e 0x197c41642078106 0x36343e3813105b2 0x11243b0890d040e))) (q (q (w 0xcc47a865b1206 0xd14103cb3d0b0e 0x22f4447834311e2 0x242c0d081ad036a) (w 0xfc47e803311ea 0x3e210ac08911f6 0x261450980f98862 0x208c36087c51dc2)) (q (w 0x248c555882f104a 0x17442398f8109ae 0x1074274858713f2 0x419407c43438892) (w 0x1f544c489851dc2 0x6fc103866d0fa6 0x17442398343111e 0xd8c4798345083a))))) (q (q (q (q (w 0x23dc7c085c311e2 0x243424185cb120a 0x27e401988f50ec2 0x161c32d89030892) (w 0x23ec27482151216 0x3e601f88fd0112 0x223c3e1882b1245 0x288416382071ad6)) (q (w 0xdfc1b78e4d036e 0x23cc07c836918ca 0x170c478834506c6 0x10744fc890d0ba2) (w 0x23dc10a84490ec2 0x120c01988f5120a 0x161c274865b1206 0x23f404488fb1216))) (q (q (w 0x19445a840f9807e 0x3e445281b31612 0x161c274803311ea 0x23f404488fb1216) (w 0xf4469840f9807e 0x6cc58481231336 0x27d441288090ef2 0x161c01988f51ffe)) (q (w 0x33c478420791fa 0x3e8c45e85c3042b 0x20243ed88f719ce 0x26144b58a5b10ee) (w 0x196c48184e90ffe 0x23d47ff89f5104a 0x81c45288fd0066 0xf4657a88f08687)))) (q (q (q (w 0xd0c0d688bd019e 0x161c07c8207114a 0x242c01f808911f6 0x34da01fc03311ea) (w 0x22f463281ad200a 0x25ac57a88f1019e 0x1f6c4c2882510ee 0x20243ff89f514b6)) (q (w 0x23dc27485871ffe 0x23d432d89031216 0x122c0af40898066 0x2dac41287890c26) (w 0x6b435280f98eb2 0x104406888bd0b1e 0x23dc04488fb1432 0xcc47a890b120a))) (q (q (w 0x13042fa8a368113 0x219c734810d0687 0x23ca23cc8fb09ea 0x161c7fe84978562) (w 0xcc47a88bd035a 0x28dc2fc8e6a8cdb 0x434336890d1d6a 0x33c0618c650f8e)) (q (w 0x161c57a88f101a6 0x23f436f854708f2 0xcc47a890b0112 0x13fc2f64089807e) (w 0x46c6eb8496819f 0x319433644798232 0x17ec29984571bae 0x243423c8ae5146e))))))) (q (q (q (q (w 0x242c7d888f1019e 0x22445281b3007e 0x33e36f803311ea 0x13d436f834311d1) (w 0x23cc52e88f08687 0x3b408c811b1bb2 0xcc47a81b30686 0xeec42186bc8687)) (q (w 0xb246a287591506 0x36c47988f1117a 0x46c2bc8dd90886 0x39bc75d80b701da) (w 0x23542fe88e915fe 0x22940d9865b1206 0xcc20886df11ea 0xfc4528343121a))) (q (q (w 0x242c04480cf11f6 0x33e34888f0816f 0x178c1fc83bb1e8d 0x104447a81b311e2) (w 0x4b445e86db0066 0x19321a1c20711f6 0x163c1a180f981f2 0x241447b812d117a)) (q (w 0x104447e88f50366 0xd0e019820711f6 0x3e60d9858f01f1 0x5860cf81610339) (w 0xeec1f58a0d11e5 0x3243e3809902c2 0x23dc07c88bd01b6 0x115e2ff81b3120a)))) (q (q (w 0xeec0cf836502a1 0x22f404c85e307f2 0x23c406e8dd90196 0xd0c51b85ff08ae) (w 0x104447e88f50366 0x1b6c019820711f6 0x184c24581468133 0x23dc2c780f902be)) (w 0x23f447a81b3120a 0xcc10388fb0822 0x1de44178771139e 0x1f3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614339893547377029035546998477078547),(2,1805979735667294212),(4,139103321989303),(6,119860593524869),(8,119860593524871),(9,588049971925600728506088557499940325826625),(10,1139534415212847257),(11,702641815212294172),(18,515044718533180521813973803150),(23,125355601207437),(25,16711688360),(26,7969880750134456926341),(27,8117540287062052610181),(31,1135044009053716577),(32,68010121106634759145324704),(33,108210298300759652438523911),(34,1603340847884836949),(40,1035927981128999063),(42,74356280566225577106915463),(43,7305658333200229924999),(55,13023815693936053395461),(58,16979255381),(59,626454483118549452913366999048),(68,9298280501826074878049),(69,9187491980683735900320),(70,67102135271651103778979985),(71,1950092727203307558),(76,42374193215535500944469147289261973529),(78,549710667369788644338594611334),(82,20771337609743961784390301034488209425),(83,1121513416479154228),(87,7674638256168252833927),(91,76171514087166073650716769),(92,136349710737462),(93,101717107875892),(94,3726683702385613094917),(103,1121500773102043188),(113,1261043631738003478),(114,869298094457880736),(115,7969961819877632319624),(116,8302025743298578620569),(117,1026939476591943827),(124,5699973657449413635002575096094745),(150,140202431127709),(151,1932092074602209302),(155,65289927187904617560219783),(159,9408979007059281985743),(160,1270064574820999191),(163,5050849894027578749913362822955060),(170,1139536064345866327),(176,8191210138977971642510),(182,62870636581021727692275848),(198,3579082699059235004424),(213,66498890031626627761455238),(232,7674768878700193783944),(239,30225580658762184805892100),(240,1860047126156582982),(241,3579439762663403538335099407223243321242738697),(242,1139531664957227170),(244,1107986675685154966),(245,140202699489448),(246,846777896961876020),(250,1315079681447600132),(251,1315106069726666756),(256,136349105725449),(258,139102583947432),(259,75263528234147677198786585),(260,1062963875161890992),(261,139102516584605),(262,1139534415481471191),(266,86321931657268),(267,99143871148965503710101574),(269,92915846799445),(270,1117016417277452433),(273,8523224525002509566087),(274,1035927981531660455),(275,1035923583082487942),(276,1035927981128999046),(277,614065412278549587094468706369),(281,4686035998007800537143),(282,1117016417478754461),(288,1135012671898640540),(289,1806001728584532012),(293,38387195238940657437827097),(294,102266259734690),(296,13134568224772871036973),(300,9408771827179080302737),(303,9408852906269581050016),(307,1581224),(308,623979815286658158755778363540),(310,1387164214124494853),(311,57730893909085752480464928),(312,1135037413527748797),(313,41875732776538489631975797507830694024),(319,37780887443024900887068680),(320,1052364497245899770231578312751),(322,126458401448087),(324,126036715264760150533636149),(326,105016045478050),(327,1139531663682060445),(328,21104029996757999467943174895263260718),(329,69521425837986203972141206),(330,50780197500485553214455833),(331,549711874340239876355876110484),(332,9408979023552426246306),(333,1148539962515521686),(342,66498041319243261519470732),(344,475419755725966016861838958624),(348,1148536115432800413),(349,9334921800491069620384),(360,63145470000283397004500115044417675293),(361,12027736550504854511622),(367,515036255277607906321127030918),(369,69520577224711166858862737),(370,227799103071384261606997467148),(371,2576175537922622588514282166984740),(376,62871005538427247334113413),(378,2213847999418753818632),(385,136349710737540),(390,153935990169617),(393,855785096552431766),(397,2892057),(399,609124836751527081486377599138),(400,1130507972356915350),(405,544757999522194264382824915078),(411,7563957791725995524232),(413,136901614182452),(418,12416393268),(420,41210449345230768672756609262206222481),(422,64987622045089563243847813),(425,517282369375194297971451155817807286337568),(426,155039394127890),(427,15385156547615750807578),(428,5172631011079569695828376877195349),(429,9408979025201089462440),(432,1144052860663316671),(433,140200014946457),(453,75263934062534894753079381),(456,1148557008100319295),(458,851279847053607069),(459,65287897906426778783719557),(460,1139514621251829917),(462,106115556941876),(463,7140250064343108229464046384185369),(465,1139547610023395491),(471,702640713217089569),(472,2810193377895418023255690019537291389657251976),(473,1135012671898681500),(475,1135011022027219100),(476,3210012724991399206937),(483,67103057689934427164221585),(486,37782510923167361879416857),(487,869299743725289634),(488,810716658578137153),(489,1148524020670759074),(490,32039855016569794759639046),(494,77076142272404161106780313),(497,1148522920622260386),(498,1144014372185055295),(503,302202646989538929196196651276255102115982),(505,9335034403677772824780),(512,1013428127953821748),(513,117108525670452),(514,6896712543703828633564471602970649),(516,968380035106267314),(517,76169411036720840517574803),(520,7859177758897701101629),(524,1720444882952609847),(525,154485410684981),(526,4612122917624860950560),(527,139102919237789),(528,1139534415078359193),(529,1126021967331893405),(530,950348591616016516),(531,124804368744580),(537,115759333264102050753159255),(540,93696436884977388666396697),(541,75261830840940777528008726),(543,8449599695888791535749),(544,125358017388676),(546,436896997912608790),(549,423386195876323335),(550,3992279858616742088600209392421289250542264324),(552,1010196854899879905402200621122),(553,1648378493358686254),(556,9076838537839242788999),(557,126457663250566),(558,6896712543703496560642099014533145),(559,76472860107361945050742944),(569,15053020595190753755202),(571,923326993851793540),(573,932334193106534532),(575,986377388634980484),(576,1013431426018992285),(579,1585320401457225760),(580,114860939934234693262360653),(583,1013402285939826697),(586,1207024624592855044),(589,123709823844559),(590,968374535534575763),(593,9408979024651333779644),(594,8523395679932774629508),(595,9335043405928150999180),(599,13209345994085242626116),(600,2150170653798176453410861072367660),(602,274854728797776962301364633666),(603,128452427041132916653998094),(606,1148536666665394383),(607,4239536171769933726358021562695837),(608,9076770979996205965462),(611,41875732744339957765669524213045059609),(613,127008023109777),(618,855785096552194183),(621,314474552710833743065242067006),(624,9408654724793481052317),(631,42208039730906785012745490583228162080),(632,153935319080967),(633,9408852906269581172904),(645,3726683702386619752484),(648,5172623587369781959535592501321876),(652,9408852906269581050009),(653,136354543165644),(655,1540300897656692758),(661,1148557007630123060),(662,5172631008056701424678280486117401),(663,65893984233305267651092620),(665,999917878962077846),(668,1387144422915194909),(687,1139534415682797773),(688,12986944727088527310875),(689,20937876489859058136802284616439480328),(690,169876224393224),(693,3579091727149680435208),(694,77078356066363684343701672),(697,9408965512754483560623),(698,995397782700515474),(699,1126023616599310493),(716,2211045119104011747347490360803356),(717,2951794321361308139528),(721,2064508),(725,8302007727800557142149),(735,1135030266232471759),(736,140203236532443),(737,9187235222170741940277),(739,623989790068512244248981659801),(740,1585320401456799761),(749,262472306053458114634320543810),(750,226501543010326),(751,311992929939422362203222278210),(752,9076811514592278274198),(772,15436669071),(775,14056855885013754445856),(778,16711843924),(779,36904332610084203199954288158910386148145040441369),(781,1116978476005171285),(785,616549454598844791926627139729),(789,1121500773102297223),(790,15436906723),(791,1148553159339507874),(796,140204377366732),(797,1139547610023633080),(798,140201625485474),(800,1139527816062607517),(801,1139527816666431645),(804,69520835582720337681768598),(807,1612345298024652847),(808,75262310749051456080519191),(809,1612345296145489967),(810,5963283469650676715366617238921221),(811,50780197522994203086495766),(814,31133049881308641494245398),(817,1148554259522642124),(819,107),(823,1711436584253612092),(824,959370086870974611),(825,1144045712428351662),(826,76473745582585084086222872),(827,5679337159514505195038021806923794),(831,1639370194458083372),(832,1639378441399271468),(833,1585320400987480096),(836,382498151756759435198178235447105080959001),(837,163),(838,1139516821416157346),(839,9334975841486903722141),(840,1121500773102297238),(845,1860078462237917271),(846,1121500773102297241),(847,140203236507831),(848,9408947485158948487325),(851,9076811516241478590662),(852,3800277004653611393031),(854,968391031027835033),(856,17115798362060730315556572930930638873),(859,74357129233564151250878647),(872,9408852905719489896601),(878,1139516819939541145),(881,626473526762809314453939830934),(885,3910970979345934680080),(893,15237573608719084118071),(901,105015844151461),(910,8486470664936548933766),(911,1116971878934913049),(915,779215654804922503),(918,124826276812123779587629078),(924,1531292599292960850),(928,140203706269886),(929,108313439240333),(931,1751936540138848260),(932,17114456257),(933,163422896224259102404061036553),(934,1787965337157812228),(935,563000536660934709),(936,1751958533056086060),(937,1823994134176776196),(939,7748447747163028619411),(940,1878069770264739893),(941,238048294395957),(942,4612100396326377136164),(943,3547445),(944,38388006895679902000398401),(949,25994340335139282386731012),(950,10293760624173689438274),(953,3449113),(955,3514649),(956,3547417),(959,3318043),(960,3350811),(962,2629917),(964,3514653),(965,3547421),(967,3252517),(969,32040297616812779986280454),(971,981900731069595794),(972,3350823),(973,1769972931565568044),(974,14352044320389790793794),(975,1783483730447679532),(976,14499618272979467206722),(977,1819512527466643500),(978,1842030525603495980),(979,14794766178158820032578),(983,14942340130748496445506),(985,29319919505397767626555414),(986,4685909894469455093830),(988,6247244631740855199448113017634822),(989,9334921796641302511769),(991,38386973832963681350492182),(994,3547447),(995,92368775725188),(999,564567156693471044646867304605),(1000,815235655193903188),(1005,3547457),(1006,3252549),(1007,3285317),(1008,27808503967456348474703897),(1012,3449161),(1013,3481929),(1014,197367706468360),(1017,2150175605558518093897895155974188),(1018,14610298737421724516418),(1019,69521425950599287018021011),(1020,684627416702812184),(1021,1008886589873487968),(1022,77077507502623843809411206),(1024,9408979010358152020125),(1025,126457864577158),(1027,1139516820342235293),(1029,3800484190580992409622),(1031,11437553318590417379366),(1033,869295895300382880),(1035,657604719426961424),(1036,8302003220351229903001),(1039,1540287703248683030),(1040,139102919524565),(1045,3514721),(1046,68915560935102388437680265),(1048,136354073264332),(1049,1013431976714281105),(1052,3121509),(1053,3481957),(1056,3383655),(1058,3449191),(1059,3481959),(1066,7261414630130764430353781572075586),(1067,1022576859608056048777880059908),(1068,38388006882169101574660118),(1070,14905446628856175190060),(1071,140204712886445),(1072,1860053722890649650),(1074,77075810226508334890238102),(1076,2576128492272046993798201755557932),(1077,3210003715043231006745),(1078,1139532766214004893),(1085,1445725307763671102),(1086,1013431976714764495),(1089,1909596069181636702),(1093,609137833626438655983547187375),(1094,1148541614803321039),(1097,557138307531822040482724389012),(1105,36558151411977649267391562606741364870),(1107,119996218070701037062397975),(1108,12415664152),(1109,5050854845788289379344311838212241),(1116,4624924244112600478662396315099268),(1119,11364509455475548790788),(1120,53803323994527483543601180),(1121,9408978983966718836893),(1123,7822234720708013490204),(1129,58488567378209363114481932416573603872),(1131,14647975838708622688281),(1133,7969822202790015082632),(1134,3726679203736405581904),(1139,1720444884026351671),(1140,1121518367436087446),(1142,855785096552456327),(1144,1474612),(1148,1139548159376588957),(1155,1585320400316006429),(1159,936844940499099784),(1160,9408978992213727133853),(1162,689132662241525788),(1163,38386863053418398359134240),(1165,75263934134592488791523476),(1166,9298276022417515315250),(1167,463926292795531286),(1168,1148557009845133495),(1169,1585320401322909713),(1170,1013427027301343385),(1173,631405037375556232685008658455),(1174,32039670540121858879045636),(1176,65288783350142316036489280),(1179,1121520014555553928),(1180,3449173),(1181,154487558414404),(1182,3394583752916427022344),(1185,136349240836228),(1186,1148541614467752086),(1188,1139536064413335652),(1192,1585320400853245984),(1193,7121289990349184696495),(1198,71334740884036637108084869),(1201,118208775512088),(1204,1540287703718486098),(1206,828761848849604741),(1207,9076653869361651949718),(1208,6936804533563372576901),(1209,1720444885033271358),(1210,9335065917328412975266),(1211,9150598491437006422173),(1212,3416421),(1213,3468379737510031597590),(1214,28412966809682178847457288),(1215,1013430327178862752),(1216,169328817659957),(1217,9408812373322977894598),(1218,3383639),(1219,238048294379570),(1220,3383607),(1221,2547993),(1222,2287643992258695602198),(1223,3416445),(1224,123709488275639),(1225,1589839396126687324),(1226,37783433354953239219109920),(1227,37783433323428041827393568),(1228,3579082725450399875080),(1229,1261055728110796825),(1230,140203706269907),(1231,1878047778421571637),(1232,126039851738173837559758901),(1233,423386195876323347),(1234,13023973324872827199510),(1235,38388006882169101775986713),(1236,28412966764657727915630614),(1237,515045625780947561594479673489),(1238,228702780858385),(1239,5131999333438996736523977849225361),(1240,1878069770600505429),(1242,140202162692249),(1243,3383679),(1244,314474552489432276284576596023),(1245,954847243776589908),(1246,1387154319325175837),(1247,981885336094474395),(1248,12416393280),(1249,869291495843684413),(1250,8302007711855222661255),(1251,106115691282594),(1252,4612235510914549817373),(1253,1612349146651205702),(1254,4612122919274128515104),(1255,3416349),(1256,2892061),(1257,140204712886460),(1258,8117540287063797440665),(1259,1148541612387131545),(1260,136350247157824),(1261,2531613),(1262,37783433354935644885319712),(1263,38388006850642805812371511),(1265,67103315912816914985099409),(1266,3137889),(1267,1724931989905735712),(1268,1148554809278390462),(1270,3449141),(1271,68010194893611054185111712),(1272,1148519072331514006),(1273,1148519072331612310),(1274,3416405),(1275,3579091739247865643040),(1276,29319919527919614859722784),(1277,1589806406750928928),(1278,2398355985748044693536),(1279,227806659927749087301925576716),(1280,9076811512942943682710),(1281,115465033918161135642271766),(1282,8080633258976881049740),(1284,14093884496543291547703),(1285,3579082728199984545824),(1286,215421214167891416914290016281),(1287,1139529467276009619),(1288,1112492474403037332),(1290,8191061518541202309262),(1291,38388006895667805359087641),(1293,1116976830227316788),(1294,123709488152729),(1295,139104060145843),(1296,262470492037476332793191841836),(1297,136903694934200),(1298,136903694672053),(1299,846777897163399315),(1300,959370087072440467),(1301,1013423726082072711),(1302,9334881263145278742681),(1303,8264843959344669401113),(1304,1148524020201029785),(1306,990910129817165977),(1307,119860593524904),(1308,702645111263600673),(1309,1603450798913003525),(1310,9150598491436335333533),(1311,136903627808952),(1313,7674552683927042113669),(1314,3416373),(1315,114859316620748508092661813),(1316,139101979771037),(1317,2793781),(1319,140200551743650),(1322,8302034753246746378385),(1323,123709823770784),(1324,55617266207344130883035289),(1325,3514709),(1326,38388006751547119590703126),(1327,8301994186211859808392),(1328,1121514519011033236),(1329,1720444883154198590),(1330,67103352950426848959185046),(1331,9335052421375286984858),(1333,38387195225417763256680495),(1334,140204444418232),(1335,1148557008301629628),(1336,1148541614534819993),(1338,1261043631469543441),(1340,7932928714644005372054),(1341,968375085894385718),(1342,9334921797191997825177),(1343,209460992073781),(1344,4612235508163488948274),(1345,4612235510911798231069),(1346,8523409190731657134287),(1347,1391681012522254396),(1348,14020097521897922011165),(1349,1855518784765788192),(1350,38388006873149807692054560),(1351,65288783381671362859958405),(1352,102770058298488782059905053),(1353,274854729019115366590001463342),(1354,1139533865390080096),(1356,3579091732649654616072),(1357,3579091732649788833800),(1359,9076766459352336187455),(1361,8449437548707872874653),(1362,1139514621721690274),(1363,38388006895683748747452445),(1364,37783433305411993916276796),(1365,37783433305410893599178784),(1366,4686035991410395062301),(1368,9224480048822248685746),(1369,139102919516317),(1370,11806488200064608370720),(1371,1396149973036736550),(1373,1148554809278374072),(1374,9076626847213997441172),(1375,1724931989905834064),(1376,3514711),(1377,869298643609600052),(1378,463926292795531300),(1379,1531277205324840989),(1380,1711437685778513980),(1381,37782916796576829731733536),(1383,29319919527907518889558048),(1384,1932097572160815133),(1385,1013431426489106600),(1386,4612235510912603635741),(1387,37783433305411993916112928),(1388,29319919527919614054105110),(1389,115464222261428487545389103),(1391,3514697),(1392,8191210138978240086161),(1393,3579091732647238639624),(1394,1108005919353659542),(1395,106115221438621),(1396,1531279404817883218),(1397,67102135271651103980306574),(1398,14021056788618216644668),(1399,1117010918041362486),(1400,9408839379524223475862),(1402,563000536660975669),(1403,15385147574503235821645),(1404,1441249191900200992),(1405,846777897297813668),(1406,7121298997548305105056),(1407,9187478468785342161058),(1408,1121496924677243028),(1409,212951379493209001652161396740),(1410,139104865665236),(1411,14647012062339038109700),(1412,7084360464604760604757),(1414,20771337599841348607198328976205774877),(1415,37782510914158511813500950),(1416,1711436584052219964),(1417,15385147558010427047996),(1418,3800466178930859606048),(1419,810733705035423879),(1420,9076811514592278274183),(1421,3579051200253008551965),(1422,2531609),(1423,3984951637364395507720),(1425,314474552489409746191610454041),(1427,828761849185280148),(1428,2695449),(1429,614066924542502630868444717064),(1430,2515281262251981731506388558430236),(1431,1878069770600489028),(1432,1121499673590669476),(1433,2398355979149364109334),(1434,92368640614409),(1435,436899745752096785),(1437,9187451426842921345172),(1438,828746454008995975),(1439,8412634140247971733645),(1440,2793753),(1441,1531277205324841037),(1445,12987070831177568067609),(1446,1148548761762848891),(1447,12545173129390964834357),(1448,3394583760613008416790),(1449,4611978777143856513041),(1450,7859159753297432559769),(1451,1148555360443572287),(1452,7859114702455671259283),(1453,122414069709917650558271494),(1455,8117414164280441471121),(1456,15237402456538739040278),(1457,38388006873149807557795872),(1458,1878069772278399068),(1459,8117526762517664342163),(1460,62870636653085369849487502),(1461,1927609366165815349),(1462,7674624745370176069774),(1463,122112871452837652644347933),(1464,1144031964371361887),(1465,9224480046622218576019),(1466,7748434238013413949587),(1467,117110270566547),(1468,1148553160883421371),(1469,869298094524874897),(1470,172884213794315999365151217887529065201710),(1471,8080633274370245238932),(1472,999917329071923353),(1473,1108009767241474203),(1474,1585320401457348685),(1475,41875144472763756836151099224833032332),(1476,569516195697485668369336287366),(1477,8191075030989150511246),(1478,11806479192864883712025),(1480,314470321470415540720478142508),(1481,563017029335293981),(1482,4612235505416387600413),(1483,15237506057473788264470),(1485,186922815889437),(1487,136904298913976),(1489,9334921797192467628192),(1491,2150158270771006118239079124811820),(1492,1531292598487629853),(1493,38387896273771052065546287),(1494,1121531562246709432),(1496,228703787843592),(1497,9187491979034535583942),(1498,1117010917370028164),(1499,423388948346871830),(1500,869298643609600157),(1501,1387144423049437213),(1502,68008866570379870677942408),(1503,37783433354946641343717405),(1504,1013431426018943123),(1505,4686035991410395021341),(1506,37780887443024900887027720),(1508,1013428677844246688),(1509,9076694401758298259591),(1510,118209647976595),(1511,21103644608692608973194863281422131204),(1512,1116998822943662096),(1513,463921344993206294),(1514,65288783476258500376731781),(1515,4685936919365754150934),(1516,940872212773703600151911235644),(1517,1139534415213011077),(1518,140202833838225),(1519,869298094524874912),(1520,65289853518024663893450900),(1521,1013428677844263072),(1522,1013428677374484637),(1523,8302021240249377882269),(1524,38388006895683748143300637),(1525,7969822190145161576581),(1526,1000352270494106844473351045152),(1527,1261025489527693319),(1528,15090697696477651927065),(1529,38388006895683750760792096),(1530,4685909893919564873760),(1531,1112493574183149725),(1532,14093884496541143916583),(1533,9260828528286292754461),(1534,846777897163235461),(1535,1585335794821341216),(1536,1139532216055480488),(1537,1121513417351692441),(1538,1535796200598241372),(1539,9408708773487171616928),(1540,7785350257353310781588),(1541,1396149973036507155),(1542,122105418783589787157012497),(1543,9408852906269715513494),(1544,4990042280206309504203040901742740),(1545,37783433305411991298613273),(1546,7674638256168252801159),(1547,14020088513048594579485),(1549,8449437547608159715461),(1550,609138741132487128346504085672),(1551,2150098845719558013830938960642052),(1552,9076626847213997645974),(1553,139104798736572),(1554,609124836788429574634028155030),(1556,8523251547150365401238),(1557,9408852906269715611783),(1558,6752210975541687255068),(1560,8301827554674377588872),(1561,1612345298226176038),(1564,6494006103054195196039),(1565,8301904129064598519968),(1566,954848893111279751),(1567,824258248953725061),(1568,1139516821281816738),(1569,65289853400927223210385541),(1570,1013428127954239645),(1571,1720444885033402430),(1572,9408947485158747242658),(1574,1531277205727518788),(1575,9408947485157673500834),(1576,12987079838376621506589),(1577,12987079838376621940768),(1579,38386973864503724162400288),(1580,1148554259388358860),(1581,1013428677710028960),(1582,176480810434585),(1583,140204712845505),(1584,1026918033095172228),(1585,8117540287063797440669),(1586,1135012670489198653),(1587,136354408882380),(1588,62870636594536924620849285),(1589,14094708658021262041135),(1591,53199119357155448965939336),(1592,1116971876787429401),(1593,3137817),(1594,37782510914157412301873174),(1595,1148539963052490914),(1596,972895730905170073),(1597,1711436584052031547),(1598,1711436584052023325),(1599,136353871487108),(1600,1720444884831576111),(1601,999920074092650643),(1602,1148557008100319415),(1604,37480722203628425615786028),(1605,59153161081313119090358125309091921969),(1606,37480722203628425615786033),(1607,1639378441399271473),(1608,959372835784204340),(1609,9187514498681872752846),(1610,1396146124343336982),(1611,10367633169960086642720),(1612,14020088501504192159789),(1613,4612140935321771155488),(1615,986407079945412756),(1616,1612345298024915023),(1617,1116979029653635204),(1618,1603340847884836932),(1619,8032705751221024315005588545470493),(1621,968378385771675814),(1622,16711680064),(1623,8117540287063797244057),(1624,1117016417277452492),(1625,107606942186589563183054925),(1626,140203236507838),(1627,38386973864496575793192992),(1628,990910129817288852),(1629,68725181423645),(1630,115465402853049207104331808),(1631,11806488233050628382752),(1632,990910679572979859),(1633,1477234008655077393),(1636,2213848007115335213078),(1637,7674714826158011121799),(1638,9335020892328060952733),(1639,14093884496543492988990),(1640,13023838211936405069853),(1641,140204712624301),(1642,140204712566957),(1643,932341890627543180),(1644,269902968788186869195566759980),(1645,4095636594410358423596),(1646,76471494859125663271723153),(1647,38387896201692564689485856),(1648,3726656680786439381000),(1649,74961592143371466979074180),(1650,314473646274561299195126587417),(1652,2398355985746635202568),(1653,1531292599561445461),(1654,2398355985746635202582),(1655,38387453479834795660148768),(1656,1139547059999326365),(1657,9150557956290641444996),(1658,9408947485158948569250),(1662,106115624304785),(1663,475426708082689692630238068884),(1664,8412688192243149996164),(1665,4611978786491718869024),(1666,76170591772475986719899784),(1667,2251609936497299083896645445173292),(1669,9187491976833297457287),(1670,75264044833085625088704680),(1672,38388006895682650913603616),(1674,68916815471344631917691028),(1676,66497967581805463070761108),(1677,77078097798419908260020381),(1678,122408425186410819356295234),(1679,119688342092277903713206338),(1680,38386973864499874327928857),(1681,66498779238544706290983045),(1682,1121517267924459668),(1683,68007870329103000978653317),(1684,139101979713693),(1685,1148536114828992693),(1686,12986944728737795022865),(1687,7674705805214861066376),(1688,12987070831177568526368),(1690,12986944723789791100945),(1691,12987070831177568362525),(1692,959366236432547864),(1693,9408978994413287415970),(1694,959366236432547868),(1696,8191340761509778399374),(1697,8301823051074750234764),(1700,69823657410009289765077124),(1701,38387896273767753061204000),(1702,1720444885033402462),(1704,66498484090639526938181777),(1705,20937876497285489741964483696322510914),(1706,140204712829133),(1707,936844940499099788),(1708,9408965512753543741602),(1709,4685765761687045447712),(1710,64382089111547529435299997),(1711,6493974569610130817159),(1712,32947139744644019507281964),(1713,38388006751547119590703133),(1714,1603350193599430733),(1715,130307430326404),(1716,108211847827261846859669536),(1717,11437445232199360462895),(1718,140204712845519),(1719,3456759802610970293228846808983953707041439748),(1720,1261052430515437593),(1721,7674638256168252850309),(1722,11806479192864682352657),(1723,16913473660),(1724,631423777459952433327488295118),(1725,107605171299158485925003268),(1726,1531279404817883141),(1727,8191286718314249896081),(1728,14020088513050138124341),(1729,131407076188294),(1730,136903627571353),(1731,16711483492),(1732,954862087519248519),(1733,1013423728363749521),(1734,92369245626500),(1735,1139534415615606868),(1736,136904298651801),(1737,1148541614803247264),(1738,9187586534833151721620),(1739,3394583743570578186262),(1740,1121531562246471833),(1742,539799287857172058024212349070),(1743,139102986444973),(1744,8191327264458147291289),(1745,139102986404013),(1746,37782510954696409440813088),(1747,65288783476248604302254213),(1748,477902286114187410320435323021),(1749,762645420148292059988551499829),(1750,609136020532996765652402487430),(1752,9187514495383337353363),(1753,756688860172394633),(1754,972878684850626695),(1755,1139528367697231896),(1756,2924897),(1757,7969822190145161560199),(1758,309514329740872988338164072470),(1759,68915560935102388437680260),(1760,62870636653085369849487496),(1761,231),(1762,7674777876553801015432),(1763,628924319453546936595252944961),(1764,616568796932149592303285739585),(1765,309516143240291881925116133414),(1766,1148539963119689881),(1767,55616491367525793297211525),(1768,6457112614906776092808),(1769,100616589467780),(1770,9076770979996407218326),(1771,815243902068105350),(1773,1139547059999383758),(1774,1139547609217957975),(1775,186923755470933),(1776,1540287703718486038),(1777,609136019573626447386241253544),(1778,923334141616988300),(1779,38387896215219308503482400),(1780,5132034004222503398238868954660896),(1781,37480722203628425615786021),(1784,8194856082979735404887902930714630),(1787,463926292661288996),(1788,5571277035616017260552),(1789,1035925232349929606),(1790,1139540463198052540),(1791,8449437547608159789189),(1792,14905446628856040898589),(1793,75263749797769335767507092),(1794,3579078225696647258134),(1795,4612122917624860639254),(1796,114859759342597481028755488),(1797,12617964804669589348377),(1798,14905446626656480772125),(1799,233650919079944),(1800,990910679573217413),(1801,11364333889867944992818),(1802,3394583752916427022358),(1803,3579051193653321211926),(1804,8302034753247350628505),(1805,12987070831176628543513),(1806,67),(1808,1531277205324726301),(1809,1261061223655587857),(1810,1139547060267884750),(1811,140202632265903),(1812,8302025742199402438809),(1813,125358352932996),(1814,14315015698960621871108),(1815,8301967182757513920662),(1816,140202833731774),(1817,3579082718850914066440),(1818,1139540462862344349),(1819,1148524020200972441),(1821,140203706294462),(1822,17114456254),(1823,96717644530288697423372305),(1824,9408979001009820156061),(1825,140204713099439),(1827,3726683693039764258852),(1828,11807303351597028188192),(1829,9408960992110882447510),(1831,27807507699143586353487898),(1832,1121520016703504534),(1833,4685909894469455093782),(1835,1445708812404686877),(1836,972894631594926228),(1837,37783433305411993446514748),(1838,1720444885033271343),(1839,1416267478904373287329931476820438746099048473),(1841,77078282130749906077515828),(1842,8302034753246813757597),(1843,1148541614534819985),(1844,9076798002144061571207),(1845,8191327264457945718919),(1846,999917878962151559),(1847,1121518367436087431),(1849,9076770979996205637767),(1851,1139534415212552337),(1853,139104127328388),(1854,8032705751221024314995692940820509),(1855,115457101809195093984813111),(1856,1747423596542001168),(1857,74357129229057803783684231),(1858,1139528917520195737),(1859,1387177408264028189),(1860,1130525566757953671),(1861,11806208975238779346969),(1863,6936818032816577216652),(1864,1148541614803255456),(1865,1139516820744904864),(1866,968373436022988947),(1867,9408852908468806017232),(1868,1013430876934693071),(1869,3579082725447983898646),(1871,999917328870719671),(1872,1787965337627672585),(1873,9076798001594171441305),(1874,11437553318590417354774),(1875,136903896260761),(1876,38387453493361538668937248),(1878,7563957791726800871560),(1879,140204712845487),(1880,11806353092076257116189),(1881,609136020754362200886062203014),(1883,9076626847212990808211),(1884,7932955736241568268438),(1885,1121518367436087494),(1888,76171514123198172359172303),(1889,972895730300821599),(1890,8117526774614708363397),(1891,959367338091905177),(1892,8302007711856162185364),(1893,136903493345433),(1895,1031444175731146949),(1896,7674732831760427630725),(1897,11806479192865823432736),(1898,1540278906014343187),(1899,9408654726442077364369),(1900,15053034108739421585474),(1901,2576128490155799620174094440783916),(1902,936832844864520327),(1903,172884213672599256706803184701654805520416),(1905,959366236768223379),(1906,68916446482411162749247630),(1907,1585336894333091919),(1908,968375087236694163),(1909,9335178522162974015650),(1910,3813600310836321025920709897248486133677998084),(1911,8117540287059971874949),(1912,14020088513049064284205),(1913,5030592243528567713122289458528404),(1914,9408852905718818726041),(1916,1117009815845118086),(1918,76472675441733133644497041),(1919,7674566190327542120583),(1920,1121520014555783321),(1921,1603336999258464292),(1922,828762948495523990),(1923,828762948495548566),(1924,8301827550826086908040),(1925,139103322153113),(1926,38387453493361538601828384),(1927,9335178526562966872196),(1928,136903627546777),(1929,4686022490505305563183),(1932,11400650854583381794869),(1933,13023838211936069525533),(1934,1261023840260202504),(1935,139104060407987),(1936,8117526774611486359576),(1937,1139531116745236676),(1938,9224227824150620070045),(1940,186923755429973),(1942,1139534415213011092),(1943,139101979811997),(1944,3579051200253008257049),(1945,123314344747336099095494722),(1946,1540287703248216083),(1947,2213857015963857395734),(1949,1117016417478811854),(1950,8191210155471317213326),(1951,1612349146651205719),(1952,4990007617582350495526918747070519),(1953,11400650854581838192669),(1954,65289927187903518518485139),(1955,140204243116222),(1956,68009936535594184767242373),(1957,1013431975707672733),(1958,1139534415213011140),(1959,950363987329343654),(1961,169328817692725),(1962,139101174472756),(1963,119311306506264),(1964,1116979029519540358),(1965,12544263402266236141574),(1967,262463237744553761983627837444),(1968,14093884498192760496175),(1969,609136020865056176677292982406),(1970,1585320401457242144),(1971,4612235513112969232461),(1972,38388006895679900658098201),(1973,4611978784842451255318),(1975,65894427121817113412665477),(1976,1013430876934693072),(1977,999917878961954963),(1978,314474552046588806481530060829),(1979,562997787881807901),(1980,8744747577974843482260),(1981,9076622342514455814294),(1982,616563056527164675221070561412),(1983,846777347407683748),(1984,119687567288493311217205314),(1985,1008906931979452512),(1986,11437373172956055117849),(1987,194070581051477),(1990,96718751479049958212427805),(1992,15385134050510213914643),(1993,999903581619535899),(1995,5679337159514505195038023350485017),(1996,5111724360241326109880549926764700),(1998,65289927187904618030112904),(2000,8302034749398522790045),(2002,343036530736006178616487317830372400824345),(2003,7932928701997742456968),(2004,4462608014786254092587878518456456),(2006,15089914069593136472110),(2007,15237582618667923464254),(2008,563003285440045109),(2009,869299744127860893),(2010,15975317252734615683097),(2011,4686035998007800537120),(2013,1112492474403037348),(2014,126457663250599),(2015,2576175538225075449395465035399212),(2016,1860043276791988246),(2017,932349587209011350),(2019,12987079838376689066064),(2020,1139516821348786321),(2021,32038895686787773938122796),(2022,954848891298914397),(2023,186923755413586),(2024,8191250689517230866567),(2025,869295895434625184),(2026,1139528367697264668),(2027,14093884496543895789647),(2028,1878056575655444533),(2029,37782068115730203068801032),(2030,3579091739246522998806),(2031,11806776463426780045344),(2032,12987985061900783452168),(2033,107607384908447333017559072),(2034,9076838533990616522902),(2035,15089828501747556081668),(2036,9076653868811761819798),(2037,96718677692073663508422681),(2038,38388006895683748143276049),(2040,1950163646374445088),(2041,14905541226988472623148),(2043,7969700589106596290695),(2044,479138676634403133196872564140243677446176),(2045,1612356293946564646),(2048,307042075775561167789715668996),(2049,7748456756011550802067),(2051,140204712927415),(2052,8296352310013454361379438493581316),(2053,631418941572030871145016434838),(2054,115465033918169381509677135),(2056,35893435875760034625076810092987433105),(2057,140203236532407),(2058,14020088513049668362285),(2062,1589839394113028149),(2063,10330568530182749265945),(2064,1387164214929825837),(2065,1387177409069375541),(2066,9334921800490532733085),(2067,8781505959233355653262),(2068,1035923583082487951),(2069,116559507660869),(2070,9408839372927153684625),(2071,1107989974287311011),(2072,1148555358832697527),(2073,855785096552431751),(2074,42373645526096368761749253812720402577),(2075,1134999475543613501),(2076,123709958094993),(2077,1148555360443678927),(2078,7140250064340820585500926894383129),(2079,3726481021159518445573),(2080,2398355985198288879648),(2081,1878056576125411410),(2082,421971238626584757636342782444356638179334),(2083,1013428677844246721),(2084,4612235516959246426141),(2085,114859316620756203868667949),(2086,1013428677709635731),(2087,702640711069343769),(2092,17114579119),(2093,9408979010358152175778),(2095,14905446628856040955950),(2100,1603338098971279396),(2101,88520954478620),(2103,92369782513692),(2107,6494042131851214160008),(2112,105015642783906),(2114,9408965512753544028359),(2118,6678405983748827086872),(2119,9408979012007419617442),(2120,11363649248705133297709),(2126,1013431976714690720),(2127,549700692219197857197966205078),(2129,8301904129064732737693),(2132,1315106070867517444),(2135,100616253898804),(2137,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc4344858b0eb1 0x37407c88bc8687 0x241447b834311e2 0x23f447a865b1206) (w 0xcc10388fb0822 0x1a442c5826e81bb 0x3e637b88f1028e 0x51e12b8f191c91)) (q (w 0x1d4c227801d05cd 0x51c7f98a211f7e 0x15f42c581e307fe 0x2c8c68883bf078a) (w 0x24345b886f701f2 0x3d4078809911e6 0x48c09480ed01ee 0x81c47d841101ba))) (q (q (w 0x240c48288f711fa 0xcc47a81b30cb6 0x27dc0378b028133 0x3762c381b31a62) (w 0x13743ed8af902d9 0x13ec39c8a371012 0x3742e5853b09ce 0x30f45e58049009a)) (q (w 0x29e461082270076 0x1a4419282d50776 0x6cc32d88f70602 0x26436f851711ea) (w 0xcc47d85871612 0x14ba026c0ed114a 0x24c0cb814902ca 0x1ff206ecdd70372)))) (q (q (q (w 0xac4758890d0776 0x196c45e8c65187a 0x13447980ed0366 0x23ec2c38b37111e) (w 0x2dc29f803311ea 0xfc04488a50132 0x24c1f740f99216 0x23546eb81b901ba)) (q (w 0x1dcc415839e81bb 0x1f543eb87d913ea 0x2c240d980dd01f2 0x2cdc447804d01da) (w 0xcc47a88fb0b0e 0x229404c80b70a7e 0x136485803f0112 0x172c2fe8edf1219))) (q (q (w 0x196c48188f7009a 0x23d447d85870366 0x26405b853f0066 0x242c01f8089114a) (w 0x325c66c8b64809b 0x13ac81584cf0ee2 0x385463a81230d7e 0x241447b804d161e)) (q (w 0x161c01988f50366 0x26405b853f11f6 0x242c01f8089114a 0x3762698a0a809b) (w 0x23ec2c3804d0856 0x6cc04c80b70a7e 0x23d44858089114a 0x361a026c03f0066))))) (q (q (q (q (w 0xa7c55a40899936 0x226044890a8133 0x151c6d890111821 0x22f444788a50212) (w 0x6840d681b50366 0xcc47a865b11aa 0x6fc1cb40b78dbe 0x6747ef834481f3)) (q (w 0x1be466c4165826a 0x6dc6328aab1596 0x263c5748e0902ca 0x20bc41287db13ea) (w 0x3e444784d71246 0x39ac27386090f8e 0x12a42fd84c118f2 0x3a9c0848a371b62))) (q (q (w 0x23d432d890511ee 0x242c2c386df0066 0xfc02680b70112 0x31da07cc8fb0a8e) (w 0x59619282d5164e 0x5b636f811b1b29 0x9be71e8f47146d 0x2fd476f8d1d0c2d)) (q (w 0x161c47b890d07ca 0x23d4482865b1206 0x5b4479852d0066 0xcc07c88a51612) (w 0x2dc044890b0b0e 0x35e2044c8fb009a 0x3df207cc47d0be6 0x5b629f88d50cbe)))) (q (q (q (w 0x235432b8b7904e5 0x3b43018ec1016e 0x5b401584c50986 0x392c2fc84f51306) (w 0x10a469280f9146e 0x1b7c044853f14c2 0x258c32d803f009a 0x196c07c8a371c96)) (q (w 0x22429f86df007e 0xd141b48be082db 0x23cc52e8b6311e2 0x23d44748da101da) (w 0x15e427a853f0066 0x17ec51b42739a4a 0x9cc173c56f0563 0x349401f80b71216))) (q (q (w 0x5b4486804d0112 0xc4682865682db 0x3b408987c70056 0xb9c4748e6f1926) (w 0x180c32d816d114a 0x2984214803f016e 0x22602680891a4a 0x374c45289a711e5)) (q (w 0x172c47e890d1b1a 0x5b6688890c816f 0x27e2139c2d911e1 0x26e447942d99b4a) (w 0xdec2ff8b77121a 0x5146c6875685cf 0x2f821b2c1b3114a 0x22941b483450a9a)))))) (q (q (q (q (q (w 0x2b64273865105b2 0x196c481844913f2 0xd1459e439791e2 0x6d40d9888f114a) (w 0xe7e01988f5072e 0x223c452854d1fed 0xdec16c81b50366 0x112401988f5073e)) (q (w 0x22921cfc65b1206 0x6d40d9888f1486 0xdec17382d90f8e 0xb9e25d84c90b96) (w 0x153452180b70269 0x223c45285ff068a 0xe5c0d081b50366 0x12ec224839f05ce))) (q (q (w 0x15bc51b85c50992 0xcc47a890b0af2 0x23f4026803f0c06 0x172c32d89030112) (w 0x36ec451813a85cf 0x6cc45283450a9a 0xcc47a88d50342 0x18fc6df439f91e2)) (q (w 0xdc4ea85150dae 0x23c41a2854d1c06 0x1944224897a87df 0x23c41cf83ef114a) (w 0x10462e5865b1206 0x115e0d986890251 0x11240d982d90b16 0x3bb4486447986f6)))) (q (q (q (w 0x20a425b85f7130a 0x1a0c0488a371046 0x1fd413d84a9099e 0x3a847f583ff0ece) (w 0x11e402e81e300be 0x112c2c589a901e2 0x11240d9841d05b2 0x241447b854d114a)) (q (w 0xdec2e5865b1206 0xffa048c03311ea 0x288422b81e3028e 0xefc1e2857d0b16) (w 0x243427786f71646 0x240c48288f70bfe 0x6cc254837b0cb6 0x6cc4d4803311ea))) (q (q (w 0xcc47a837b0b96 0x39245d382e8828f 0x78e1fc83ff04f6 0x1ec424bc98512d1) (w 0x240c48288f703c6 0x23f401988f50cb6 0x78e28784e70b96 0x196c48184970fa5)) (q (w 0x2b5a24bc50f09ce 0x78a25bc6f90afa 0xdec25b88fd092e 0x78e2e5803311ea) (w 0x78c2c5901d090d 0xcc47a837b0b96 0x2dc80841e38952 0x22f444785ff1da2))))) (q (q (q (q (w 0x78c0d081ad036a 0x132425d8147114a 0x143c27b84f9146e 0xb9c20880910a2a) (w 0xcc47a890b11aa 0x22447e804d007e 0x240c0f58dc68123 0x23ec01988f50cb6)) (q (w 0x23f401f890b0122 0x340c47940918112 0x1d0405bc3bb07d6 0x23d40968a370d46) (w 0x22f42c388fb0066 0x3ebc54541478b1e 0x25a4363904a83c7 0x1f544c28a45131e))) (q (q (w 0x35cc6e941eb8fa6 0x6e404b84dd011a 0xffc14f82a3111e 0x1ebc7f9824f03d6) (w 0x235448288f70952 0x163c45e858b0afa 0xcc47a81e30dee 0x2b820f5c65b1206)) (q (w 0x11e44d48b3501da 0x327c0a4854d114a 0xeec1f281eb146e 0x51c4868b7103c6) (w 0xcc47a890511ee 0x161c47d858f117a 0x51e47e865b1206 0x25f447986231669)))) (q (q (q (w 0x23d44868b71134e 0x196c48184490066 0x37120f1c8a511fa 0x2cd426681b91dae) (w 0x23544be87b300b2 0x374c02841eb8892 0x2c403d8081097e 0xeec14f82590152)) (q (w 0x20543ed83f907fe 0x23dc02c8ea11e6a 0x23d432d890311aa 0x11242cd80970066) (w 0x23ca151c65b1206 0x223c5a98fa502ca 0xcc47a890b11aa 0x22447e8091009a))) (q (q (w 0xb9c0dc82a285cf 0x4b451b81eb0c0a 0x194422287f503c6 0x51c47883ef114a) (w 0x196c481890511ee 0x22447e8091007e 0x162c2be8579009a 0x161c47d858f117a)) (q (w 0x2d7c17341479216 0x1114510827709c2 0xfbc452865103c6 0xdec1bf836f11e2) (w 0x241447b814706d2 0x23f401988f511aa 0x15f42bc804d0112 0x23ec2c788bd0b16))))))) (q (q (q (q (q (q (w 0x2a20a3c90b0b0e 0xc41d841e3970e 0x1f1c1958a371dde 0x320c7fb8515193e) (w 0x223c45282e10a9a 0x6840da81b3073e 0x163c47d88bd028e 0xcc47a85790b0e)) (q (w 0x242c0268091007e 0x3bbc01881e2828f 0x145419582e10f8e 0x3fdc0d0839f1906) (w 0x6b445e80910a9a 0x6d444781b3114a 0x78e026803311ea 0x99450a8db30151))) (q (q (w 0x34120b5c08102d6 0x5e40a287c700ce 0x3fdc301808102d6 0x25c0f181ad117a) (w 0x2294026854d0122 0x6d444781a10366 0x409a0b5c03311ea 0x293c79e824d0d56)) (q (w 0xdec4dc890d02d6 0x23cc04b814711aa 0x23f40488ff70452 0x6b445e890b0112) (w 0x2294026854d1156 0x6d444781a10366 0x5ae32d803311ea 0xd1409a8da71b19)))) (q (q (q (w 0x1342a6816b11e2 0x22940da888f0342 0x5ae01988f50366 0x20402b84b91db9) (w 0x24341f68a4f044a 0x67419888f30466 0x1f1c6c68b3d00c2 0x22f40d0865b11aa)) (q (w 0x25c0d988a5035a 0xcc47a81b5111e 0x78c26e8a4283c7 0x5ac47d85bf1906) (w 0x23f40488603012e 0x22f4485804d0112 0x22940da888f035a 0x5ae01988f50366))) (q (q (w 0x78e0cd828d0151 0x78c04a839507a1 0x2354033807b02f2 0x524447803311ea) (w 0xd941e841eb917a 0xa5c04985710f8e 0x23ec0f58d8d032e 0x6d444781a111aa)) (q (w 0x28dc0a481b3114a 0xcc47a81ad117a 0x8962a68c9e83d7 0x22940b58a3703d6) (w 0x242c0d681b3117a 0x13401f803311ea 0x20920b5c1470122 0xe9c81a41eb9362))))) (q (q (q (q (w 0x223c2e188f11ab2 0x54c83788d51246 0x11243b0890d1b92 0xcc47a865b1206) (w 0x1d84486870703d6 0x240c01988f50892 0x89447d81490cb6 0x81c452422591fa)) (q (w 0x81c64f88fa840f 0xdec2774207844a 0x4b42d38b71072e 0x154c47e803311ea) (w 0x180c51b8225040e 0x2c24328843a840f 0x196c4818033114a 0x3b5c35d422591fa))) (q (q (w 0x170c266888f11e2 0x3de40f586131246 0x23543518e3d149e 0x54c837803311ea) (w 0x183457b882483d7 0x24345b886f71dbe 0x13fc2df822503d6 0x23d432d890311ee)) (q (w 0x81c47e86030066 0x224048814702d6 0x7ae485803f009a 0xe5c224837b05b1) (w 0x196c481803311ea 0x310c6c6422591f6 0x23c41a2813b026a 0x99680e86128453)))) (q (q (q (w 0x340c14bc3bb1c79 0xcc47a822516e2 0x8a459d88f311fa 0x54c47d906f0a9a) (w 0x243414b8a0c844b 0xcc47a837b1a22 0x81c0f58225114a 0x23f40268091007e)) (q (w 0x5ac48581470112 0x23cc1f58e3c8453 0xdec688890d0452 0xfc103803311ea) (w 0x134048814702d6 0x8a604488fd1216 0x98c13581b919ad 0x1b5405282fd111e))) (q (q (w 0x346c1dd8a4f11e6 0x1a8c71e81650e76 0x235448288f70db6 0x3f72052c03311ea) (w 0x23c432880a516e2 0x7ac11288a50452 0xfc01988f5040e 0x13404488fd0122)) (q (w 0x2960b581471216 0x38f439d83bb17f5 0x36f45b886db0d46 0x7ae47e803311ea) (w 0x11247588b610fa5 0x59439f88f30776 0x240c46a86db0e0e 0x5b401988f50cb6)))))) (q (q (q (q (q (w 0x23f432881eb146e 0xeec34e83e482cb 0x3ac20f5c03311ea 0x24345b881eb10f6) (w 0x21520f5c03311ea 0x2c545898843083a 0x23ec224902b1936 0x1cac32f8c031202)) (q (w 0x23c40b288a503d6 0x23f432d890311ee 0x1b6c05b826e82cb 0x5940b6803311ea) (w 0x29463288bd11fa 0x224048814702d6 0xcc485803f009a 0x6b436089fc807f))) (q (q (w 0x16aa026c37915aa 0x1872048c54b01aa 0x29143dc40a58be2 0x223c186844b0ee2) (w 0xf144c881c711fa 0x6942e58901122e 0x23d4313861d0cbe 0x243448288f70066)) (q (w 0xfac7a340a5814a 0x51e19a88f0816f 0x1b420b2c1a51c91 0x21e4576416b897a) (w 0x1e2c0af416d9012 0x23c20b6c59502da 0x80c47841eb874e 0x7e60fc88f08407)))) (q (q (q (w 0x23c2103c33d11e1 0xbec478422585ee 0x98e4b688f08453 0x23c2135c96f11e1) (w 0xc94478426f85f2 0xb661c788f08547 0x23c2173c39b11e1 0xbfc47840d781ae)) (q (w 0xbe64b888f085ef 0x23c2070c2e101c1 0x31c47840d981b2 0x30e06188f0818f) (w 0x23c2065c0cb11e1 0xbcc47840d381a6 0x37e06f88f085e7 0x23c217dc33311e1))) (q (q (w 0x7fc47842fd8672 0xbfe19188f083ff 0x23c216ac2d511e1 0xb841a542d785ae) (w 0xc9617083468647 0x23c2195c2e10765 0xea447843338756 0xce657d88f0866b)) (q (w 0x23c219ecb3111e1 0xe544784347957a 0xd9658088f08697 0x23c21bfc81311e1) (w 0xd8c478438f97fa 0xe5635688f086c7 0x23c21cbcb2711e1 0x2a94478426984d2))))) (q (q (q (q (w 0xe7e61088f08737 0x23c21d3cbd511e1 0xb841db43a99836 0xec657788f08757) (w 0x23c21d9cbcd11e1 0x335447843b7905a 0xfbe68688f087a3 0x23c2208c7cf11e1)) (q (w 0x3ac478443b9a52 0x11e66ae88f081d7 0x23c2243cd3d11e1 0x301c47844978c56) (w 0x12fe69d88f0897b 0x23c2262cd2b11e1 0x2a8c47844c99a16 0x14b671488f089df))) (q (q (w 0x23c2297ce9511e1 0x3c44478454d9bfe 0x15be3e888f08aa7 0x23c22b8c75711e1) (w 0x28d4478459b9dc6 0x16fe76b88f08b57 0x23c220fc41f11e1 0x82c47845c39e8a)) (q (w 0x178e1708d888417 0x23c22f6cec511e1 0x3eec47845f99efe 0x185e7bd88f08bff) (w 0x23c2311cfe911e1 0x30a447846278dc6 0x18fe82d88f08c57 0x23c2326d08d11e1)))) (q (q (q (w 0x33fc47844e189c2 0x19b651388f08ca3 0x23c2341ce9311e1 0x296447846899422) (w 0x1a7651688f08d23 0x23c2320c64111e1 0x30ec47846a5a11e 0x1ab651288f08d57)) (q (w 0x23c2359cf0111e1 0x2d5447846b5977a 0x1af666088f08d73 0x22e2364ca2911e1) (w 0xb8448e46db85c2 0x1bbe69c88f08dc7 0x23c2378c2e1162d 0x29e4478431f863e))) (q (q (w 0x1be666688f08de7 0x23c237ecc3f11e1 0x3b1c47846ff9886 0x1c8e57e88f08e37) (w 0xd22397cc0911e1 0x19c447842e185c2 0x19c646388f08693 0x23c201bc03711e1)) (q (w 0x318c47845118a22 0x4e00988f08e77 0x7428286c705d5 0x151407c473d803e) (w 0x178e2f18dba8e8b 0x1bdc39884b512e5 0x1d5602f8f1c896b 0x23f23abc34111f9)))))))) (q (q (q (q (q (q (q (w 0x1bdc54147678cca 0x1d5c4ba88fc8ed3 0xb5c36c475791c2 0x152c44942d78e12) (w 0x163c3078a888e13 0x329441c8bd88c1f 0x1e5617f826a8f23 0x291a3e4c6bf1391)) (q (w 0xfe23e7ca45131e 0x6943e787d516ae 0x255c37b89670dea 0x1d7c43c87190b1e) (w 0x1b061bc86c11d0e 0x1b94494899b12a9 0x6944b386c10dce 0xde437b87cf0ee2))) (q (q (w 0x165c2ae85da8d83 0x176e0de8f4a8abb 0x94238cc6151299 0x39ec7a6425184ae) (w 0x168a3e8cdfd17b6 0x1b3c11447f180ea 0x20b61c38c169027 0x91c44f8bd118dd)) (q (w 0xb7e27282de906f 0x218e52289f5169d 0x17a436884991c31 0x33406084768933) (w 0x3604249867e8da3 0x234a33fc37b0e2a 0x32f451048679a3a 0xaec3468bde90e3)))) (q (q (q (w 0x1a363b389548577 0x25523b3c8471ff5 0x20ec83448738cca 0x1d9e3b387c090f7) (w 0x9ba3e0c27316b1 0x85409d427384e6 0x224e4968fce9123 0x1d62355c1c90d55)) (q (w 0x1e5a451c3870b1e 0x1523cbc4f909ee 0x84177405380a6 0x1564e78a4502ae) (w 0x26dc4c285d31405 0x22ae01f890882af 0xd6c48448b591fe 0x13ca1adc3eb040a))) (q (q (w 0x2e4c47d48b98a92 0x1bd448582a31172 0x1d0439f86d5183a 0x23fc2f8869f0dce) (w 0x24241f5835b1156 0x25fc62d8a3686b7 0x1b5626b8d2c8d3f 0x3542158c5f50561)) (q (w 0x30040d548b98b72 0x14dc2fd81190226 0x1b7c29f84f51d76 0xb3480041ab9212) (w 0xba48108a3b0c66 0x14a29bc7b1106a 0x282439988f30776 0xbcc37a8537136e))))) (q (q (q (q (w 0x3c7c394872106d2 0x127c48086291446 0x143401d84291d9e 0x300422d84831cb2) (w 0x17d42fd82b1121a 0x240c47b85cb0bfa 0x14fc27a803311ea 0x196c0d5870d0dbe)) (q (w 0x26405640539212 0xac00986570fb6 0x37c53084290062 0xc9447f8a39121a) (w 0x28fc09f87c711e6 0x46c02885ad0b76 0x3b408489630226 0x14d46498aff1006))) (q (q (w 0x6ac30480531cd2 0xcc47a865b11aa 0x242436f853f09ea 0x27a40c1808a8027) (w 0x23fc48685e9128a 0xae48480130112 0x6945b1899111e5 0x15e4015890b11ea)) (q (w 0x2bfc2d78c65117a 0xcc04488ff11aa 0x14d44b180131212 0x242436f853f09ea) (w 0x4c04488ff0bd6 0x2ca418640139212 0x1124286842908ce 0x22944478b350f2e)))) (q (q (q (w 0x70c0e384cd09be 0x240c43e86210c3a 0x23f401988f50cb6 0xae48485490026) (w 0x56c3568e5f11e5 0x23dc48289cf0eb2 0x23d44d6803311ea 0x24242a486030066)) (q (w 0x70c0e388a5111e 0x136445e86250342 0x15e456985af0952 0x14648485490056) (w 0x14463285af0055 0x14638689090066 0x197c47984c71201 0x23f40e188a509e6))) (q (q (w 0x24342a4870d0026 0x144486825f1212 0xaa028c9090a92 0x24240288d770b5a) (w 0x4c6ee88fc8057 0x23fc484803f00a3 0x144484402b8056 0x14e32f890880a3)) (q (w 0xf944b9875b110d 0xdec01585cb121a 0x242c484803311ea 0x29c28c88f300a2) (w 0xfc47f85491d96 0x2432044c90900a2 0x172c01988f5134e 0x23f447989090056)))))) (q (q (q (q (q (w 0x242c04488a50026 0x23fc01585f100a2 0x4e4848051007e 0x18640de80a51179) (w 0xdec2f7869f15a6 0x22445280130d5a 0x242c015803311ea 0x14401f88ff0a92)) (q (w 0x99c47a40139212 0x1ec06c81808057 0x184086813080a3 0x2ecc58c845a8113) (w 0x1192045c6df0a86 0x1fc204cc42b09a6 0x11f404540a59eee 0xde46ad408b8cb6))) (q (q (w 0x4fe01d8f5a814f 0x1f542e583911d61 0xde466888630c1a 0x23d400988fb035a) (w 0x395c7c6418184ce 0x1424242845c8357 0x12b41bd835284bf 0xac62b9839884cf)) (q (w 0x1b9475788c30c5d 0xbce48488d5007e 0x2ba4192c9510899 0x22942bc81b31afa) (w 0x241419985530e52 0x4c47d902b11ee 0x18a401988f51156 0x2404484865b1206)))) (q (q (q (w 0x296c41a884100a6 0x142a1a9c83d1056 0x240432d89030c52 0x10ae00988fb00a6) (w 0xfbc4a88f9711e5 0xd4c45286870366 0x313421583330aa6 0x210452d882b095e)) (q (w 0x20fc41a883d0ef2 0x40ac47b89050c6e 0x23d4455801311f6 0x14c48086290066) (w 0xd4e484865b1206 0x20ac5f8895108e5 0xfbe41f883d0ef2 0x1ca4644857901b9))) (q (q (w 0xfbc022867904ba 0x23cc1f281b317ea 0x28dc19e88a50952 0x10ec1998553083e) (w 0x23ec81588f7120a 0x23d4455870d0026 0x240c02989010066 0xbcc48689090cb6)) (q (w 0x254464440dd83de 0x20944218d6918a6 0x23ec47b82890366 0x14c48086290026) (w 0x10644cf887e87cb 0x34745358fad0ea2 0x1a04426885310a2 0x110c76143ef8592))))) (q (q (q (q (w 0x1614269809911ba 0x361419888f307de 0x24141f288a50a8e 0x1c3400988fb11ee) (w 0x14c480803311ea 0xf96486865b1206 0x2d0c221864b1e81 0x1ebc6f840998132)) (q (w 0x35ac40780430132 0x361419888f30592 0x23ec47b89050a8e 0xcc47a86df0026) (w 0x240432d89030c52 0xc94282404380a6 0x313402188a50366 0x210452d882b095e))) (q (q (w 0x20d441e87c50ebe 0x7c41f28045107e 0x24141a980dd03e6 0x4c47d902b11ee) (w 0x18a401988f51156 0x196c48180531202 0x10e179890d1212 0x25e4834828901b9)) (q (w 0x196c48180430fce 0x4c81588fb1212 0x117a021c0531202 0x176c0204099841a) (w 0x150c04585eb037a 0x106484804311fe 0x3ca2021c70f0a11 0x402206ec80d13ea)))) (q (q (q (w 0x3d9c23987990caa 0x243437b85d70bb2 0x207c76a88f306b2 0x229406e8e0b0a3a) (w 0x23dc482838b0892 0x240c31484e90fe2 0x4c47d89090cb6 0x14c480804111fa)) (q (w 0x4c0208205116a 0x13a40d287e08083 0x243206ec7f10b2a 0x32ec5e1820714da) (w 0x24242a7903709d2 0x23ec3f88075116a 0x229402088bd0026 0x22f400988fb01ba))) (q (q (w 0xd6c48640dd8082 0x40dc06e88f31786 0x1fc427480750a2e 0x10445e801311f6) (w 0x3d0c29c402b8056 0x296c28386c70d7e 0x1d9424a40dd96d6 0x5b402f805d160e)) (q (w 0x23cc0d28fdb1c2a 0x3742a986ad114a 0x23dc4858c650f22 0x240c02088bd11f6) (w 0x40ac01988f50cb6 0x150c02989010026 0x229206ec02b11fa 0x6840e181c7052a))))))) (q (q (q (q (q (q (w 0x40ac47d80dd0132 0x150c02989010026 0xffa06ec02b11fa 0x1f6402284af191a) (w 0x1ddc4bc88410fd6 0xda43b8876f0eea 0x123c31480770252 0x40ac01988f511ee)) (q (w 0x164c2c180531202 0x165448580990342 0x22f400988fb01ba 0xac47e85430082) (w 0x23ca0f9c65b1206 0x22f46c88553014e 0x68401988f50082 0xac47e85430132))) (q (q (w 0x2640f988a48133 0x1654485856d121a 0x22f400988fb01ba 0x23f404585430082) (w 0x60429540998056 0x9746448c51121a 0x20ec41280451e06 0x282c40289f509a6)) (q (w 0x6b43868b151bbe 0x26447f803f0b12 0x23ec47b88d52056 0x23f402088bd0026) (w 0x18a401988f50056 0x14c480865b1206 0x1d434640139212 0x7242d68a568057)))) (q (q (q (w 0xfe2f78a548067 0x2552020c8eb0c85 0xcfc00940539bc2 0x22dc4548b9e8133) (w 0x37601983f11b6e 0x37400a802b0e31 0x25d4009402b8066 0xd0400940dd8746)) (q (w 0xcc58280dd0303 0x197c330832281bb 0x7ce015811f0602 0x2e7c47589d90575) (w 0xfc430180dd03e6 0x7ce0c08b9e81bb 0xcc06e894912b6 0x81632c801281bb))) (q (q (w 0x27d428485792139 0x542103c42f0f7a 0x26c717819b0226 0x104c81283931882) (w 0x2c1416085e708fa 0x23ac1f8860313b2 0x239a089c0330026 0x3d6c34987ff136e)) (q (w 0x427434385790d76 0x84c6b784a909b2 0x101c1828c0b0422 0x7c408983bb138e) (w 0x257c3148e47017a 0x25d44b382071b86 0x180c70e89d918be 0x258447582c907e2))))) (q (q (q (q (w 0x4c2178b050bce 0xac06e8033129a 0xd045cf87568057 0x25d205ec0750026) (w 0x2f446f80130682 0x389a015c0330056 0x23ac1e98d550cc6 0xba439687b08067)) (q (w 0x271c20983690772 0x1124019896713b2 0x2c14475895f03ca 0xfc430180f70cca) (w 0x367c00982c10592 0x370c01580751b1e 0x22a433a40338d1a 0x1d41f88033116e))) (q (q (w 0x108458240338d1a 0x4c01981d90cca 0x233c20d87548067 0x104c812889f06d2) (w 0x23ac2f589c72072 0x22dc0158e251b3e 0xc8a015c033002a 0x276401582bb0582)) (q (w 0x541f886030602 0x4a015c03311d6 0xae01580338cca 0x4c01581c90d05) (w 0x2f63328b048057 0x1c94369852d116d 0x37633280bd0b5a 0x33b401d8c95183d)))) (q (q (q (w 0xd242f689431666 0x18cc0f780230852 0x302c18386c50c6a 0x258439286d31c3a) (w 0x8e10588cf034a 0x44e3e18777203d 0x8c41f8779203d 0x259c46783c30226)) (q (w 0x82c07b893512b6 0x37f4537867912aa 0x374332802b0b5a 0x18ea011c665160a) (w 0x1a944b340dd8676 0x2f42d680dd11d6 0x22da089ce8b0786 0x407a0cdcdb701ba))) (q (q (w 0xda408987d70ee6 0x233c06e8fd48227 0x81c089819a840f 0x24d2011c0230666) (w 0x1d4011892f01ba 0x164c22640238056 0x4a46ef8fcf00ba 0x1de44208adf14b6)) (q (w 0x18a441f8835107a 0x8c43940dd885e 0x1af44e284248047 0x16b42a5852d006e) (w 0x26ec09a403785fa 0x1b3c2b781c3074e 0x2c142a78d99138a 0x8c34582fd006e)))))) (q (q (q (q (q (w 0x24d2011c87300ea 0x197446740378cca 0x22dc26f8be501ee 0x257c24d8f0b1062) (w 0x1d62d688211b86 0x44e6aa866320b1 0x148c44f85cb2071 0x1f0c3b78ac114ea)) (q (w 0x259c1e1843916c2 0x1124467828f0226 0x22dc4af80f70cba 0x23ac03a854b1b86) (w 0x8c43985ad0cca 0x4c05e802b006e 0xde34286ba8047 0x18044a184bb1485))) (q (q (w 0x6540ce8149028a 0x2f6036815480eb 0x2012089c6e50c5d 0x5566ef842f10f6) (w 0x26244db8bf9156d 0x8cc3f8419b8792 0x19b40f68942840f 0xb544758f070696)) (q (w 0x1bf2105c0bb11da 0x82e10590b301b2 0x4c03480631285 0xa2606d834c8467) (w 0x1d1a14ac7dd042d 0x39f2179c0ef01e6 0x48c483805d160e 0xbf63bb882b0252)))) (q (q (q (w 0x33b421a8437179d 0xc8e0df8d7e860b 0x4a192c54712ad 0x7047d342c18582) (w 0x9ce06182728663 0x282a19fc10f0c2d 0x250a1a0c42f09ae 0x1382086c103021a)) (q (w 0xd2648785bf1b82 0xd363f88fcd0f69 0x704391837f138d 0x4a0a3c68b028e) (w 0x38dc009406580ca 0x3a62d980e886a7 0x1c221acc6dd0025 0x1694008435b81a2))) (q (q (w 0x2244a140118b6e 0x4246e782150766 0x6640498ca28113 0x15140b5437f833a) (w 0x163c0d38aaa82d7 0xc5410c834a8717 0xe4e05d82d5205e 0x37421d1c9b70969)) (q (w 0x1fe4270807b0052 0x19340888365072e 0xa8c24b80cf062a 0x22dc1f586e705aa) (w 0x6d41b188891472 0xe9e34581a1035a 0xa8c71d821b1839 0x22cc37382d5116e))))) (q (q (q (q (w 0xa8c55d421b87d6 0x7b41208de287a7 0xf4c45b43e585aa 0x46c457821b115a) (w 0xc7210dc3a71162 0xfac10d86230526 0x1b9c0d082d50be2 0x86e1b183a71162)) (q (w 0x67431180952051 0x413c46085f107d6 0x1cac0d082d50602 0xa4e10d81a50dce) (w 0xa4e14982d52015 0xb5414980bb13e5 0xfac06789568527 0xa4e10d81b30526))) (q (q (w 0x153404a83b70151 0xb541878dfb044e 0x3e0c03d80d9022e 0xc541518956861f) (w 0xfac37382d5061e 0x2ec1c982f8861f 0x22647c183eb061e 0x17e217cc6e71196)) (q (w 0xc5410c84e103f2 0xb5405d8393205e 0xd22187c3eb0dce 0x2f74272848100e2) (w 0xc3c1f588171c62 0x176c7a3800c861f 0x44418785f11c62 0xbe437383eb022e)))) (q (q (q (w 0x6bc0d981a50526 0x360d0821b023e 0x17c445d86e7189d 0x80c1b288ce861f) (w 0x9242ba902c8407 0x121c5e986708493 0x15e4124830f0406 0x5c46485f1119a)) (q (w 0x46c08b811117ba 0x3b417c800d209e 0x6bc0d981a50526 0x404c006c1a10436) (w 0x196c0d989568407 0x196c45b800d0406 0x5a006c363001a 0x22c200bc7fb035a))) (q (q (w 0x227a101ca39145e 0xc6437088cf0352 0x41c16a80610092 0x13a4556406185fe) (w 0x2c144aa89650437 0x35c4678a1b12ce 0x20640308131126e 0xbfc00681a11456)) (q (w 0x250a030c1070d16 0x4c449b80d30186 0x20c2124c10705fe 0x11dc23d847f0d66) (w 0xa4e34580d30186 0x52c13983970769 0xfc44a18b050ae2 0x19c2a785450a96))))))))) (q (q (q (q (q (q (q (q (w 0x153c46781a9113e 0x9241498ec90e5e 0x68416a810700c2 0xe5c840406185fe) (w 0x9aa124c2d509aa 0x98c01490811026 0x1cbc80182491286 0xbfc083891b0d6a)) (q (w 0x18603082150d16 0xebc44c81a91195 0xa440986170d22 0x684069813100ce) (w 0x41c030868b05fe 0x92480187fa80cf 0xbfc10a81310e5e 0x1b841a342738d16))) (q (q (w 0x41c17f89570527 0x86c2d142f980c2 0xc944a38a95129e 0x35c06180171b6a) (w 0x232c0d4889905f2 0x340d0895904e6 0x19c083806105fe 0x2324224834c8437)) (q (w 0x36d446688cf0a8e 0xebc46880170446 0x85406b80c3122a 0x18417f800d05aa) (w 0x5e0d68067020e 0x5c14981ad119d 0x19e17f81070436 0x9241f3809500e9)))) (q (q (q (w 0xb542a08479113e 0x4c40da80610d16 0x5c14981a1026a 0x3417f81070436) (w 0x224779407580ce 0xa4c0338075113e 0x68410d81b5002e 0x5e083806105fe)) (q (w 0x1ec1c78d2702f1 0x1260248efe80c3 0x19e44481b31131 0x1d60d781b51161) (w 0x1fec19e870b1871 0x364063834b0102 0xc641cf908107c2 0x255c37080cf0526))) (q (q (w 0xcf2044c2d511c6 0x2043938c3918c2 0x364326834b09de 0xa4c18c839f2102) (w 0x1a2c45b86e1019e 0x68416a80890366 0x5c03a806702a6 0xa46e883148113)) (q (w 0x8a403d90810696 0x1b84014c39704de 0x1a2c45b864d0ff2 0xa20bcc15305aa) (w 0x255c7c186e101b2 0x4440bc81b311c6 0x1d40338089022e 0xa600b81a105aa))))) (q (q (q (q (w 0x45c10c828b05bd 0xedc0554067812a 0x82c06c83a900f6 0x1b842bb90b3043a) (w 0x19c18a8f4f0d96 0x19e16a83e7012a 0x378a030c0d900c1 0x199436c83f306c2)) (q (w 0x11ec213865b0dc2 0x42cc23f842508ee 0xb5423c834b00c2 0x18608881170236) (w 0x19946f180711a5d 0x196c370833d02ee 0x79c47590af09ca 0x45c03380610016))) (q (q (w 0x3400b802905aa 0x1bf4009400d8342 0x45c088864d0ff2 0x1852030c153002e) (w 0x226c0f78bad1016 0x227406c83a906ca 0x196c3708897102e 0x227c08d81170222)) (q (w 0x3b40068061035e 0x225a006c02905aa 0x226c0f784c9158a 0x13bc44a8817067a) (w 0x36420180c70696 0x22740f4839f2102 0x196c37080cf0526 0x3401481af113e)))) (q (q (q (w 0x19e10f801280c3 0x1b8414983190c9a 0x5c16a8061116e 0x122030c00d02a6) (w 0x199432f8227005e 0xe7c1a5833d09ca 0x196c37081e90632 0x3401481a105aa)) (q (w 0x20c77f402f80c2 0x420404684d50a36 0x1394475809316da 0x355c041883080e3) (w 0x1b2c36682270aee 0x18ac1898d8b0416 0x1d603884e504d6 0xd2c131866d1285))) (q (q (w 0x1c403a83e72102 0x34030802f11d6 0x22da006c1a10052 0x30f2014c8cf034a) (w 0xa43708293175a 0x5c00681170406 0x39443328b88805f 0x18632d868b0236)) (q (w 0xc641cf8665044d 0x196c370807185aa 0x18ec13483e480eb 0x1b8432d82d50dde) (w 0x1f401381e28113 0x19440c98189031e 0x36dc1f282412102 0x1fe40f686650112)))))) (q (q (q (q (q (w 0x222403080750222 0xb5434588a10352 0xbc10181a107e2 0x3401486e10cb6) (w 0x9c6184061802e 0x4204328828d00fa 0xb540f683e50482 0x89a013c8bb07e2)) (q (w 0x1d616a8319073e 0x9e370865b004d 0x30b2044c63b1fa9 0x1b8432d8075004e) (w 0x1c2013c0890cca 0x69482780270236 0xa432d86e100c2 0x6840068203005e))) (q (q (w 0x5c014400d802e 0x22da013c00d0546 0x5e00682a3002e 0xdfc04681eb00a1) (w 0x1440248942805f 0x146c0418d570696 0xc746c58235005e 0x5fa017c4e505aa)) (q (w 0x2db466b818b046a 0x42041a58081057a 0x932024c4e507ce 0x2db45fb80831aae) (w 0xdfc049802f0a36 0x139402889432166 0x20c28d402f8092 0xd2c1e380951a86)))) (q (q (q (w 0x3cf4178405189ca 0x146c6c580972166 0x18627285b3046a 0xbc0a280c702f9) (w 0x227c024805100c2 0x9c00682a30342 0xa8c4758017035e 0x5c0d98957001a)) (q (w 0x3a42006c00d0546 0x19bc25b40178392 0xbe0198942804f 0x35a430985cf1659) (w 0x1d5426b85c91fc6 0x20c2024c6290362 0x17ec73640518066 0x1c637380b680c3))) (q (q (w 0x373a03ac7610fe1 0x3edc3f840898396 0x2de06d8f6e8157 0x742067c6e501f1) (w 0x151424c40f989c6 0xfe0e3803e82ef 0x1fc20bccb950fe1 0xb5418f417d939a)) (q (w 0x62627e87f682ff 0x30920c5c3ad19b9 0x1b943a2419383d2 0x2e00582f0834b) (w 0x2eaa0e8c6691ac1 0x19ac54941e38d2e 0x7a67d98da883cf 0x1f3a101c9df0fe1))))) (q (q (q (q (w 0x372c3f8420b86f6 0x87637b8ada8437 0x2b4210fc1c51f51 0x1bdc416887709d2) (w 0xacc00942238fe2 0x90615a8012844f 0x4a124c2b70025 0x7e400941fb83f6)) (q (w 0x9ce153801283f3 0x4a145c2bf0025 0xcbc00942938cc2 0xa9e19380128547) (w 0x4a159c2fb0025 0xaac00942b58586 0xaa615480128557 0x4a036c06d0025))) (q (q (w 0x1a4009406b80d6 0x18e031801280d3 0x4a0ffc1ff0025 0x2ec00942b7865a) (w 0x8be11780128177 0x4a11bc2370025 0x864009422d845a 0x88611080128433)) (q (w 0x4a0fec1fd0025 0xcec00942318462 0x4e11c8012857b 0xd0a001c0ef0005) (w 0x2641ee423986f6 0xb5417f86b8857f 0x1140218fd88587 0x10e4bc89f5085e)))) (q (q (q (w 0x2ee216fc37b16c5 0x29ec189840d0432 0xc04153811b07ae 0xbe6153841485e3) (w 0x35d45f642fb8582 0x74c61842ff835e 0xbaa180c07b056a 0x2ca187c125003a)) (q (w 0xc7603e824100d2 0xcda18fc067005d 0xa479b4325856a 0x1582193c37b116e) (w 0x143be814308c6 0x3882002c0b5007a 0x1f5c4fa87731ae2 0x50c1a883f90faa))) (q (q (w 0x12b424587a70efa 0x162430686130ace 0x95401e8f5e865b 0xffc094835104f6) (w 0x1bc3ed877907f2 0x2d42c4832d105e 0x9564a08961126a 0x8f430584d100f1)) (q (w 0x124449680051a3e 0x1edc52d8e21158e 0x1d1c3a689810ec6 0x1dc4094803d0ed6) (w 0x1605a8f1b10c6 0x1dac0af89db1301 0x1dc4094803d000a 0x27fa002c0b510c6))))))) (q (q (q (q (q (q (w 0x7c00d82e50d8e 0x27b4548401b803a 0x140ad87871272 0x218c3b881290036) (w 0x10142ea8736800b 0x27b455b88bf0506 0x1e1c4c489b71272 0x77a00dc3c90f06)) (q (w 0x7e1c189391bbe 0x117468f86990e6d 0x257a11ece210922 0x2adc108827b9b86) (w 0x220411e88090f8a 0x38341e4874d003e 0x296c11e401f8ea6 0xb963d887b7136e))) (q (q (w 0xf24172801f05d5 0x7e3a687531c1a 0x1f144fa88870479 0x17c44e423d8f7a) (w 0x24cc472818116f6 0x2adc108801f0cb6 0xb241bc8369047a 0xdc41c1879f0792)) (q (w 0xa0c39b401f8252 0x1ffc3e289b7156e 0x11bc2b3845d1012 0x7c0ac814308e2) (w 0x1e7c1e4877b0036 0x182a00dc3710706 0x1d9468f80790142 0x7c2458612803f)))) (q (q (q (w 0x27d43c5882502b2 0x1afc1aa85031012 0x1dec1c181290036 0xa0c68f87368037) (w 0x2adc0ef84350d7e 0x26dc1758e21158e 0x1dbc52289f51312 0x1e341e4801b0ee2)) (q (w 0xb2458382f30f3e 0xe0c1b880ef01e6 0x7e2b481428037 0x1e638183a511f1) (w 0xb241368a4b1af9 0x69c00d80048143 0x26dc4178cbc800b 0x1de41c18edb0d7e))) (q (q (w 0x26345a884350ede 0x1470a81231992 0x6e0d382c90142 0x3cca0acc2b3081d) (w 0x60630986110baa 0x9320efc6951395 0xba11ec2490556 0x1ac032822f1d6e)) (q (w 0x984121422f856e 0x13b400f87170efa 0x2ea40ad815f0d7e 0xef429589650702) (w 0x3a944b383070782 0x273c4b088eb1b2e 0x2eec3b78989131e 0x27d45cd8955148a))))) (q (q (q (q (w 0x47c01481230ee2 0x150c74c401f919e 0x2be15680ae8487 0xba130c06b1e91) (w 0x304017428380ca 0x39e03280e6855b 0xb96033811d0625 0x13d46ea84c10c91)) (q (w 0x1b409c43078dda 0x4d409b82ac865b 0xba09bc10f0272 0xb3417542ad818a) (w 0xbe61ec82f8865f 0x3fe08280ff005d 0xc1a082c03312ad 0x17f46424307821e))) (q (q (w 0xcee0ff871a866f 0x24c219ecdad1ba9 0x39a1a1c0650132 0xe047ba40e78132) (w 0x34c0ff82f68693 0xcf627a833c869b 0x4ea1a8c3bb122d 0x864126435580d6)) (q (w 0x21941f182db0626 0x27c416e831e86c3 0x404017436393e6 0xdcc7a9410b8216) (w 0x74624981d086cb 0x2041bfc0631abd 0x2ddc046802f0482 0x1a5c62343838372)))) (q (q (q (w 0x1594177438f878a 0x353432784b08727 0x18a45c887311396 0x12e410443a78dee) (w 0xb0404c8a7c8413 0xf64160840e8753 0x2b0c10c817e875f 0x1564299417f85ce)) (q (w 0x41a42578dea876b 0xb921dbc629008a 0x33221e3c3d9054e 0x168402843d381da) (w 0x368c63b43dd8b62 0xfbe11e86ba87cb 0x14c2109c2131eb5 0x13642e343f38412))) (q (q (w 0x17a46158eb2880b 0x1d0426184078dca 0x17a427a853d0d4e 0x2640ec84168837) (w 0x5ac0d28050882f 0x1364028416b82ee 0x107e58c8f6282ef 0x104c35d83ab0ce5)) (q (w 0x25fc5f180508757 0x14f40e484219792 0x76e0ed8fd28393 0x142210c53d0841) (w 0x7645f18be701d2 0x194035802e81d3 0x109e0fc8338884b 0x2ec033811d0de5)))))) (q (q (q (q (q (w 0x2ec19a8426823b 0x109e7d68472866b 0x14c2215c1f90d21 0x1d043698e891b06) (w 0x213a21bc6e50e7e 0x44a0fbc1f70f1e 0x3e7221cca49075a 0x7dc33f443b856e)) (q (w 0x38c47a3805083ef 0x117604b8050889b 0x117e38384fb0aed 0x10ae1a2842b09c1) (w 0xf92231c1cd151d 0x244402885f30b52 0x22421f2cd6d1c82 0x2c4439c4465839e))) (q (q (w 0x11be2c389f5131e 0xa36188828d0025 0x151408782b714c9 0x11c626f80508623) (w 0x6e404082410165 0xc462f483108483 0x1e5223bc1cb1aa1 0xdcc63d447b821e)) (q (w 0x12063af902288ff 0x1d2a242c1191d05 0xadc183448780be 0x169402843078a82) (w 0x35546b68299091f 0x20c1bf44918dca 0x6e41448051005e 0x18247e8845a8513)))) (q (q (q (w 0x12660418324892f 0x116c0cf800f02a1 0x106a007c609050a 0x108437289450306) (w 0xae400741519b86 0x1b9467a82471d3e 0x32d421b90310e0e 0x1a2c1ec87410d46)) (q (w 0x60e06a802e801f 0x43c18382210625 0x35c72c4285856e 0xcba183c4f50a82) (w 0x224c3c78ea12152 0x16c39e85d51a3e 0x106e1eb82e4865f 0x126e15b810f0261))) (q (q (w 0x6e4756845d0161 0x127e03682b508bb 0x1421acc68b06b1 0xad4756845d09ba) (w 0x126a257cab3095b 0xb74212802f019a 0xadc37682e5062e 0x9cc08d8192819b)) (q (w 0x1b42574193844e 0xb962ad87a0844f 0x12b4118818b138d 0xa2c55982bb1f92) (w 0x864620418b8d16 0xddc8408daa8463 0x1032145c68b049e 0x14204cc1cd0132))))) (q (q (q (q (w 0x6542fd81671bca 0xeb41f3809513c6 0x2acc0dc811b0732 0x17ec57541678d16) (w 0x46c26e809716da 0x1b420cac68b0372 0x20c27184771dba 0x2acc0ca816700a2)) (q (w 0x16f402841678d16 0x59e559819502ce 0x22da143c2871f95 0x4102151c2a3056e) (w 0x118432942bb8596 0x28843bc88450252 0x1cd426788871102 0xddc5c88ea919de))) (q (q (w 0xb2e0d982bb122e 0x417c5f8898b1ad5 0x356c2ea8d1d1e66 0x16142bd81b30596) (w 0x39221d6c3c30592 0x12b21f3c7db0ebe 0x11de02c84618372 0x34742678ea115c5)) (q (w 0x6cc82f8a210f3e 0xb4c707449b86ee 0x2fc43f18ea10eea 0x3ccc3d087f507aa) (w 0x32da169c5850af6 0xeb424d82d30baa 0xb244fe85850af6 0x263407980ef0576)))) (q (q (q (w 0x23a169c1b30786 0x1cd4677888704f2 0x23e1e185d50d32 0x25044b0851705a5) (w 0xf482242d38066 0x20bc4d28a9b0f8a 0x3aa40c08b910966 0x417c5108d1d099e)) (q (w 0xddc1e182bb1f5a 0x1d9c78943ad9ab6 0xb245c88d6b0422 0xaec1bb83ad04f6) (w 0xcc4a089611ab6 0xeb61e1857b0b0a 0x6840da8227113d 0xb4c45b83ad044f))) (q (q (w 0x10e441842d38066 0xb4c4b38d6d1566 0xb4e34580331252 0xc340948477113d) (w 0xf56149895a875b 0x133c0c044399fb2 0x20bc7248a210f4a 0x1ddc3bc8a450fb2)) (q (w 0xefc55983ad0ee2 0x1f520c0c94112c2 0x3ed223bc3f90872 0x184402f882f054a) (w 0x347426787ab15c6 0xddc82f8a210f36 0x25840c082bb08ee 0xcbc23541819282)))))))) (q (q (q (q (q (q (w 0x110c52289f50fd6 0xeb429987710eea 0x16142e586050236 0x9ea197c94112c2) (w 0xf1423b832f0596 0xb4c1f289670302 0x161401989611282 0x1564559868b0af6)) (q (w 0xcc27f8603023e 0xeec0db80cc8303 0xa2c51040cd821e 0x245c3ea85d5148a) (w 0xaec4a0896107f2 0x3aa45c8827a8517 0x417c5108d1d099e 0x25044b0828b06ee))) (q (q (w 0xa2e15d810f0dda 0x370c4af804507a9 0xa841fe87d512f2 0x32240668167113e) (w 0xa2c11d89410e1a 0xb4c1f28967019a 0x1a2c2bd85850066 0x59c2ea8f0c82cf)) (q (w 0x259c066828b0d2e 0xb4c6e1895f07ca 0x1a2c2bd85850066 0x133c34a8ea8819b) (w 0x33445b41678baa 0xcc16981810546 0x6cc11388b6819b 0x33601980cd0303)))) (q (q (q (w 0x1f5c07e877317dd 0x27f41fc8ced059a 0x135c24f889e81fb 0x1db407e4227899a) (w 0x316207ec66702ce 0x1a2c37282991aaa 0xa2e3bc83ac8477 0xf0c2ad8a63110e)) (q (w 0x121c7f042bb8366 0xff46b58c0b2122 0x1f143af8adf1056 0x329441f883d0fb6) (w 0x124c1ea82c90366 0x59c15d8b2d091a 0x25840a9870d12be 0x3a1445b81b31282))) (q (q (w 0x253411d89670786 0x27ea165c579019a 0x23c40e86111f5a 0x2cb42ce85d5099e) (w 0x37e429d408f8786 0x20c426584550402 0xb4e3748ab318ce 0x23c241848d09a6)) (q (w 0x54c38682cb0576 0x6cc27a894112c2 0x22dc2bc823b12ce 0x23e066894d1d0a) (w 0x9ec22381df042d 0x208c41388410fd2 0x133c40d86110fbe 0x2584596859d0baa))))) (q (q (q (q (w 0x65414441df9282 0x2b8a10bcb77056a 0xa2644f820109ae 0x156c2e782bb842e) (w 0x22dc11d89670366 0x256a165c94d1d0a 0x2104414843f0092 0x1fac06d877912f2)) (q (w 0xbc3f787e70fca 0x20c444f84851986 0x2acc5bb821718ce 0x13d44a089610e1a) (w 0x259c3768e85116e 0x336a024c94d0476 0xb4c4af40db84fa 0x120c24684d30092))) (q (q (w 0x23c49482cb03be 0x6cc27a81530e1a 0x8ec4b38e85116e 0xcc2bc80cd129a) (w 0x3e3417e87d88093 0x8b418b408f835a 0x2dcc48b83bb0642 0x33616e89670c5a)) (q (w 0x15e031806700ad 0x233c1bc82930199 0x8841a88caa819b 0x15c01782dd019a) (w 0xa2434284e312ba 0x319c29385250a52 0x23c49481ad0b96 0x8ec4b385171eae)))) (q (q (q (w 0x233c4b0894106f2 0x93410c8eb880af 0x67c12789bf1706 0x18b407e83bb1fe6) (w 0x1bb40d683790a2e 0x257c46789290236 0x250425487af08fa 0x2baa066c68b12c2)) (q (w 0x1a2c15a824903ba 0x116c14980cc833f 0x3364948e9f0c12 0x2b41dd81dd092d) (w 0x38ac22084a101fa 0xde44a0860307e2 0x18244af88cf035a 0x12140258cb90526))) (q (q (w 0x67c06680070de2 0x1bb430185170c12 0x23c4948e9f0236 0x25844a0837907e2) (w 0x233c11d896709ea 0xbc16e8caa8097 0x245c271895d0776 0x370c02540ad8512)) (q (w 0x145c7ab854100ae 0xa140c2843a8097 0x24a202bcd5b1252 0x109402b8ce31ab6) (w 0x13d40d68379018a 0x88434280ac80af 0x3dcc19e85cb18ce 0x38404789290dda)))))) (q (q (q (w 0x31fc02b88b70de2 0x25840258e110a1e 0x13d40d683791282 0x2534467823b12ce) (w 0x233c2c4858d0afe 0x12601980490af2 0x12e4a689b5116d 0x4b48118b1d0759)) (q (w 0x233c4a68929015b 0x161c2c7804b0366 0x1fba066c04912ca 0x32e421484670516) (w 0x6e444f820109ae 0x110c304819d02c2 0x17f41f5811b1d3e 0x6cc4b384f5025a))) (q (q (w 0x12c4a688cf019a 0x25942c3858f12ce 0x12e6e185790092 0x22dc066cf57195d) (w 0xaea070c4f50a2e 0x3840d985cb0bea 0xdec1dd80fc830b 0x3f20cfca170366)) (w 0x3f650b81b306f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150187975286545047489690795712531),(2,11601851317854410268041595779109263598808813723652),(4,139103321989303),(5,7674683292164526555269),(6,100609676443681),(7,9408839394920742002871),(8,1139532216055480455),(9,828759099600830600),(10,1139534415212847257),(11,1148541614803255489),(13,11601851323299759027980819834982659822221411983385),(15,614065410987097338156482240534),(17,1139536065151549495),(18,515044718533180521813973803150),(19,14020088499305101885472),(20,1116978479695929377),(21,139103321989175),(23,9798992004),(25,249),(26,7969880750134456926341),(27,1139541561568764080),(31,123709823770769),(32,1139547059462348957),(33,15385147564058814881845),(34,1603340847884836949),(36,9335020828549473378357),(37,74961333483565589543264309),(38,4612122903329531928605),(40,14631420108),(41,12618689956779578343446),(42,126032730542822310992363525),(43,2765586444310139879202742690178788382598406173),(48,118761685901447),(49,9731907719),(50,10268778631),(51,12282290311),(52,9731907717),(53,10268778629),(54,10268844169),(55,13023815693936053395461),(56,17114554551),(58,4685909891720541683777),(59,626454483118549452913366999048),(60,139102919336093),(68,6789108968389319204997),(69,136904298946775),(70,67102135271651103778979985),(71,2576128492270977033099031494238233),(72,1013427027905290373),(76,7121298999746992775321),(78,549710667369788644338594611334),(80,3726656680787983114245),(82,47834460495901),(83,4685765758938131988509),(85,572010484829167648),(86,42374172930635810749044642910182834201),(87,4462645154196358473610754666889351),(91,8043753310768690602117),(92,136349710737462),(93,12416639028),(94,76472970765273749857050711),(97,84122639949876),(99,86321663205428),(101,117107988783156),(102,66498779337622248556773400),(103,1148544363515281623),(105,84122639835188),(107,117108257234996),(108,86321663090740),(109,4095636594410358448172),(110,7241082702925541322189292259483673),(111,117107988668468),(112,9150575970689754570776),(113,1261043631738003478),(114,869298094457880736),(115,972895729965277319),(116,8302007728899263537305),(117,1026939476591665204),(124,923344037020311688),(126,1416267478405933101036797653977062150865592345),(127,10268893316),(130,1835104),(133,100615582834820),(134,1117010915356762244),(137,140202162356386),(142,118209782014004),(150,140202431127709),(151,1932092074602209302),(155,534855083523314630902953484420),(159,12544394014352481099854),(160,1270064574820999191),(163,12953264180),(168,140202833797333),(170,463926293131075620),(171,15237582622516415488022),(172,869299194305052724),(176,8191210138977971642510),(178,96725429056282854917644313),(179,4685936918815461326880),(181,9408875429215654650009),(182,4612068857383210950668),(187,123709689569484),(188,549486988999696413),(190,436900846740611104),(191,9076667382909312974900),(192,76473708644046093295296545),(193,959350843269857414),(194,5030589769461988682865159525113921),(196,8486502191234995904659),(197,9335020881330528559249),(198,3579082699059235004424),(201,9076766464300205662385),(202,968387731620339857),(205,15237582629110666403887),(207,2129894050673347109272158751001538770665644057),(210,9408875429215923265689),(213,314466089565865017625304031261),(228,123709488275649),(232,4021840619162602684460),(237,8301904129064732852369),(240,1860047126156582982),(241,4686022490508392587311),(242,1139531664957227170),(243,33551455035463848864268334),(244,58337644395335181254402189),(245,103915459944500),(246,846777896961876020),(249,136904298913985),(250,1315079681447600132),(251,7707625171273383245992727798915076),(252,11611185204),(253,11611185285),(254,15369347237),(255,11074052148),(256,136349105725449),(257,4685864854624353656887),(258,1892581),(259,572010484829167671),(260,129756265242800),(261,1878069771338522677),(262,1139534415481471191),(265,841831267048722031688899026983),(266,86321931657268),(267,8043748807167519727761),(268,12282355879),(269,31133418946813200335077414),(270,115464222261430136812830767),(271,544751954929962656136533475464),(272,15503646887),(273,4685909891720541544477),(274,846777896962129972),(275,9150566931600635600977),(276,828760198978109492),(277,614065412278549587094468706369),(279,1107986123915968649),(280,9334921799941246738594),(281,136349240926345),(282,1117016417478754461),(283,1515657),(284,46691668915620048241965111134101348377),(285,9408979024651803615445),(286,12483698850),(288,936843840786145416),(289,1121520017039089871),(292,1450157),(293,38387195238940657437827097),(294,102266259734690),(296,1603336999258169389),(298,337592011425073993232575864170766330421261),(300,9408771827179080302737),(303,6896712543703496560643748416192537),(304,8301994206005149507717),(305,828757449729155124),(306,37782510945682611572744224),(307,63144820480370397701593152072028954656),(308,623979815286658157105034461236),(309,9076653869361651695668),(310,1387164214124494853),(311,846777896961998900),(312,1135037413527748797),(313,12953460911),(317,2031718),(319,37780887443024900887068680),(320,1052364497245899770231578312751),(321,84122438541444),(323,33551602492314600683782188),(324,9150233632238901395481),(326,472950223541218124267720466568),(327,1139531663682060445),(328,21104029996757999467943174895263260718),(329,229),(330,119997989111270446650196038),(331,17114456127),(332,9408979023552426246306),(333,1148539962515521686),(337,12416639000),(339,12953526455),(340,11879702673),(341,1450159),(342,959350843269759108),(344,5172640922157994947488110506950813),(345,12953526324),(346,1450129),(347,12416639129),(348,1148536115432800413),(350,16711622708),(351,9408708769087849996441),(352,1581233),(353,959370087005102132),(360,63145470000283397004500115044417675293),(362,12282388532),(363,9408947487359112798260),(364,106115557187636),(367,38388006873149807222235168),(368,41210449345230767934855319467030880309),(369,69520577224711166858862737),(370,14500127188533453094978),(371,106115557072948),(376,7932969247040316113053),(377,14351864157159685283844),(378,2213847999418753818632),(379,846777896022474804),(380,1148524020133920928),(381,106115624263840),(382,8701468188776658283868982085918745),(383,8194885799888424430850827299790865),(384,1013396237553041541),(385,136349710737540),(386,95042366040471626455577920363799373042387783174586393),(387,968391031631585332),(390,153935990169617),(391,93097618525725993520513029),(392,9408852905717811953817),(393,855785096552431766),(397,2892057),(398,936843840987472005),(399,100616522317956),(401,8191286718313780134033),(402,923325894273106056),(403,614065413200886770986723483670),(405,1135012671898484789),(406,7969822190145161576593),(408,7932969247588528324744),(409,139100905775156),(410,139100503253044),(411,140204712845495),(412,846777897297674292),(413,959367336212602932),(415,9076766458802043297844),(416,3726679202636423757841),(417,65289115391535642741309504),(418,12416393268),(419,9076626847211917049908),(420,38388006841624609830469661),(421,851275997957562420),(422,846777895284154420),(425,140200686059673),(426,7969822190145161560197),(427,15385156547615750807578),(428,16980123801),(429,8301994201055870820505),(432,9408668240540165488790),(433,1148519072331382916),(434,169333179768885),(447,792721505079361671),(449,549709759494841321497824469124),(453,37783433305404295186980889),(455,14093884498193162969135),(456,1148557008100319295),(457,2213847999418284032008),(458,968391031027605556),(459,828760199582089268),(460,1139514621251829917),(461,1139514621251829812),(462,106115556941876),(463,9076626847213594787892),(465,68623971457932995598547970588594946110),(467,4259929638372809800673419578667973449609592876),(468,139101174210713),(469,2832537684056136789855388580817790189064912949),(470,84633957939955636958920729),(471,1148524020469530807),(472,1117010918040322100),(473,118208037281844),(474,614085967522769794792196079766),(475,487343506729533698696953833369639345225794),(476,3210012724991399206937),(483,1148536115432972423),(486,37782510923167361879416857),(487,869299743725289634),(488,140204712501300),(489,5571186955378340659225),(490,2031716),(494,139103322218702),(497,1148522920622260386),(498,9408979006507378294941),(499,1950094376336465952),(503,1071986467646423202),(505,609137834143091622829824270512),(512,1013428127953821748),(513,117108525670452),(514,76170628670472686065541273),(515,77077507516135194125549774),(516,968380035106267314),(517,76169411036720840517574803),(520,564567156693471044645457993780),(523,1013416031648350361),(524,1720444882952609847),(525,968380035106267271),(526,4612122917624860950560),(527,74357424422003927817052366),(528,123709488275616),(529,1126021967331893405),(530,10268852361),(531,2150158270771006118245676865724462),(533,9408623192998012985396),(537,115759333264102050753159255),(539,9408875427566454497470),(540,1878137389760086069),(544,125358017388676),(546,436896997912608790),(549,423386195876323335),(550,1148553160010858686),(552,1010196854899879905402200621122),(553,1648378493358686254),(555,170158797820741757707687475590031625887752),(556,9076838537839242788999),(558,8043717261627418091656),(559,1148541614736203933),(560,119857304707208),(561,65289115531151080688779397),(562,68010047175511386971242548),(567,1878069770600489020),(568,123709689569486),(569,15053020595190753755202),(571,74956537055367604122066976),(572,64382089098034530724585524),(573,9076766462650870865972),(575,1711436584052023349),(576,1950127362490687541),(579,19949084011750378711433225),(580,114860939934234693262360653),(583,1139532216055480524),(584,9408979010357816893602),(586,1207024624592855044),(588,923325895078453384),(590,968374535534575763),(593,9408979024651333779644),(594,8523395679932774629508),(595,9335043405928150999180),(598,981872690234269832),(602,63473212974266446591045718230008610878),(606,9408708773485896532020),(607,9408978994413287260212),(608,9076770979996205965462),(610,1148536114828992564),(621,314474552710833743065242067006),(624,9408623198495906701364),(632,153935319080967),(648,5172623587369781959535592501051444),(653,136354543165644),(655,1540300897656692758),(661,1148557007630123060),(663,968358592548855860),(665,999917878962077846),(668,1387144422915194909),(686,2535563672762512274618839613325341),(687,1139534415682797773),(689,20937876489859058136802284616439480328),(693,3579091727149680435208),(699,1126023616599310493),(716,2211045119104011747347490360803356),(717,959351393092788276),(721,2064508),(725,990910129816936500),(736,140203236532443),(737,65289927187891973176582196),(740,1585320401456799761),(749,123709957972125),(750,226501543010326),(751,311992929939422362203222278210),(752,9076811514592278274198),(753,534854176828846334940351094837),(767,1112492474402897972),(772,15436669071),(775,314474552489441279634735104029),(781,1116978476005171285),(787,626473526762809309505466318900),(790,15436906723),(796,140204377366732),(798,140201625485474),(799,9408979010358152020020),(800,1139527816062410804),(801,1139527816666431645),(808,475426708082676179631124676660),(814,31133049881308641494245398),(817,1148554259522642124),(819,107),(822,846777895552704564),(825,1144045712428351662),(827,5679337159514505195038021806923794),(836,1112492474402766900),(837,163),(838,1753174),(839,9334975841486903722141),(845,1860078462237917271),(846,9334881253798960111668),(848,9408947485158948487325),(851,9076811516241478590662),(852,3800277004653611393031),(853,1013416031379800116),(856,17115798362060730315556572930930638873),(858,68008866462291280396353588),(859,74357129233564151250878647),(864,614056042955797040141665804313),(868,959370087072161844),(874,1585320401457127441),(877,4624924244112600370573806167687221),(881,9298276022415903858738),(885,3910970979345934680080),(887,959348643239198744),(889,7932928714642998607924),(892,9335020892328060756020),(893,15237573608719084118071),(895,65289853400911828973822004),(910,8486470664936548933766),(911,1116971878934913049),(925,8117540287063797243956),(928,140203706269886),(929,108313439240333),(932,17114456257),(934,1787965337157812228),(935,563000536660934709),(936,1751958533056086060),(937,1823994134176776196),(938,153933574250513),(940,1878069770264739893),(942,4612100396326377136164),(943,3547445),(948,4686035998005518549021),(949,25994340335139282386731012),(953,3449113),(955,3514649),(956,3547417),(959,3318043),(960,3350811),(962,2629917),(964,3514653),(965,3547421),(969,32040297616812779986280454),(974,14352044320389790793794),(975,1783483730447679532),(977,1819512527466643500),(978,1842030525603495980),(983,14942340130748496445506),(985,29319919505397767626555414),(988,6247244631740855199448113017634822),(989,9334921796641302511769),(991,38386973832963681350492182),(992,7859020123015071555636),(994,3547447),(996,4612122919273859915805),(1000,1139534415213011132),(1005,3547457),(1013,3481929),(1014,197367706468360),(1016,8322211925),(1017,2150175605558518093897895155974188),(1018,14610298737421724516418),(1022,77077507502623843809411206),(1024,9408979010358152020125),(1027,1139516820342235293),(1031,11437553318590417379366),(1040,139102919524565),(1045,3514721),(1048,136354073264332),(1049,1013431976714281105),(1051,614076596539639133972722679824),(1052,3121509),(1053,3481957),(1056,3383655),(1059,3481959),(1066,7261414630130764430353781572075586),(1067,1022576859608056048777880059908),(1068,38388006882169101574660118),(1070,14905446628856175190060),(1071,140204712886445),(1072,1860053722890649650),(1075,4516380041379105864276142906638129327247818784),(1076,2576128492272046993798201755557932),(1077,3210003715043231006745),(1078,1139532766214004893),(1080,34897276695313963834733950632306899248481648869408),(1089,1909596069181636702),(1093,609137833626438655983547187375),(1094,1148541614803321039),(1105,1878069770600226845),(1107,119996218070701037062397975),(1108,12415664152),(1116,64382863906313925882445969),(1131,14647975838708622688281),(1133,7969822202790015082632),(1139,1720444884026351671),(1155,1585320400316006429),(1159,936844940499099784),(1167,463926292795531286),(1168,1148557009845133495),(1169,1585320401322909713),(1170,1013427027301343385),(1173,631405037375556232685008658455),(1180,3449173),(1181,154487558414404),(1182,3394583752916427022344),(1185,136349240836228),(1192,1585320400853245984),(1193,7121289990349184696495),(1204,1540287703718486098),(1209,1720444885033271358),(1211,9150598491437006422173),(1212,3416421),(1213,3468379737510031597590),(1214,28412966809682178847457288),(1215,1013430327178862752),(1216,169328817659957),(1218,3383639),(1219,238048294379570),(1220,3383607),(1222,2287643992258695602198),(1223,3416445),(1224,123709488275639),(1225,1589839396126687324),(1226,37783433354953239219109920),(1227,37783433323428041827393568),(1228,3579082725450399875080),(1230,140203706269907),(1231,1878047778421571637),(1232,126039851738173837559758901),(1233,423386195876323347),(1235,38388006882169101775986713),(1236,28412966764657727915630614),(1237,515045625780947561594479673489),(1239,5131999333438996736523977849225361),(1242,140202162692249),(1243,3383679),(1246,1387154319325175837),(1248,12416393280),(1249,869291495843684413),(1251,106115691282594),(1252,4612235510914549817373),(1256,2892061),(1257,140204712886460),(1259,1148541612387131545),(1260,136350247157824),(1262,37783433354935644885319712),(1265,67103315912816914985099409),(1266,3137889),(1267,1724931989905735712),(1271,68010194893611054185111712),(1272,1148519072331514006),(1273,1148519072331612310),(1274,3416405),(1276,29319919527919614859722784),(1277,1589806406750928928),(1280,9076811512942943682710),(1282,8080633258976881049740),(1285,3579082728199984545824),(1287,1139529467276009619),(1290,8191061518541202309262),(1291,38388006895667805359087641),(1294,123709488152729),(1295,139104060145843),(1296,262470492037476332793191841836),(1304,1148524020201029785),(1310,9150598491436335333533),(1314,3416373),(1316,139101979771037),(1317,2793781),(1319,140200551743650),(1325,3514709),(1327,8301994186211859808392),(1329,1720444883154198590),(1331,9335052421375286984858),(1336,1148541614534819993),(1343,209460992073781),(1344,4612235508163488948274),(1346,8523409190731657134287),(1347,1391681012522254396),(1348,14020097521897922011165),(1350,38388006873149807692054560),(1356,3579091732649654616072),(1359,9076766459352336187455),(1363,38388006895683748747452445),(1364,37783433305411993916276796),(1365,37783433305410893599178784),(1366,4686035991410395062301),(1368,9224480048822248685746),(1369,139102919516317),(1370,11806488200064608370720),(1375,1724931989905834064),(1376,3514711),(1377,869298643609600052),(1380,1711437685778513980),(1381,37782916796576829731733536),(1383,29319919527907518889558048),(1386,4612235510912603635741),(1387,37783433305411993916112928),(1388,29319919527919614054105110),(1393,3579091732647238639624),(1394,1108005919353659542),(1395,106115221438621),(1400,9408839379524223475862),(1402,563000536660975669),(1410,139104865665236),(1411,14647012062339038109700),(1414,20771337599841348607198328976205774877),(1418,3800466178930859606048),(1421,3579051200253008551965),(1423,3984951637364395507720),(1429,614066924542502630868444717064),(1431,1878069770600489028),(1435,436899745752096785),(1438,828746454008995975),(1439,8412634140247971733645),(1440,2793753),(1445,12987070831177568067609),(1446,1148548761762848891),(1448,3394583760613008416790),(1453,122414069709917650558271494),(1456,15237402456538739040278),(1457,38388006873149807557795872),(1459,8117526762517664342163),(1460,62870636653085369849487502),(1461,1927609366165815349),(1463,122112871452837652644347933),(1465,9224480046622218576019),(1466,7748434238013413949587),(1467,117110270566547),(1470,172884213794315999365151217887529065201710),(1471,8080633274370245238932),(1472,999917329071923353),(1474,1585320401457348685),(1477,8191075030989150511246),(1478,11806479192864883712025),(1480,314470321470415540720478142508),(1483,15237506057473788264470),(1485,186922815889437),(1489,9334921797192467628192),(1492,1531292598487629853),(1496,228703787843592),(1498,1117010917370028164),(1499,423388948346871830),(1500,869298643609600157),(1501,1387144423049437213),(1503,37783433354946641343717405),(1504,1013431426018943123),(1506,37780887443024900887027720),(1513,463921344993206294),(1515,4685936919365754150934),(1517,1139534415213011077),(1518,140202833838225),(1521,1013428677844263072),(1524,38388006895683748143300637),(1525,7969822190145161576581),(1528,15090697696477651927065),(1529,38388006895683750760792096),(1530,4685909893919564873760),(1535,1585335794821341216),(1538,1535796200598241372),(1541,1396149973036507155),(1542,122105418783589787157012497),(1543,9408852906269715513494),(1545,37783433305411991298613273),(1546,7674638256168252801159),(1553,139104798736572),(1557,9408852906269715611783),(1561,1612345298226176038),(1568,1139516821281816738),(1570,1013428127954239645),(1571,1720444885033402430),(1572,9408947485158747242658),(1576,12987079838376621506589),(1577,12987079838376621940768),(1579,38386973864503724162400288),(1581,1013428677710028960),(1582,176480810434585),(1583,140204712845505),(1587,136354408882380),(1588,62870636594536924620849285),(1589,14094708658021262041135),(1592,1116971876787429401),(1593,3137817),(1595,1148539963052490914),(1598,1711436584052023325),(1599,136353871487108),(1600,1720444884831576111),(1605,59153161081313119090358125309091921969),(1607,1639378441399271473),(1608,959372835784204340),(1610,1396146124343336982),(1611,10367633169960086642720),(1612,14020088501504192159789),(1613,4612140935321771155488),(1615,986407079945412756),(1616,1612345298024915023),(1618,1603340847884836932),(1619,8032705751221024315005588545470493),(1621,968378385771675814),(1622,16711680064),(1624,1117016417277452492),(1625,107606942186589563183054925),(1628,990910129817288852),(1629,68725181423645),(1631,11806488233050628382752),(1636,2213848007115335213078),(1637,7674714826158011121799),(1639,14093884496543492988990),(1641,140204712624301),(1643,932341890627543180),(1647,38387896201692564689485856),(1648,3726656680786439381000),(1650,314473646274561299195126587417),(1652,2398355985746635202568),(1653,1531292599561445461),(1656,1139547059999326365),(1657,9150557956290641444996),(1662,106115624304785),(1664,8412688192243149996164),(1667,2251609936497299083896645445173292),(1672,38388006895682650913603616),(1674,68916815471344631917691028),(1676,66497967581805463070761108),(1678,122408425186410819356295234),(1679,119688342092277903713206338),(1680,38386973864499874327928857),(1681,66498779238544706290983045),(1690,12986944723789791100945),(1691,12987070831177568362525),(1696,8191340761509778399374),(1700,69823657410009289765077124),(1701,38387896273767753061204000),(1702,1720444885033402462),(1705,20937876497285489741964483696322510914),(1706,140204712829133),(1713,38388006751547119590703133),(1714,1603350193599430733),(1715,130307430326404),(1716,108211847827261846859669536),(1718,140204712845519),(1719,3456759802610970293228846808983953707041439748),(1721,7674638256168252850309),(1722,11806479192864682352657),(1725,107605171299158485925003268),(1737,1148541614803247264),(1742,539799287857172058024212349070),(1743,139102986444973),(1756,2924897),(1758,309514329740872988338164072470),(1761,231),(1766,1148539963119689881),(1770,9076770979996407218326),(1773,1139547059999383758),(1775,186923755470933),(1779,38387896215219308503482400),(1780,5132034004222503398238868954660896),(1787,463926292661288996),(1792,14905446628856040898589),(1794,3579078225696647258134),(1795,4612122917624860639254),(1798,14905446626656480772125),(1800,990910679573217413),(1801,11364333889867944992818),(1802,3394583752916427022358),(1803,3579051193653321211926),(1805,12987070831176628543513),(1806,67),(1808,1531277205324726301),(1809,1261061223655587857),(1810,1139547060267884750),(1813,125358352932996),(1814,14315015698960621871108),(1816,140202833731774),(1817,3579082718850914066440),(1818,1139540462862344349),(1822,17114456254),(1823,96717644530288697423372305),(1825,140204713099439),(1828,11807303351597028188192),(1831,27807507699143586353487898),(1833,4685909894469455093782),(1837,37783433305411993446514748),(1838,1720444885033271343),(1841,77078282130749906077515828),(1842,8302034753246813757597),(1843,1148541614534819985),(1849,9076770979996205637767),(1851,1139534415212552337),(1855,115457101809195093984813111),(1856,1747423596542001168),(1859,1387177408264028189),(1863,6936818032816577216652),(1867,9408852908468806017232),(1868,1013430876934693071),(1869,3579082725447983898646),(1872,1787965337627672585),(1873,9076798001594171441305),(1874,11437553318590417354774),(1878,7563957791726800871560),(1880,11806353092076257116189),(1892,8302007711856162185364),(1897,11806479192865823432736),(1900,15053034108739421585474),(1901,2576128490155799620174094440783916),(1906,68916446482411162749247630),(1907,1585336894333091919),(1908,968375087236694163),(1909,9335178522162974015650),(1912,14020088513049064284205),(1914,9408852905718818726041),(1916,1117009815845118086),(1918,76472675441733133644497041),(1921,1603336999258464292),(1922,828762948495523990),(1924,8301827550826086908040),(1925,139103322153113),(1927,9335178526562966872196),(1929,4686022490505305563183),(1933,13023838211936069525533),(1934,1261023840260202504),(1936,8117526774611486359576),(1937,1139531116745236676),(1938,9224227824150620070045),(1940,186923755429973),(1942,1139534415213011092),(1943,139101979811997),(1944,3579051200253008257049),(1945,123314344747336099095494722),(1947,2213857015963857395734),(1949,1117016417478811854),(1951,1612349146651205719),(1953,11400650854581838192669),(1958,1139534415213011140),(1962,139101174472756),(1963,119311306506264),(1964,1116979029519540358),(1968,14093884498192760496175),(1970,1585320401457242144),(1971,4612235513112969232461),(1972,38388006895679900658098201),(1973,4611978784842451255318),(1976,1013430876934693072),(1984,119687567288493311217205314),(1986,11437373172956055117849),(1987,194070581051477),(1992,15385134050510213914643),(1993,999903581619535899),(1995,5679337159514505195038023350485017),(1996,5111724360241326109880549926764700),(2000,8302034749398522790045),(2007,15237582618667923464254),(2008,563003285440045109),(2014,126457663250599),(2016,1860043276791988246),(2017,932349587209011350),(2019,12987079838376689066064),(2023,186923755413586),(2027,14093884496543895789647),(2028,1878056575655444533),(2034,9076838533990616522902),(2035,15089828501747556081668),(2038,38388006895683748143276049),(2040,1950163646374445088),(2041,14905541226988472623148),(2044,479138676634403133196872564140243677446176),(2051,140204712927415),(2054,115465033918169381509677135),(2058,14020088513049668362285),(2062,1589839394113028149),(2065,1387177409069375541),(2070,9408839372927153684625),(2073,855785096552431751),(2076,123709958094993),(2077,1148555360443678927),(2078,7140250064340820585500926894383129),(2079,3726481021159518445573),(2081,1878056576125411410),(2083,1013428677844246721),(2084,4612235516959246426141),(2085,114859316620756203868667949),(2086,1013428677709635731),(2092,17114579119),(2101,88520954478620),(2107,6494042131851214160008),(2112,105015642783906),(2114,9408965512753544028359),(2126,1013431976714690720),(2127,549700692219197857197966205078),(2129,8301904129064732737693),(2137,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26dc4148d7510e1 0x1fbc3f287eb0fb6 0xf1465c842908ce 0x80426b80fd077e) (w 0x6740b081b9113e 0x14ec2218609033e 0x24a4376811b030a 0x257c07081b3142e)) (q (w 0x13d44a089610a2e 0x15e40258dc30dee 0x163c467857d0b16 0x1244b28587129a) (w 0x12e81f8b068093 0xba024c0330091 0x1f42044cb3d0112 0x3f6796842102de))) (q (q (w 0x39240b0c43103ed 0x31741fc416f8fb2 0x67e2408886830b 0x22c02884df1ee1) (w 0x2644494408b8486 0x107c365842283bb 0x311426f84d91062 0x253429e86450bd6)) (q (w 0x77e019804912ae 0x257c2f58e110949 0x14f427a857903be 0xcc0248957129a) (w 0x5444b341df8d16 0x176c84e805083ef 0x227a116c5eb037a 0x90e45b830d1cee)))) (q (q (q (w 0x10bc12189a10ee1 0x255c2bc829312b6 0x9f601981df0092 0x90418e8063005d) (w 0x1a2c0ca89e30312 0xf0c0cf84b48313 0x622142c5910b02 0x6260de85eb09ca)) (q (w 0x263c4cf8fd902dd 0xbd43b88777148a 0x227c10081af061a 0xa14494416f86f6) (w 0x25044b085170312 0x1bdc024895702de 0x22dc0ef827d12ca 0x1420b7cdc30066))) (q (q (w 0x6260de8d930bb6 0x17a42bc81df88be 0xcc4ab816f12ce 0x1b2c2bb416f8092) (w 0x27bc23884fb0bc2 0x17ac50e81090c3e 0x126213ec1cf0a8a 0x9f40b7428580da)) (q (w 0xcc2bc804912ae 0x47c151813682df 0x47c151810f17d6 0x358c0ee894c826f) (w 0x233c02489570b2a 0x142145c03302de 0x8362af820d1d32 0xcc0b780290515))))) (q (q (q (q (w 0x16544a6815112ce 0x17ac467820d12ca 0xcc024895702de 0x40e444f428b8af2) (w 0x253421c8771061a 0x22dc1bc828b0a7a 0x255c0b785eb119e 0xa2e2bc80330092)) (q (w 0xa8e2a285eb0419 0xa8a0ebc1d70659 0xcc4ab828b0af2 0x17ac4ab42bb8092) (w 0x227a165c0330092 0x6840d4861f09ca 0xb2c5c089291ac6 0x255c14585450af2))) (q (q (w 0x25942ca894d0092 0xcc0b788cf0576 0x1442e080ce82df 0xaee74b888d09be) (w 0xa2c2a2816f12ce 0x15e4024803312ae 0x26c403829c8093 0x3cbc03c86af00a2)) (q (w 0x271c0f282af1c6a 0x41da03cc68b1b3e 0xe14510409b8552 0x24d20b7c98106ca) (w 0x254a020c0490082 0x106a139c273054e 0x133c571428b854e 0x33f45108d1d0402)))) (q (q (q (w 0x7c41b483711c1a 0xbf43db82eb05d2 0xb240d3894112c2 0x1ebc5228b6e853b) (w 0x20c478e84a90ee2 0x1c0c342889f0402 0x2584392872919fa 0x271c0f282771282)) (q (w 0x319a13bc68b1b3e 0x254487819d09c6 0x4a444f8059038a 0x1edc07687770eaa) (w 0x9dc1b482e91992 0x7946cf81a7138e 0x24d42bc82c90d16 0x9de024857f0b1a))) (q (q (w 0xc5418982c707a5 0xf3c139821906d2 0x9dc49486ed054e 0x1044678957034e) (w 0x15e40f28d9f116e 0x1a2c0248033126a 0x233c2bc80788083 0x255c020894d0b12)) (q (w 0x1060248033126a 0x5bc3db877711ad 0x1bdc102895f1e26 0x3b6a03cc9611282) (w 0x81679b898d070a 0x9de164903f160e 0xbc4494807912b6 0x181c2ea8d1f0376)))))) (q (q (q (q (q (w 0x25044b08049126a 0x163c467857d0b16 0x133c4f38fd680f3 0x1ddc45382048553) (w 0xaa43fa816f0f6e 0x1fd20b7c6f71e26 0x2c1c093420584ee 0x1064001879f1d42)) (q (w 0x263c4db819b2096 0x209441187790ebe 0x8142678611105e 0xb2437b903f02de) (w 0x1ec034821e8007 0x5be34581bb1a46 0x5145b381e902f5 0x32634581bb0192))) (q (q (w 0x12b44e38c671a81 0x24c031883701f2 0x5bc63f80c9005e 0x256c00181b1113e) (w 0x25044b081bb0526 0x6ec17840038d16 0x227c100856a83d3 0xc0f48928840b)) (q (w 0xb044b28957129a 0x24d42bc82c100f2 0x233c2be858b0092 0x255c4b285870b1e) (w 0x1e637484588007 0x6ec2718083015d 0x10400140af8d16 0x802001c033116e)))) (q (q (q (w 0x233a10fc05901f2 0x1044b2858f0572 0x24d4001896712ae 0xe34580330092) (w 0x24a2020c68b0571 0x2532004c02b0012 0x259446785950392 0x12449a80030012)) (q (w 0x1a2c15390a28393 0x10bc0218bb084ef 0x2534149895b04f6 0x20cc21084cd0402) (w 0x15e40e481d51cca 0xc0048965116e 0xc2f58049126a 0x10c2a1808a8087))) (q (q (w 0xab2001c5790006 0x3d5c7908e1101ce 0x47c28b894d09ea 0x22e035810c8087) (w 0x15e41d4861b0085 0x12449a800312ca 0x13d4066404392ae 0x161c2c7894d119e)) (q (w 0x15e428b89570086 0x2532021c003023e 0x25940ec85950842 0x12449a8003002a) (w 0x151407440cd8086 0x24d402180cd119e 0xe01980030092 0x6c00284eb16a1))))) (q (q (q (q (w 0x7a2002c1a70142 0x6e15386ed0326 0x5bc63f80c9005d 0x314414e83d48087) (w 0x1de41e484d3105e 0x69c091898d1d36 0x3e4c0ad4049919e 0x2d6c44f8e0d038a)) (q (w 0x1de43c582810eaa 0x25044b0882f1052 0x26ba050c2c90d52 0x135c44f8cfd038a) (w 0x22143e180a10c26 0x25040d3896105fa 0x1a1470940a18d16 0x3262fd8c671bb6))) (q (q (w 0x12407680ef0141 0x31046114049919e 0x3b46ed82090a76 0x271c4c681e50d0e) (w 0x32402483bb07b6 0x258400182fd0f6e 0xb240d382c11282 0x12634584f5119e)) (q (w 0x25844a0800507a9 0x1244a685170006 0x317c4b34005919e 0x7141004005800a) (w 0x17f41ef813d0332 0x1ddc3c4812902b6 0x33244b387b701da 0x25941c387691d0e)))) (q (q (q (w 0x233c0d38003000a 0x8c420740058592 0x46c1eb80498626 0x122050c68b054e) (w 0x282024c68b054e 0x38b40af40a18582 0x1e2c26984d70f3a 0x21e455585cf0baa)) (q (w 0xe1c54486f717d2 0x259c2fe800e8193 0x25044b080030192 0xbc1268019049e) (w 0x1b5c16e82db0432 0xa2c1eb84090626 0x69c34582a70236 0x1449480a112ca))) (q (q (w 0x22dc467895712be 0x8241da40059b86 0x6c44c6868701da 0x20c444f83bb138e) (w 0x2acc633818b0826 0x255c45b86430376 0x1479783a50582 0x19c18c400f8d16)) (q (w 0x7ec5da802f0143 0x58c50f8275093a 0x367c343817102e6 0xa9c5d1840f079e) (w 0xe9400789290dda 0x3e34580050582 0x2632066ca871301 0x142025c2c90096))))))) (q (q (q (q (q (q (w 0x10c073c5b90b4e 0x227c0408cd706fe 0xa4c4ad804b0362 0x6ec16089571282) (w 0x2c1c0378bfe8087 0x1e7c62b898d1a3a 0x3341b983850f46 0x63c41b404b8dee)) (q (w 0x319c679853300d2 0x1a2c44f89c70376 0x20411b80f88103 0x12c0d8889f05c6) (w 0x271c021894d0ab2 0x250457384130776 0x1e7c1b481bb0582 0xdcc4af8f13070a))) (q (q (w 0xae44b386f7019a 0xc45b8957000a 0x1a2c4b0800f12ca 0x227c100818c801f) (w 0x3e6e1800e8087 0x12e1b983850f3d 0x14007801b1251 0x2e3412b885c800b)) (q (w 0x1f543b886c116b6 0x228c06680f301de 0x12444b28327009a 0xc04789670bfa) (w 0xde40d9894112c2 0x1a2c45b88cf126a 0x35b46ed823a801f 0x56c12a815e8037)))) (q (q (q (w 0x7c5dd87b70f12 0x6cc001800f129a 0x22dc467893506f2 0x18344838868801f) (w 0x1f6441781651d62 0x1dc43bb8779148a 0x393a00fc3790366 0x1743b582cd016a)) (q (w 0x7c0718129007a 0x124200fc3790366 0x20bc4b2860d0b96 0xc3b887791146) (w 0x1e245b540818d16 0x2d4248815b12ca 0xc28b876b0bfa 0xf402e868b1282))) (q (q (w 0x259c04080e30252 0x25840018517003e 0x24d41bc81b31282 0x259c2e58390807b) (w 0x145c00f860d08ee 0x6cc4a089610006 0x3ec44b283791e36 0x233c007803d129a)) (q (w 0x255c45b8005126a 0x9e42698426801f 0xfe455a86131dce 0x1f64417880f14c6) (w 0x1ddc3bc8989136e 0x7e1e181b30ede 0x259401ecab30759 0x2584001801f05be))))) (q (q (q (q (w 0x8ea040c1b31282 0x4b41d6408f8b76 0x2d61bd87590ee2 0x20bc30682670c25) (w 0x1ddc3bc898f0fb2 0x2d44b240e98ee2 0xc0408967011e 0x2064ab89350366)) (q (w 0x2584001801f0079 0x3ec44b281b31282 0x292427182b0803f 0x1c0455988310d0a) (w 0x7c4b386e51ada 0x25347d8804312ca 0x24d40d980030102 0x85a00fc68b12ae))) (q (q (w 0x17543f9403d9566 0xf141df83e70b9e 0x2a3443c8ad71556 0x25941bd8ac90dee) (w 0x25840018043007a 0x255c49a81b31282 0x278a01ec01f1252 0x184c2e584cd0482)) (q (w 0x4a441280590c1a 0x3a41bd80430eb2 0x1a2c00189410366 0xf44b383e512ca) (w 0x7c4948957126a 0x10a4253403d8d16 0x20c402c8083127a 0x6e40ca84ad19e2)))) (q (q (q (w 0x10c4b2811b15ca 0xf44a685591f62 0x255c49a81b30006 0x3c00f89290dda) (w 0x1ada002c8b7000a 0x932007c6ed0bd6 0x1a2c4e3401f8d16 0x10e3458398807b)) (q (w 0x2b0a040c68b0695 0x1a2c5dc40838d16 0x2d634583e2811f 0x3122074c68b0735) (w 0x1a2c29540f98d16 0x5c6345847882c7 0x12fa0b9c68b0979 0x1a2c6a4418b8d16))) (q (q (w 0x63e3458eea831b 0x1a820c9c68b0c4d 0x1a2c31f41958d16 0x7a634583ce8393) (w 0x1382104c68b2101 0x1a2c84f42178d16 0x8de34587ba8463 0xa3a11dc68b0d1d)) (q (w 0x1a2c046424d8d16 0x79634581e4811b 0x190a12ac68b1df9 0x1a2c25242678d16) (w 0xa063458a4e84f3 0x31da145c68b0531 0x1a2c573428f8d16 0x44e34581128533)))))) (q (q (q (q (q (w 0xd6a14ec68b0d55 0x1a2c40042ad8d16 0xac6345863c855f 0x10aa15cc68b0705) (w 0x1a2c15f42cb8d16 0xa36345828c857f 0xfba11ec68b0479 0x1a2c0bf42d38d16)) (q (w 0xb6e345836082ff 0x1bdc4b381510dc5 0xc4678387019a 0x1449a800912ca) (w 0x1d3402542df8592 0x66c60584f104da 0x1ffc3e287790ebe 0xb2421785091012))) (q (q (w 0x25841ea86f70e9e 0x12e1dd894d1282 0x104c025804112cd 0x10844a6874f06d2) (w 0x259400182df03aa 0x24d416080050012 0xb1c2044041916e 0x1c5443c875f05d2)) (q (w 0x25941c380030dee 0xa9c00289350012 0x1044948277119e 0x377a025c005126a) (w 0x3b44ad81211682 0x5443fe894d0526 0x17a46e183c707b2 0x8040d1804b12ce)))) (q (q (q (w 0x9dc46781db113e 0xc0208929054e 0x24d41608005116e 0x2f6c36d8a008083) (w 0x144a684f50a7a 0x54657a894c8097 0xa40028d6303b9 0x140fb8041119e)) (q (w 0x16b43658f0e8337 0x25340258bdb1e9a 0x1254652404b800a 0x3a846e1876512be) (w 0x17c29c815f059a 0x1d7c3c5883b00ba 0x10bc4048805127a 0xde445b89411bbe))) (q (q (w 0x12c0cd896483ab 0xa4c4ad81d5129a 0x10400188cf0052 0x10bc49d82428097) (w 0x1400180fd129a 0x408c49440fd8082 0x2b2443c875f1322 0x14f42d782bb12ce)) (q (w 0x1041bd80050006 0x256c07e896502a2 0x104001804b0526 0x1060628424800b) (w 0x12e00283591269 0x25941c38a7f1511 0x24a44ab88cf0096 0x3f66ef83d48097))))) (q (q (q (q (w 0x24d400289c106a5 0x259a025c04b12ce 0xb0420a419b936a 0x1419483d70382) (w 0x2602025c9350096 0x233c1c389291e86 0x1bdc0ec8421129a 0x544b2816b12ce)) (q (w 0x5ae49a80050096 0x142a28329001d 0x411c5728f98801f 0x542a285eb0212) (w 0x3c0b586e903b2 0x24d402581d90842 0x6b4053400f800a 0x233c00d8967002b))) (q (q (w 0x146b1819a8097 0x12c4b240a7835a 0x3f2025c8cf014e 0xc5dd87b714b6) (w 0x233c007804b129a 0x142d682a28097 0x2b242408878814f 0x25940fb80fd86f2)) (q (w 0x29e4678003014e 0xa8c71281c317c5 0x756002816b8a8a 0x139c283842f07a9) (w 0x259c2f48405080e 0x296c0ea896501fa 0x29c4a68bbb0f6e 0x151400788cf0006)))) (q (q (q (w 0x12e002804b12ae 0x444b380571e41 0x13d4467800f0036 0x145c002811f1eae) (w 0x6fc6ce4011800e 0x2b941dd889f1956 0x6b43078aa709ae 0x13c739800f119e)) (q (w 0x444b285cb1baa 0x145c08f8f570982 0x2e04376810f09ea 0x12c49480050e3a) (w 0x464ab80050336 0x20942698ff91949 0x27d45058b151076 0x377c21781f1100a))) (q (q (w 0x1c34149895b02aa 0x259c4a6895f1282 0x96c01080c88037 0x6c4b2816d0eba) (w 0xde44a0896112ce 0x24a419b894d035a 0x3c4ab80030096 0x2592010c8cf0022)) (q (w 0x444a680211976 0x140b58011919e 0x70c2f1809c8043 0x1e2c0ad813d0bd6) (w 0xde40018ac910f2 0x227c0d480050a8a 0x10147de404f919e 0x259c2f48ef50622)))))))) (q (q (q (q (q (q (q (w 0x844b28991009e 0x43c00782b703ae 0x442a2804b1252 0x2852007cdc3000a) (w 0x13f40a2853b0c12 0x2dd421240118212 0x1b3c36681090662 0x258409f8f588043)) (q (w 0x4d406084248097 0x1094231404f8272 0x15e0278103021a 0x3bc45c8867b07a9) (w 0x311c531847f0e22 0x1ffc52d89b710ee 0x3b9a053c6f71282 0x25ca060cfd713ca))) (q (q (w 0x227c2e584d7157e 0x84212806d0022 0x2534053804b0662 0x259437b80c10a82) (w 0x257c002800f0752 0x135c72d40a78006 0x1b4008889f0b96 0x12c1988021084a)) (q (w 0xda438a88751272 0x73405383bb081a 0x3042a0894d0582 0x3c1d489650dee) (w 0x46001895f000a 0x1400781cd00ad 0x4415f89668043 0x47c45482c10042)))) (q (q (q (w 0x4649a800f000a 0xf0c40781670425 0xc0c0801a8043 0x1400785410022) (w 0x6c7d889648037 0x142a0894d0022 0x12e57a89648037 0x19463381450139)) (q (w 0x4cc2dc82e1084a 0x6dc08480e1026e 0x3c002811f01a2 0x27d4010405787e2) (w 0x184c41788250f8a 0x25940c08ab3044e 0x6dc09b89291f62 0x25840018057129a))) (q (q (w 0x259c00d800f000a 0x20c200dc01112be 0x35b45598e430476 0x2bc44a6804b0dca) (w 0x6dc08485fd136a 0x4400780050006 0x3d62001c9570036 0x42411a813300c2)) (q (w 0x3c0e7854504fa 0x2e2c2124011800a 0x17ac50e80110c12 0xc00781cf0212) (w 0xe0198dc3000a 0x227c10081a30241 0x227c0d88204800b 0x4611c8122801f))))) (q (q (q (q (w 0x6e7c08ea108ad 0x863b786c71f81 0x12e001897b12a9 0x259c3a48d551061) (w 0x20840d3804b0ba6 0x99c4ab8557119e 0x22dc00189550012 0x3e446b7404b926a)) (q (w 0x1064825830f0c8e 0x263c37b82c90612 0xb943e640579a9a 0xd9402c83cb095a) (w 0x3f5c44f8057024a 0x12242e48f6112e6 0x263c41188850376 0x233c3e287790ebe))) (q (q (w 0x205440689851582 0x25042e980531826 0x1bdc45b893512c2 0x257c224804b12ca) (w 0xeaa02bc00312aa 0xeec2bc84e5007e 0xee406686790402 0x233c1c3904904fe)) (q (w 0xb244b289670dee 0xc4aa88b70582 0x2d844e1898080c3 0x4943b8876f148a) (w 0x11d426c8a3c813b 0x1124100809c814f 0xc4aa88b70582 0x27610f809c8183)))) (q (q (q (w 0x16bc06084e5147a 0x112445b82c100c2 0x186001895512be 0x804002802104fd) (w 0x76a010c00312aa 0x22dc01082c5054e 0x30413b88ce8183 0x255c4ec80611252)) (q (w 0x12c4b2893500ae 0xc4aa895f0892 0x3cec5ee405792ce 0x8443581a712ae) (w 0x22dc0018955070e 0x4b404e88308043 0xb0401088cf0376 0xc4aa8449116e))) (q (q (w 0x2e5c43740218e92 0x1cfc34986f50e2a 0x1b9c56c85cb0e82 0x11240d3858f070e) (w 0x22dc1ef800312aa 0x3cec26f801680c3 0x2bc38f40178e92 0x2dc2e5894312fa)) (q (w 0x2ddc0738195043e 0x255c2ab8061119e 0x1b9c0388831002e 0x15c3a480211252) (w 0x257c224804b12ca 0x22dc001893512aa 0x388c18d85c8802f 0x5e6e180168043)))))) (q (q (q (q (q (w 0x3e144c082c11385 0xf343e187b713b2 0x22dc49a8929025e 0x12e00189550fe2) (w 0x1fc42c38bd304f5 0xbea02bc00312aa 0xf5c02b806193b2 0x24d400b894d0096)) (q (w 0x1261608048802f 0x12e0dd808f0819 0xb1c44f82011789 0x259c17c892b038a) (w 0xe1c2c781a71a22 0x1244b2804b119e 0xb0415383130432 0x3dc49483d701da))) (q (q (w 0x255449a88b7002e 0x24a41eb80610006 0x255445b801701ee 0x25a200bc9350006) (w 0x1dbc5228985137a 0x3fcc7d740498ee2 0x329c417882307ce 0x1240948b5b1d42)) (q (w 0x3c407a81b30ba6 0x24844b340498cba 0x25844a08b050092 0x5c32e80f71252) (w 0x1260018955116e 0x3a845a58bff1f01 0x8e44518129104a 0x1974078804912ca)))) (q (q (q (w 0xc4aa89611282 0x12645b80170366 0x2cc7568b3f1e45 0x6e4266823308ba) (w 0x256c314800f0d62 0x255422489410526 0x3c9202bcb05141e 0x8f4021870507c2)) (q (w 0x174c49480570556 0x10e0d989550496 0x15e6aa8639055d 0x2c142dd804312ce) (w 0x8e4094404392ca 0x11cc4d48fe700ba 0x174c68882a90b16 0x1861bd81b30dee))) (q (q (w 0x107403080ad12cd 0xc4aa81b30892 0x3ec44a6894112c2 0x12446788b7002e) (w 0x6cc008407192be 0x16423082008023 0x25844a08010811f 0xc2ab804312aa)) (q (w 0x255c02488cf002e 0x1a8c5a64011916e 0x162c26988311556 0x25042e5801b0906) (w 0x6cc001895512c2 0x3ec44a6812d06f6 0x12446788b7002e 0x27611984608037))))) (q (q (q (q (w 0x44078801b001e 0x4b4038892916ee 0x253420e806112ce 0x12446780431f62) (w 0x6cc2ab89611282 0x112445b801712ae 0x370c001895512be 0x1d4c0a18054801f)) (q (w 0x3fcc2eb83bf0efe 0x1f64803816512ce 0x1dc43bb8929148a 0x33a407b80f501e2) (w 0x25041bc865d0eaa 0x25546e1895f12c2 0x40e444f81af0402 0xc58285ad0b96))) (q (q (w 0x4600b88b7001e 0x233c43685db12ed 0xc58285ad0022 0x464b285cb001e) (w 0x29144c289bd0a39 0x146a00dc7710ede 0x40e44878673006e 0x71c272803f056a)) (q (w 0x1d54094889f00b2 0x3dc49490070036 0x5c46780290cba 0x3c58285ad116e) (w 0x25946e1895f0892 0x6e008800312aa 0xde28d886d1061 0x3cfc4b388471105)))) (q (q (q (w 0x1bd4349895b1aaa 0x137c39086bb0526 0x29c15580370d0a 0x2c142d6801b049a) (w 0x25946e1895f001e 0x46008800312aa 0x2b2410e81651619 0x263c1bd85d70bb2)) (q (w 0x1ddc3ec876f136e 0x6e3b88a4506ca 0x1a4c1498f3f12b5 0x370c1f5895f0e82) (w 0x1dbc420801b12ce 0x24a42e589611282 0xa44aa88cf10d6 0x441bd88b70006))) (q (q (w 0x1e240af401b802e 0x17643fa859716d6 0x113201bc37b0bae 0xa3c37383eb010a) (w 0x2cc039803712ce 0x71c27282b51d42 0x4a444f80f100b2 0x250400d87550246)) (q (w 0x24a42e5800f12c2 0xa44aa88cf10d6 0x441bd88b70006 0x4b40c4401b802e) (w 0x21ac49440378b5e 0xdec45b800312aa 0x1e9201fc0170022 0x10e1ff8ed904ae))))))) (q (q (q (q (q (q (w 0x10a024c129116d 0x2b243898cbf043a 0x1ddc4c789b70fb2 0x176402487710ede) (w 0x25544b089410dee 0x5c008837b0006 0xfac2ed844c8087 0x42cc11840498dce)) (q (w 0x139402ac241121e 0x10c02c82010602 0x22dc01f804912ce 0x3c00d81bd0b96) (w 0xdec1e183b88087 0x97410e87a480c3 0x26dc3ec83651db2 0x1ddc52287590416))) (q (q (w 0x4941c987710ede 0x155430f407186f6 0x8cc04b82b91782 0x2341208b69063a) (w 0x24a403880ed014f 0x25844a085d900c2 0x172c008800312aa 0x3c272801b037a)) (q (w 0x10c0d7889f056a 0x1552038c017116e 0x6f473380ad9f42 0xc0402a40af89ca) (w 0x1c403080591252 0x227c27280af12ce 0x25540de8043035e 0x3c00b88b70006)))) (q (q (q (w 0x6e00d85cb0022 0x1c4a021c0ad0c49 0x15637b8ac90b32 0x1240578c71007d) (w 0x26f44b4827a807f 0x1dc43b78a45130a 0x255446780290252 0x6c00b88b70006)) (q (w 0x39243dc81d08093 0x29143ac820b0fb2 0xdec09487710eee 0x112c66f83c5077e) (w 0x1bdc1bd89611282 0x5c45b80110036 0xc02030c00312aa 0x1c608890b30466))) (q (q (w 0x582053c1bd014d 0x267c7ec82ef04ba 0xdec522898f0416 0x40340f38d4c815b) (w 0x203443f821d12d2 0x13a42c080ad0faa 0x8cc5bb894d02a2 0x29c28d84831d5a)) (q (w 0x227c27282b500e2 0x269c4948061035e 0xc4aa89410dee 0x5c008837b116e) (w 0x3c02481bd0036 0x259c2f8803e80c3 0x5c45b800300c2 0xf5201fc049001e))))) (q (q (q (q (w 0x3fcc1f38879202a 0xa44d18cdf0ea6 0x6c1bd89611282 0x22dc01f805d00b6) (w 0x5c37b800312aa 0x179404640498022 0x124230824100e2 0xc4aa89a71252)) (q (w 0x16400d80170022 0x22dc01f820109ca 0x3cec2aa4049801e 0x2f7473383eb04b2) (w 0x26a449480ed038e 0xc4aa802910d6 0x6c00b801106f6 0x22dc01f820109ca))) (q (q (w 0x46007804912ce 0x74c75686630085 0xad402489670022 0xfc02c820109ca) (w 0x3e45b8003001e 0x3a008c5bb00ad 0x259400bc93506b2 0xfe0b783028037)) (q (w 0x39742598b8503cd 0x20ac02985230a3e 0x21dc4c289b702ae 0x25042c78a8910de) (w 0xc4aa89670ba6 0x1fd433e82948087 0x1c4c4b98fd71db6 0x2b044c787eb110a)))) (q (q (q (w 0x1124029880d1022 0x25542e989611282 0x135c13d86f70006 0x15f42c5803f113e) (w 0x24a427f89670af2 0x233c0688131020e 0x7041608a310086 0x14c42b403f801e)) (q (w 0xfc38a886f130a 0x250409883030032 0xc4aa85d30382 0x233c06889670dee) (w 0x3c1608a310086 0x5ec1d087428033 0x51427c8b670a26 0xfc2bc8aa8807f))) (q (q (w 0x1094036889f09ae 0x174c0e080d10032 0x259c37b800312aa 0xb045188043119e) (w 0x2e40274019801e 0x644a68551040e 0x28c44b38043119e 0x3c00189550382)) (q (w 0xafa00cc2c10c06 0x270400c40438582 0x6600d8935001e 0x4c2024cef90261) (w 0x1b401f404f884a 0x233c0688131084a 0x15e42c3858f129a 0x2a0201fc00f0382)))))) (q (q (q (q (q (w 0xb0451889670dee 0x270400d803f0592 0x24d400c80ed001e 0x227c036804880a7) (w 0x174c1118fed129a 0x28c40258967119e 0xc4c03382190582 0x704029892907ae)) (q (w 0x270400c80ed126a 0x6c0018955001e 0x6e4e0800e8033 0x3f1c2bc8d19007d) (w 0x233c0688b7f044e 0x2214415894d070e 0x70420683bb12e6 0xda449a82c1001e))) (q (q (w 0x25942e9801b0032 0x25544b38207002e 0x1a1c6f440178006 0x6841dd81e903ca) (w 0x259411b840f04e6 0xfe49a82c10ba6 0xe1c46783d70131 0x5c49482c1007e)) (q (w 0x641b48935001e 0x6c001895512ce 0x2c143a484a2802f 0xda449a800312ca) (w 0x233a00dc0170032 0x5c00d83870086 0x5e00c8935001e 0x660da89fb0da9)))) (q (q (q (w 0x13dc28982930881 0x1b404d846100f6 0x6444f8255050a 0x3442dd83c30ba6) (w 0x233c0db8965160a 0x5c0018955002a 0x1e4a00cc00f12ce 0x3ebc1fe880f0542)) (q (w 0x20bc41187db0f8a 0x118444f81b50daa 0xdac5b38b7f084a 0x174c00c836906ee) (w 0x16ec3df80fb0786 0x6dc4b28b0501a2 0x25544b08015119e 0x3c4b380170006))) (q (q (w 0x540cf8e7e802b 0xc4aa8967002e 0x660628182802b 0x2c4098801b8126) (w 0x227c26681bf00da 0xfec36a8611053e 0x174c7d787d31046 0x1a6c189403f92ce)) (q (w 0x4c2021c107056e 0x227c0df806d0032 0x19c02188230daa 0x257c01f83bb0626) (w 0x88c4a681071b86 0x174c00b81ad06f2 0xadc001895512ce 0xfe00780151252))))) (q (q (q (q (w 0x41c0db8b77009d 0x2534021c0d1056e 0x259c00b844900ea 0x54494800312aa) (w 0x9ec01f88cf001e 0x20c41ae8a66802b 0x217c3668e3d003e 0x1c044e9828b031e)) (q (w 0x20ba01fd0591aaa 0x376c4918e3d1fe2 0x6b400a803f0af2 0x1262e5801706f2) (w 0x25942c7901d1245 0x12600b83790092 0x137404b802519a5 0x355401f8ddb0562))) (q (q (w 0x172c0a98015056a 0x2534024889f037e 0x3c0018955014a 0x12e03f8324804b) (w 0x133413a86791595 0x14e18e807d03f6 0x20c404a814f003d 0x6fc191819d0332)) (q (w 0x16e26e89aa80af 0x1cc30989d102b9 0x61c6b980a9099a 0x1b3c07c4061827a) (w 0x40b400f836700e3 0x16c418870700c2 0x12c029828100ae 0x163c03681bf02a6)))) (q (q (q (w 0xfe2025c2b512ca 0xeec09e815d0f0a 0xdfc0ce819700e6 0x21419240538126) (w 0x52c0a6801f1062 0xc8c0ce8199012a 0x13202bc06d037e 0x14c01780570776)) (q (w 0x163c15a804b0606 0x6fc01289650656 0x3c2e58049113e 0x6b40a9801507e2) (w 0x5c052894d06f2 0x2b3a012c00312aa 0xfc2bc8ddb052e 0x20ba01fcd550c72))) (q (q (w 0xfc4b28d37130e 0xde40d68015004a 0x24a4052894d0592 0x960018955002e) (w 0xe201fc2b71b99 0x21c4a680d5087a 0xfc2e586390436 0x88403581fb12be)) (q (w 0x27c41b182db041e 0x3c0128107056e 0xde40018955002a 0x1f244fc4025802e) (w 0x2c1201cc1ad0b1e 0x30341ff40118022 0x408a01fc37b1da6 0x1ebc01f87d5148a))))))))) (q (q (q (q (q (q (q (q (w 0x99201fc5d10b9a 0x1182024c37b0b16 0x1204417404b80da 0x12c44f803f0c22) (w 0x250409682270092 0x233c00a800f12c2 0x5c0018955004a 0xfc7d8894c807f)) (q (w 0x233c0088965002e 0x24a40018015004a 0x25347d887f08023 0x3c025812d007f) (w 0x944678955002a 0x440da889f0006 0x944678043002e 0xc4aa803f001e))) (q (q (w 0x6409a4011802e 0x152c0ec83030686 0x24d44e0895704c2 0xbb431883d4802b) (w 0x20243ff875f10c2 0x25342748bbf1752 0x25544b386f7002a 0x259449482c90006)) (q (w 0x105c00488cf06d2 0x444ab800f0582 0xb044e08a31126a 0x270414c8935001e) (w 0xc0a00ac00f126a 0xb8200bc13500d6 0xad40368f090036 0x32c200cc1c30a96)))) (q (q (q (w 0x152c5388c5b12fe 0x3cec30f401b8386 0x3c2400c8191012e 0x227c27282b500da) (w 0x6c4b38d630352 0x24a40e18f0b12ca 0x255c2a5801507e2 0x187a00cc00f0022)) (q (w 0xc428d8a051962 0x16bc0e7854b0122 0x109200dc0d1124a 0x6c1818a5f209a) (w 0x3c00889570a96 0x3ca200cc019119e 0x256c3f890231496 0x253449480150526))) (q (q (w 0x5600189550032 0x70c764804111b5 0x444ab854b056e 0x256a00cc00f002a) (w 0x4c0f781fd1bee 0x19c18982090492 0x41ac46781311eb2 0xadc00886f702f2)) (q (w 0x644a687f109d2 0x3c00a8dc312be 0x259a00dc00312aa 0x255c00d802593ae) (w 0x3c00a82b70022 0x6e0078015020e 0x3d6405f86cd045d 0x1bdc0bc88cf028a))))) (q (q (q (q (w 0x19400c894d0fe2 0x6c212810105ba 0xc4aa800f002a 0xadc0088957004a) (w 0xba001c00f002a 0x444017400f822e 0x461b1811706c6 0x1a403d8a0508c1)) (q (w 0xe0198002802b 0xbf200ac015005d 0xc5200cce1d034e 0x2acc116401b8432) (w 0x14f42d6820c804b 0xfe26f81768063 0x314468e8f650f5d 0xfca020c1ad120e))) (q (q (w 0x10e02882710bce 0x1142024c5b7091d 0x17c401b404d8b16 0x12e096804a806f) (w 0xf72012c5b50049 0x22e40284053812e 0x1ba47f2405796fe 0x186001829c80b7)) (q (w 0x15a032c0030f81 0x1572039c003073a 0x15e464b40758d2a 0x2ffc2738a210e76) (w 0x2d8441785210782 0x49c3b78779130a 0x233c2018c9f011e 0x145c2ab89611c3a)))) (q (q (q (w 0x11147038f6b023e 0xc4ab80f70366 0x3dc5b085dc80fb 0x137422e407f8892) (w 0x24d4010889f058a 0x21607b8f690ba6 0x21e0018345116d 0x3e5a046c7ad0549)) (q (w 0x3dc729409198a6 0x26e351903a8133 0x242052c1b30155 0x1f643b9882b12a2) (w 0x7aa048c1b30fae 0xc11240a78006 0x2b600182288153 0x9aa057c00304c5))) (q (q (w 0xc13740b78006 0x2fe00182d88173 0xbda060c00305cd 0xc20140c58006) (w 0x30e00180c28193 0x34a065c0030195 0xc06f40cd8006 0x34e001838c81a3)) (q (w 0xb5206ac00303e9 0xc7aa40df8006 0x39e001833281c3 0xd1a078c0030671) (w 0xc04040f58006 0x20e00180828103 0xe5a07cc0030729 0xc13440fb8006)))))) (q (q (q (q (q (w 0x3a600180e881fb 0xec2080c003073d 0xc1d941038006 0x4460018e62820f) (w 0x58a08bc00307a1 0xc20841218006 0x3ae00180ea8247 0x5ca092c00302e1)) (q (w 0xc0f6412f8006 0x4de001818a8267 0x14ba09ec0030989 0xc2cd413f8006) (w 0x51600185aa8287 0x17fa0a5c0030b85 0xc0c9414d8006 0x54600181c8829f))) (q (q (w 0x19420aac003042d 0xc33641578006 0x576001868882b7 0x10020afc0030d39) (w 0xc35a41618006 0x59600186c882c7 0x1bba0b5c0031af5 0xc379416f8006)) (q (w 0x5ce00186f882e3 0x32420bbc0030dfd 0xc32041798006 0x31e00180c682f7) (w 0x8520c0c0030a21 0xc06b41838006 0x61e001839c81af 0xb5a06cc00301b1)))) (q (q (q (w 0xc15e41898006 0x51e00181468317 0xaca0c7c0030689 0xc0ff41918006) (w 0x36001800c8327 0x7e205dc0030175 0xc19f41958006 0x66e00182c28333)) (q (w 0x5620cfc0030699 0xc23241598006 0x6a600182ca8347 0x4720d8c0030669) (w 0xc0bf411d8006 0x6f6001833a82ff 0x11ea0e0c003060d 0xa41a440038006))) (q (q (w 0x17a40ef41c9919e 0x36606c802e839b 0x1820aad05902a9 0x1a418040618322) (w 0x1e040a08ea480d3 0x11cc167836f06ae 0x22c09a41419442 0x15140c181cf0346)) (q (w 0x30c017408b831e 0x208c12f86128347 0x233a0e8c76f0ffe 0x51c49a41d3955a) (w 0x5d409d41d5916e 0x13d46808177033e 0xa4c0a2854101ae 0x65c0a4846082eb))))) (q (q (q (q (w 0x6e408c809300c6 0x42401a8d0080c7 0x13d406b80f90a82 0xa0c09840358526) (w 0x41c0c181b70326 0x3e60c7810902be 0x253445b818f0069 0x333c06d40358d1a)) (q (w 0x17c216899881b7 0x379c1528d1d09ae 0x1d443d1804d0f52 0x1bdc0b381e30f4a) (w 0x1bdc06d8c468233 0x2ffc43387a281b7 0x16c0dc80568293 0x325415080ed113e))) (q (q (w 0x22143e2882b0292 0x4644af80db110e 0xfe465f825306d2 0x258427a81b3156a) (w 0x256c56a88cf0192 0x15e14986f70786 0x298c6678bff0ced 0x26dc3b9882b1816)) (q (w 0x1f4c3eb87d91312 0xf0c4b081b300ae 0x10a459540578dee 0x2acc0b98123011e) (w 0xa4c4b284f50b76 0x49c0008b0680b7 0x3804243879f16b6 0x1f143bc8c0b18d6)))) (q (q (q (w 0xfe41b68ab504a6 0x643e140018786 0x20bc0208e0118d6 0x6cc1fc8ab50002) (w 0x6444240018786 0x258402d88cf0002 0x6cc1fc836900ae 0x39c02d40018786)) (q (w 0x1f6400c88cf12ca 0x24a44b080570002 0x253401a81b31c3a 0x52000c93512aa) (w 0x5608380c900c6 0xba000c00112ad 0xba01ac1650266 0x2b2020c0cb01a2))) (q (q (w 0x16e06880578326 0x2ed401780cb01e9 0x253405d811d00b6 0x600080df0dda) (w 0x86403380e90069 0x37c0d882090626 0x44aa40358176 0x32c08a80f48003)) (q (w 0x2ec08e805b005e 0x5d2056c6ed01be 0x161c71940cb831e 0x4c42d1889f00b2) (w 0x60c0db80f90112 0x63c4ad842f020e 0x36e14988b70212 0x4c4049802d0345))))))) (q (q (q (q (q (q (w 0x6fc03680b10166 0x248c266889f056a 0x233c2c48f870c26 0x4240c7895b01b6) (w 0x222016c293116e 0x233c44f81070306 0x42401681ad036a 0x410a016c8b7031e)) (q (w 0x379c30688250d7e 0x42408380888127 0x2044c1b5113e 0x222016c957005a) (w 0x16241a040898306 0x133460a40b3835a 0x30c0668b1b005e 0xad403681bf0262))) (q (q (w 0x6cc26b8a9881b7 0x27444f40f5885e 0x2acc04780f5013b 0x3d6149895b020e) (w 0x8fc473804508a5 0x1dbc0698979136e 0x2fc464782530ee2 0x214442d83fd07f2)) (q (w 0x34740488f330f96 0x16144b280f50baa 0xf0c4ad89610b0e 0x34e14981530366) (w 0x28845f88c731901 0x1bdc64d8cbf08e6 0x2441fc83fd04a6 0x38ca048c1b30786)))) (q (q (q (w 0x2acc047809d0366 0x1754083809112ca 0x258470e80d30126 0x24a41e181b317ea) (w 0x255c149895b085e 0x1d4c0378d348123 0x6cc1b68e011442 0xc140d5406f8b12)) (q (w 0x24e1e18d210366 0x288407984351c2d 0x1be1be836d00de 0x27d43b9882b2079) (w 0x34e3ea87d70fb2 0x31ac3a8806f1d01 0xdb41be80d307fa 0x26244db8c0b0126))) (q (q (w 0x162469085d503a2 0x6cc5fa8091119e 0x256c4ab83c3005a 0x3874000892912c2) (w 0x7a016c9350526 0x4fc062835f032a 0x1be0cf802f0186 0xc5c01780af0411)) (q (w 0x1bb406f811b020e 0x227a048c11d0176 0x10bc46780b301b6 0x24d408e806f0102) (w 0xc08782b712b6 0xa4c37688b70332 0x1bb406f8a9e8007 0x3474051808c80df))))) (q (q (q (q (w 0x21fc24583fb071e 0x11bc0b68aab0faa 0x257c4b286f70702 0x824110824f0362) (w 0x348408d831702e2 0x244467858900de 0x255c00680030176 0x1bb433389351282)) (q (w 0x2554000802d01be 0x38416081588003 0xb60c980c48007 0x2360b2816f005e) (w 0x59401780d10059 0x1a1c50f80a8805b 0x644001803d032a 0x31c06c409381c2))) (q (q (w 0x2a60c882988147 0x7145ad80ef0009 0x19f43bc840d0f46 0x265441783bb0792) (w 0x25045a589730832 0x69c4ad86f712c2 0xa4c2c78147116e 0x35946dc8bfe800b)) (q (w 0xe241ba87a48167 0x1c5400c88768187 0x78c05984730186 0x175403c895f0c52) (w 0x250400285cb0b9e 0x69c4ad86f712c2 0xec2c78147116e 0x264c5ff40058526)))) (q (q (q (w 0x26dc00240198cf6 0x51c45b8b4b1046 0x227c1198cca800b 0x257a01dc4cd09ae) (w 0x172c2e78079074e 0x644b08941000a 0x51c45b81a70b1e 0x26dc149895b0dee)) (q (w 0x208c1c483751082 0xb401d8e1b0716 0x22dc0c886f702ca 0x672002c4f5028e) (w 0x71404a800b18fe 0x133426b85cb113e 0x2fc1c58ad707b6 0x1bdc00283690106))) (q (q (w 0x51c45b81a70582 0x255c05488cf0b1e 0x3014710400592ca 0x662c784350cf6) (w 0xc744af8c7f0319 0x1034623803d1722 0x172c33e83691db6 0x314463e87110e2a)) (q (w 0x26dc41288771696 0x296c26684cf038a 0x3cc444f87ff13ea 0x156421783411bbe) (w 0x163c002894d0032 0xb0405488cf034e 0x51c45b89611282 0x255c4b2895b0dee)))))) (q (q (q (q (q (w 0x255408182930322 0x24c00040058002 0x1fac1db4001800a 0xcc00040059082) (w 0x1ec747800a8003 0x2e0dc80a3005e 0x2cf448780e90119 0x133444f80bd037e)) (q (w 0x3ebc41186110daa 0x233c49a81ad0786 0x21c2e980d702f6 0x253445b82930002) (w 0x6600085a30fe2 0x24d400084331cfd 0x24d200cc3d50032 0x9ec00080190496))) (q (q (w 0x6f408580348033 0x1fc445b894d1252 0xee00c80010b46 0x86418983bb09b5) (w 0xc7a01ec18f0ba6 0x55c1ae83130286 0x42c01e801f024a 0x35c0de819b01f6)) (q (w 0x253200fc0df031e 0x256c45b801f0156 0xa4c49a8929001a 0x64000803b04f6) (w 0x2ec10c8f04803f 0x2ec03390328077 0x145c01a8b04807b 0x37c02d90b30002)))) (q (q (q (w 0x428b8b050176 0x1ee00c89651252 0x1b346b38e2b1115 0x15e42ab850f0a2a) (w 0x2e415583691a22 0x145c02d80c9024a 0xa4c05d80df0002 0x20c052894c8107)) (q (w 0x24a40d989c9119e 0x47c03d86f7126a 0x42e98019003e 0x24c4b240198066) (w 0x51c45b401f8032 0xd3c1c48d0680f7 0x265c5f98d4b15b2 0x69c2c78e051b7a))) (q (q (w 0x62041c6f70ba6 0x5a47e1408d80f6 0x2c77280470a2a 0x25c66b808509ba) (w 0x227c16280731172 0x2dfc2ab80eb0042 0x233c0dd81870192 0x25844ad83bb0106)) (q (w 0x387404680f710b2 0x640a385d30a2e 0x2e149801f0002 0x2fcc1a78389050d) (w 0x69c2c78d111a96 0x25844948179119e 0x7c37b800b00f6 0x400c83f10ba6))))) (q (q (q (q (w 0x25342c380988017 0x233c0d3817c8043 0x6ec16080e480e7 0x24a44a68073030e) (w 0x2c00f807b0042 0xcc00c80010ba6 0x165c5be4001820a 0xa4c019895a8017)) (q (w 0x4ec03580fe8033 0x63c0e1801f826a 0x8606b80010a96 0x4945bb800f0075) (w 0xab2007c0df00b6 0x2fac141406b831e 0x4240a580738272 0x42a2818f0386))) (q (q (w 0x1c4441c804480f7 0x1ec01988b68107 0x184000407b8d1a 0x1a4031802e810b) (w 0x53c1108ab080c7 0xbc27e81151dd2 0x2ec08e81b10266 0x1a614980df0dda)) (q (w 0x104708859f1a29 0x17ac03c8279150a 0x1e6149853d09ea 0x71c81c80530161) (w 0x16410084e5056a 0x322a029c5eb0066 0x11b423486c30956 0x1fac3ec83f51f9e)))) (q (q (q (w 0xda42c189f512f2 0x24f43b887750eee 0x10bc029812900ee 0xc44678029129a) (w 0x47c01985eb004a 0x641e18e1d0b46 0x24d2012c00100f6 0xac0128031995a)) (q (w 0x12012c0010b46 0x1dd42c1859301ba 0x38c70a895f0ede 0x233c21780ed1b86) (w 0x3a4073894d0202 0x3403480bb015a 0xcc4a089290dda 0x22002c5a30032))) (q (q (w 0x199c002803103e6 0x42d1807b004a 0xe8c3b740058d1a 0x24f409485810b22) (w 0xf0c70e80010c06 0x253421789610402 0x41c2f580628013 0x227c0d78008804b)) (q (w 0x260008161004a 0x339466f807512bd 0x25341c0807916c6 0x240e488cf0052) (w 0x1bdc08f80010c06 0x6403d89611c3a 0x24d2004c3c3000a 0x3382004c009010a)))))))) (q (q (q (q (q (w 0xcc00440258b2a 0x233c012894c8013 0xae0488928804b 0x165454680bb00dd) (w 0x3401588cf0702 0x40c4c88935129a 0x2401980011252 0x7a002c68d000a)) (q (w 0x260e1854b01ae 0x50200fc021116d 0x19f43e289f519d6 0x11a458f87ef0fce) (w 0x247c076816300b2 0x431481e30892 0x1bdc7b3842f02a6 0x80c3f8801909d2))) (q (q (w 0x56c1414021800a 0x63c0cf830302c6 0x3b401d89288057 0x370c4af891f0042) (w 0x64000802b0102 0x24d40c789611c3a 0x7c4a688b7028e 0x51c49a822b000a)) (q (w 0x253427487f1116e 0x7e00c8005003e 0xa4c05d80231251 0x27740058cde8043) (w 0xa41c08f6b16c6 0x25044b08005119e 0x2e00c86f70786 0x20d402a8d650521)))) (q (q (q (w 0x11242eb8b6110de 0x2c0a989a717ae 0x4301862903c6 0x3dc4a08961023e) (w 0x6437b83c3000a 0x2594005c27b09fe 0x400285170042 0x2ec4948191126a)) (q (w 0x192c623402b803e 0x26244db8b610616 0x1eb417f82a48063 0x32cc14887af07ee) (w 0x21bc3ff8835202a 0x18a40f180310fa6 0x1bdc1e180f70032 0x269c2eb85d909d2))) (q (q (w 0x253400cc27b000a 0x25944a089610056 0x400285170042 0x2ec4948191126a) (w 0x42cc01a4021803e 0x8c49480df00b6 0x145c00085a3160a 0x8400580238526)) (q (w 0x233a005c005003e 0xda41c080b90192 0x3ec20581428057 0x16c0168041005e) (w 0x9240c28012805b 0xf41dd8209032a 0x3c859802d00ce 0x37c006805b0056))))) (q (q (w 0xfc4386800b1252 0x1400f80210046 0x25044b080188017 0x2c4a680210046) (w 0x42ca006c01f000a 0x57406280b70326 0x42ca007c03d0146 0x28c040803b00ae)) (q (w 0x3e06f803d001e 0x31485980a10145 0x65405380af029a 0x24a406f800f0412) (w 0x253427481d3001a 0x1401080230016 0xb 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835135),(1,16980123838),(2,16644038721),(4,123709353820313),(8,140200082071684),(10,8191322759755652636817),(11,74961370638297153993343113),(13,9076653869361651925167),(18,614082338309935348174511349768),(19,14020088499305101885472),(20,1116978479695929377),(23,9798992004),(25,249),(27,140202833780893),(28,37782510954693659789369373),(31,15101280465),(32,14295408774),(33,343045504242122885878859804968518721970352),(34,1603340847884836949),(36,139103053717710),(37,1148535013505179793),(38,123315045764145496264917058),(39,6789122479188201341074),(40,14631420108),(45,117110337847429),(48,1843393),(50,959353042360238227),(51,12282290311),(53,123709353599129),(54,10268844169),(56,1148539963522310316),(57,7969822190145161576594),(62,41210611656483848911676693858912272409),(63,3800421126440300576793),(64,12685000861),(65,37783433354956538223755349),(67,16644513816),(68,614083246037461871053867851809),(69,1117016417075699865),(71,1117012564891607049),(77,140204511772879),(78,1117012564892598288),(81,10537312390),(89,4612140935872332275744),(90,140200551833772),(93,1515703),(96,12953559213),(98,103366442385556),(101,118211795460249),(102,10268876933),(103,1148544363515281623),(106,160531650748420),(107,14295441557),(109,3732342222063996912596280853143581),(110,7241082702925541322189292259483673),(111,1499315),(120,103366442541220),(126,76169411045734638318485652),(131,14429692051),(134,1117010915356762244),(136,9408969986663806894228),(137,17114521772),(139,17114833069),(144,17114833111),(146,959367887646474397),(150,140202431127709),(151,140200686059680),(155,140204712665279),(158,140202162454711),(162,120960709206169),(165,7969961814928219381907),(168,140204712902876),(170,140202632118429),(172,106115624304816),(181,13135396887104307363844),(191,135252883775671),(192,631423777755100336857372131476),(193,10537345173),(196,1148553160078016699),(197,2039993),(200,1581241),(201,1351813),(202,1417381),(210,9408875429215923265689),(212,140199410770073),(224,118211795853465),(230,1148541614803312797),(234,16643522584),(240,1860047126156582982),(256,136349105725449),(275,9150566931600635600977),(286,1523889),(296,1603336999258169389),(317,2031718),(324,9150233632238901395481),(326,57733181584621353059934344),(329,229),(333,1148539962515521686),(344,17114456236),(346,1450129),(352,1581233),(360,63145470000283397004500115044417675293),(361,130857723101370),(377,14351864157159685283844),(385,136349710737540),(426,7969822190145161560197),(471,1148524020469530807),(490,2031716),(514,76170628670472686065541273),(515,77077507516135194125549774),(539,9408875427566454497470),(559,1148541614736203933),(689,20937876489859058136802284616439480328),(749,123709957972125),(751,311992929939422362203222278210),(790,15436906723),(851,9076811516241478590662),(874,1585320401457127441),(885,3910970979345934680080),(893,15237573608719084118071),(936,1751958533056086060),(978,1842030525603495980),(985,29319919505397767626555414),(1005,3547457),(1013,3481929),(1014,197367706468360),(1016,8322211925),(1045,3514721),(1052,3121509),(1053,3481957),(1056,3383655),(1066,7261414630130764430353781572075586),(1167,463926292795531286),(1169,1585320401322909713),(1223,3416445),(1228,3579082725450399875080),(1230,140203706269907),(1273,1148519072331612310),(1325,3514709),(1410,139104865665236),(1431,1878069770600489028),(1435,436899745752096785),(1465,9224480046622218576019),(1478,11806479192864883712025),(1485,186922815889437),(1499,423388948346871830),(1518,140202833838225),(1543,9408852906269715513494),(1557,9408852906269715611783),(1561,1612345298226176038),(1588,62870636594536924620849285),(1612,14020088501504192159789),(1616,1612345298024915023),(1691,12987070831177568362525),(1705,20937876497285489741964483696322510914),(1706,140204712829133),(1716,108211847827261846859669536),(1722,11806479192864682352657),(1802,3394583752916427022358),(1806,67),(1816,140202833731774),(1823,96717644530288697423372305),(1873,9076798001594171441305),(1880,11806353092076257116189),(1921,1603336999258464292),(1949,1117016417478811854),(1963,119311306506264),(2114,9408965512753544028359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720959 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x400280611269 0x5c09d40018066 0x4340668354800b 0x352005c14b00e6) (w 0x21a006c7510f1a 0x4844b3400f8316 0x1442fb81508027 0x355408b82b10092)) (q (w 0x25540098964802f 0x5c4b340138002 0x4c0008517160a 0x35a46a9401392ca) (w 0x40da89230daa 0x51406785c4802f 0x667ab81c10196 0x4c42668c690219))) (q (q (w 0x2240c181cb0c26 0x233c08480da803f 0x227c15a806d003e 0x10bc59788251246) (w 0x180c00c894d0b0e 0xf54009870d0c8a 0x255445b8967001e 0x421402840198002)) (q (w 0x35c0e08ea30222 0x78200fc5e90dca 0x141c60787ff0886 0x267407e86930256) (w 0x10dc20386d709ce 0x25342178595080a 0x233c00581a5003e 0x255c04585e90a8a)))) (q (q (q (w 0x259c45b89550032 0x1c3432283f1001e 0x2e00083d50026 0x661b783bd07f1) (w 0x328200fc3c11c7d 0x13414484470fda 0x7c3d28b3712c2 0x258404f84d71aea)) (q (w 0x5200fc1b30032 0x7c00ac89f0372 0x387409685fd011e 0x24a44b380130c52) (w 0x400583d512aa 0x5c2fe80148043 0x1f4c3ec88411056 0x259c4b08e1d0042))) (q (q (w 0xf5431480b312aa 0x400581b30026 0x266426b809c802b 0x161c0678107011e) (w 0x544a68559085e 0x25544b3811f0c8a 0x4c0d9860307aa 0x7a00ac0010016)) (q (w 0x20e464c401780be 0x5c1e086eb04a2 0x38747588b8d0032 0x6cc49489610c52) (w 0x163c00583d50702 0x5e0098015119e 0x9c69b8d690bbd 0x1f64420898f1056))))) (q (q (q (q (w 0x41c087d30faa 0x2cc00a88cf002e 0x4c3148e1d0366 0x561ea89610016) (w 0x11d411e80430301 0x1b942f486a70986 0x14f427a8c2b0082 0x62420380cf0526)) (q (w 0x191431684f50a7a 0x255c37280130e1a 0x44b38955002a 0x19e404140178526) (w 0x1a8c04d82d30dea 0xfc02882470af2 0x117c2ed8155039a 0x4c2f486e507aa))) (q (q (w 0x259c00b894d12aa 0x56000801512ae 0x38540b582f30f19 0x9406e859500ba) (w 0x10bc00a88cf0052 0x25844948017129a 0x18a470e800b023e 0xe2005c3d50026)) (q (w 0x13a00ac5d1089e 0x5e0db818300ca 0x6d43d985cb00e1 0x9140258227113e) (w 0x259c09681a907da 0x3b4181805b0002 0x154400788b7002e 0x145c30181b7000a)))) (q (q (q (w 0x60c0058449001e 0xa6c0d44005916e 0x253448f80ed0be2 0x144ab806b039e) (w 0x22dc4b3800b07aa 0x20ac16840058002 0x210c42487db131e 0x173405988551096)) (q (w 0x18a401c81ad002a 0x2200ac0010892 0x544ab88b7001e 0x4c0058005119e) (w 0x32004ce1d07aa 0x114108801d0cfa 0x20ec61984691e06 0x201442086fb0fd6))) (q (q (w 0x10bc2ca85010ffe 0x233c004894d09d2 0x4c3148449000a 0x24a44b0800b07aa) (w 0x6bc02f8562800b 0x180c03e40098002 0x25340a980130892 0x1407b83d5123e)) (q (w 0x255a006c00b1252 0x259c006800f806e 0x24a407b891f129a 0x41ea800b000a) (w 0x2f747188f3a801b 0x544ab800112ce 0x1fc1dd800d119e 0x2444f891f129a)))))) (q (q (q (q (w 0x2c002892901ee 0x2670e83d50026 0x259c0d9800f0051 0x25340048001023e) (w 0x24a400280f7123e 0x2dca002c3d50016 0x6a004c02f0222 0x1b9c05d80df07d2)) (q (w 0x1b9c02080088017 0x65414680f08013 0xc6418a8047016a 0x16c092800900ce) (w 0x2c37380bb01be 0x28c04080c48013 0x2ec09e8954801b 0x3e000800512ce))) (q (q (w 0x144b380bb0021 0x1bd439f40118002 0x259c1f586e70e2a 0x3b45db85cb0002) (w 0x16541c080df13e6 0x2e6c52d88770fe2 0x1c0c9800d119e 0x253405d800b0022)) (q (w 0x18b400289670012 0x400783f10c8a 0x16019827b0526 0x562003c00112cd) (w 0xb041ef81130182 0x260028935000e 0x158a001c1370005 0x44ad80f70402)))) (q (q (w 0x9ec0d081c50526 0x244aa800312ca 0x24d44948191025e 0x3874003800503aa) (w 0x1b9c0bf83ae8003 0x1c49a81910002 0x33000a 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h15 h20 h28 h36 h44 h58 h59 h64 h79 h116 h120 h122 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,Z924,Z1633,Z2429⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,(R u21 Z1141 21),(R u101 (R Z1904 u69 69) 101),(R Z2777 u56 56)⟩,⟨⟨Z541,(R Z4026 u20 20),Z541,Z541⟩,Z1341,(R (R Z2138 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨Z723,Z1516,Z2335,Z3449⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,Z971,(R u101 (R u65 Z1692 65) 101),(R Z2484 u128 128)⟩,⟨⟨Z366,Z3918,Z366,Z366⟩,Z1190,(R u101 Z1938 101),(R u120 Z2838 120)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4049,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1422,(R (R Z2194 u44 44) u59 59),(R (R Z3205 u122 122) u128 128)⟩,⟨Z777,Z1540,Z2358,Z3522⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3784,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1057 21),(R Z1761 u100 100),Z2586⟩,⟨⟨Z486,Z3945,Z486,Z486⟩,(R u120 Z1226 120),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4097 u60 60),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1438,Z2253,(R Z3261 u128 128)⟩,⟨(R u79 Z809 79),Z1558,Z2377,Z3577⟩⟩,⟨⟨⟨Z172,Z3833,Z172,Z172⟩,(R u21 Z1086 21),(R u36 Z1825 36),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨Z506,Z3998,Z506,Z506⟩,Z1288,Z2052,(R u121 Z3029 121)⟩,⟨⟨Z698,(R Z4156 u60 60),Z698,Z698⟩,(R u85 Z1488 85),(R u37 Z2285 37),Z3341⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1591 79),Z2409,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,Z930,Z1643,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z293,Z3895,Z293,Z293⟩,Z1154,(R u37 Z1908 37),(R u120 Z2795 120)⟩,⟨⟨(R u79 Z545 79),(R (R Z4031 u20 20) u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1365 u28 28) u59 59),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3144 121)⟩,⟨(R u79 Z762 79),Z1520,Z2342,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,Z986,Z1712,(R u57 Z2490 57)⟩,⟨⟨Z400,Z3925,Z400,Z400⟩,Z1214,Z1958,Z2850⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R Z4062 u60 60),(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,Z1426,Z2203,(R (R Z3210 u122 122) u128 128)⟩,⟨Z791,Z1544,Z2365,Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3791,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u36 Z1773 36),Z2610⟩,⟨⟨Z492,Z3951,Z492,Z492⟩,(R u57 Z1239 57),(R u101 Z1999 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z648 79),Z4116,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1442,Z2261,Z3318⟩,⟨(R u79 Z813 79),Z1571,Z2381,Z3602⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,(R u85 Z1107 85),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z510,(R Z4011 u60 60),Z510,Z510⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨Z706,Z1500,(R u37 Z2294 37),Z3399⟩,⟨(R u85 (R u65 Z868 65) 85),Z1597,Z2414,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,Z954,(R Z1655 u128 128),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z3901,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1166 85),(R u37 Z1912 37),Z2804⟩,⟨⟨(R u79 Z550 79),Z4035,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1384,(R Z2167 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u79 Z768 79),Z1529,Z2346,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1029,(R u36 Z1727 36),Z2548⟩,⟨⟨Z404,Z3931,Z404,Z404⟩,(R u120 Z1218 120),(R u37 Z1969 37),(R u120 Z2889 120)⟩,⟨⟨Z612,Z4070,Z612,Z612⟩,Z1430,Z2217,(R (R Z3233 u59 59) u64 64)⟩,⟨Z795,Z1548,Z2369,Z3563⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),Z1785,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z498,Z3960,Z498,Z498⟩,(R u57 Z1251 57),Z2020,(R u121 Z2939 121)⟩,⟨⟨(R Z669 u69 69),Z4125,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1461 21),(R Z2270 u100 100),Z3323⟩,⟨Z817,(R u79 Z1582 79),Z2387,Z3613⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3874,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1111 85),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z516,(R Z4017 u20 20),Z516,Z516⟩,Z1315,(R u57 Z2080 57),(R u116 Z3098 116)⟩,⟨Z710,Z1506,(R u101 Z2307 101),Z3433⟩,⟨Z901,Z1606,(R u79 Z2418 79),Z3661⟩⟩⟩,⟨⟨⟨⟨Z35,Z3742,Z35,Z35⟩,Z967,(R u37 (R u1 Z1666 1) 37),Z2470⟩,⟨⟨(R u79 Z344 79),Z3909,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1170 85),(R u101 Z1933 101),Z2826⟩,⟨⟨(R u79 Z556 79),Z4042,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1391,Z2183,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u79 Z773 79),Z1536,Z2351,Z3506⟩⟩,⟨⟨⟨Z87,Z3778,Z87,Z87⟩,Z1036,Z1737,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z437 65),Z3939,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,(R u101 Z1985 101),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z616,Z4078,Z616,Z616⟩,Z1434,Z2221,Z3251⟩,⟨(R u79 Z805 79),Z1552,Z2373,Z3570⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,(R u21 Z1081 21),Z1811,(R u116 Z2677 116)⟩,⟨⟨Z502,Z3986,Z502,Z502⟩,(R u121 Z1271 121),(R u120 Z2045 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z693 u10 10),Z4140,(R Z693 u10 10),(R Z693 u10 10)⟩,(R u85 Z1475 85),(R Z2275 u100 100),Z3331⟩,⟨Z822,Z1586,Z2399,Z3618⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3879,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u101 Z1891 101),Z2753⟩,⟨⟨Z528,(R Z4021 u20 20),Z528,Z528⟩,(R Z1337 u122 122),(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨Z718,Z1512,Z2329,Z3439⟩,⟨Z920,(R (R Z1629 u28 28) u64 64),Z2425,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,Z1634,Z2435⟩,⟨⟨Z288,Z3884,Z288,Z288⟩,(R u21 Z1142 21),Z1905,(R u120 Z2790 120)⟩,⟨⟨Z542,(R Z4027 u20 20),Z542,Z542⟩,Z1353,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z3137 121)⟩,⟨(R u79 Z756 79),Z1517,Z2336,Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R u101 (R u65 Z1698 65) 101),(R Z2485 u128 128)⟩,⟨⟨Z369,Z3921,Z369,Z369⟩,Z1196,(R u101 Z1939 101),(R u120 Z2840 120)⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z4050,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,Z1423,(R (R Z2195 u44 44) u59 59),(R (R Z3206 u122 122) u128 128)⟩,⟨Z788,Z1541,Z2359,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3786,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1765,(R Z2592 u122 122)⟩,⟨⟨Z488,Z3946,Z488,Z488⟩,(R u120 Z1227 120),(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4098 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1439,Z2255,(R Z3262 u128 128)⟩,⟨(R u79 Z810 79),Z1560,Z2378,Z3578⟩⟩,⟨⟨⟨Z173,Z3835,Z173,Z173⟩,(R u85 Z1103 85),(R u36 Z1831 36),(R u116 Z2688 116)⟩,⟨⟨Z507,Z4000,Z507,Z507⟩,Z1293,(R u120 Z2053 120),(R u121 Z3036 121)⟩,⟨⟨Z701,(R Z4157 u60 60),Z701,Z701⟩,(R u85 Z1490 85),(R u37 Z2287 37),Z3372⟩,⟨(R u21 (R u1 Z847 1) 21),Z1592,Z2411,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,Z1644,(R Z2457 u44 44)⟩,⟨⟨(R Z296 u69 69),Z3896,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),(R u37 Z1909 37),Z2796⟩,⟨⟨Z546,(R Z4032 u20 20),Z546,Z546⟩,(R (R Z1366 u28 28) u59 59),Z2156,Z3155⟩,⟨(R u79 Z764 79),Z1524,Z2343,Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u116 Z1019 116),(R u36 Z1723 36),Z2511⟩,⟨⟨Z401,Z3927,Z401,Z401⟩,(R u120 Z1215 120),(R u37 Z1959 37),Z2852⟩,⟨⟨Z592,Z4064,Z592,Z592⟩,Z1427,Z2205,Z3211⟩,⟨Z792,Z1545,Z2366,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3792,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),(R u36 Z1774 36),Z2613⟩,⟨⟨Z495,Z3952,Z495,Z495⟩,(R u57 Z1242 57),Z2009,(R u121 Z2935 121)⟩,⟨⟨(R u79 Z656 79),Z4119,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1444,Z2262,Z3319⟩,⟨Z814,(R Z1574 u15 15),Z2382,Z3603⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,(R u85 Z1108 85),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z511,(R Z4012 u60 60),Z511,Z511⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨Z707,Z1501,(R u37 Z2296 37),Z3427⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1598 79),(R u79 Z2415 79),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,Z956,(R Z1656 u128 128),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u79 Z331 79),Z3905,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1167 85),(R u37 Z1913 37),Z2806⟩,⟨⟨(R u79 Z551 79),Z4037,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1388,(R Z2168 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u79 Z769 79),Z1530,Z2347,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u116 Z1030 116),(R u36 Z1728 36),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z405,Z3934,Z405,Z405⟩,Z1219,(R u37 Z1970 37),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨Z613,Z4072,Z613,Z613⟩,Z1431,Z2218,(R (R Z3234 u59 59) u64 64)⟩,⟨Z796,Z1549,Z2370,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),Z1791,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z499,(R Z3981 u20 20),Z499,Z499⟩,Z1256,(R u36 Z2022 36),(R u121 Z2940 121)⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,(R u21 Z1464 21),(R Z2271 u100 100),Z3325⟩,⟨Z818,Z1583,Z2388,Z3614⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,(R u85 Z1112 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z520,(R Z4018 u20 20),Z520,Z520⟩,Z1326,(R u57 Z2083 57),(R (R Z3101 u122 122) u128 128)⟩,⟨Z712,Z1507,(R u101 Z2310 101),Z3434⟩,⟨Z903,Z1609,Z2420,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3746,(R u1 Z36 1),(R u1 Z36 1)⟩,Z968,(R u37 (R u1 Z1672 1) 37),Z2474⟩,⟨⟨(R u79 Z346 79),Z3910,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1171 85),(R u101 Z1934 101),(R Z2829 u56 56)⟩,⟨⟨(R u79 Z557 79),Z4043,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1392,Z2188,Z3192⟩,⟨(R u79 Z774 79),Z1537,Z2353,Z3517⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,(R u21 Z1044 21),Z1755,(R u116 Z2579 116)⟩,⟨⟨(R u65 Z441 65),Z3942,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1223 120),(R u101 Z1986 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z617,Z4082,Z617,Z617⟩,Z1435,Z2222,(R Z3258 u128 128)⟩,⟨(R u79 Z806 79),Z1553,Z2374,Z3572⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3824,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1082 21),(R Z1814 u100 100),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨Z503,Z3988,Z503,Z503⟩,(R u121 Z1274 121),Z2046,(R u121 Z3026 121)⟩,⟨⟨(R Z694 u10 10),(R Z4145 u60 60),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u85 Z1478 85),Z2276,Z3333⟩,⟨Z823,(R u79 Z1587 79),(R Z2404 u15 15),Z3619⟩⟩,⟨⟨⟨Z284,Z3880,Z284,Z284⟩,(R u21 Z1131 21),(R u101 Z1894 101),Z2770⟩,⟨⟨Z532,(R Z4023 u20 20),Z532,Z532⟩,(R Z1338 u122 122),(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨Z719,Z1513,Z2330,Z3445⟩,⟨Z921,(R Z1630 u64 64),(R u79 Z2426 79),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3712,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z927,Z1635,Z2437⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,(R u21 Z1143 21),(R u37 Z1906 37),(R u120 Z2793 120)⟩,⟨⟨(R u79 Z543 79),(R Z4028 u20 20),(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1363 u28 28) u59 59),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z3138 121)⟩,⟨(R u79 Z760 79),Z1518,Z2340,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,Z984,(R u101 (R u65 Z1703 65) 101),(R Z2486 u128 128)⟩,⟨⟨Z372,(R Z3922 u20 20),Z372,Z372⟩,(R (R Z1205 u20 20) u56 56),(R u101 Z1940 101),(R u120 Z2841 120)⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4052,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1424,Z2201,(R (R Z3207 u122 122) u128 128)⟩,⟨Z789,Z1542,Z2361,Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3787,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u36 Z1770 36),Z2594⟩,⟨⟨Z489,Z3948,Z489,Z489⟩,(R u120 Z1228 120),(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z645 79),Z4114,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1440,Z2256,Z3263⟩,⟨(R u79 Z811 79),Z1562,Z2379,Z3579⟩⟩,⟨⟨⟨Z175,Z3840,Z175,Z175⟩,(R u85 Z1104 85),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨Z508,Z4004,Z508,Z508⟩,(R (R Z1309 u10 10) u28 28),(R u120 Z2057 120),(R u121 Z3037 121)⟩,⟨⟨Z702,(R Z4165 u60 60),Z702,Z702⟩,(R u85 Z1493 85),(R u37 Z2290 37),Z3375⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1595 79),(R u79 Z2412 79),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,Z934,Z1653,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z298 u69 69),Z3899,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R u37 Z1910 37),Z2797⟩,⟨⟨Z547,(R Z4033 u20 20),Z547,Z547⟩,(R Z1367 u59 59),(R Z2164 u122 122),Z3158⟩,⟨(R u79 Z766 79),Z1525,Z2344,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 Z1024 116),(R u36 Z1724 36),Z2537⟩,⟨⟨Z402,Z3929,Z402,Z402⟩,Z1216,(R u37 Z1960 37),Z2858⟩,⟨⟨Z593,Z4066,Z593,Z593⟩,Z1428,Z2211,Z3231⟩,⟨Z793,Z1546,Z2367,Z3550⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z1775 36),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z496,Z3954,Z496,Z496⟩,(R u57 Z1245 57),Z2011,(R u121 Z2937 121)⟩,⟨⟨(R u79 Z657 79),(R Z4121 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1447,Z2265,Z3321⟩,⟨Z815,(R Z1577 u15 15),Z2383,Z3608⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,(R u85 Z1109 85),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z512,Z4014,Z512,Z512⟩,(R (R Z1313 u10 10) u58 58),(R u57 Z2074 57),(R u121 Z3041 121)⟩,⟨Z708,Z1503,Z2299,Z3430⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1599 79),Z2416,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z957 u20 20),(R Z1657 u128 128),Z2463⟩,⟨⟨(R u79 Z334 79),Z3907,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1168 85),(R u37 Z1915 37),Z2823⟩,⟨⟨Z554,Z4039,Z554,Z554⟩,Z1389,(R Z2169 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u79 Z771 79),Z1532,Z2348,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u116 Z1031 116),Z1729,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z417 1),Z3935,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1220,(R u37 Z1972 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z614,(R Z4076 u60 60),Z614,Z614⟩,Z1432,Z2219,(R (R Z3236 u59 59) u64 64)⟩,⟨Z797,Z1550,Z2371,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1079 21),Z1808,(R u116 Z2623 116)⟩,⟨⟨Z500,(R Z3982 u20 20),Z500,Z500⟩,(R u121 Z1265 121),Z2026,(R u121 Z2941 121)⟩,⟨⟨Z687,(R Z4130 u60 60),Z687,Z687⟩,(R u21 Z1467 21),(R Z2273 u100 100),Z3327⟩,⟨Z819,Z1584,Z2390,Z3615⟩⟩,⟨⟨⟨Z258,Z3876,Z258,Z258⟩,Z1128,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z521,(R Z4019 u20 20),Z521,Z521⟩,Z1331,(R u121 Z2093 121),Z3105⟩,⟨Z713,Z1510,(R u101 Z2311 101),Z3436⟩,⟨(R Z904 u20 20),(R Z1627 u28 28),(R u79 Z2421 79),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3749,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u37 (R u1 Z1677 1) 37),(R Z2482 u128 128)⟩,⟨⟨(R Z349 u69 69),Z3911,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1180,(R u101 Z1936 101),(R Z2830 u56 56)⟩,⟨⟨Z558,(R Z4047 u60 60),Z558,Z558⟩,Z1393,(R (R Z2191 u44 44) u59 59),Z3193⟩,⟨(R u79 Z775 79),Z1538,Z2354,Z3519⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3782,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),Z1756,(R u116 Z2580 116)⟩,⟨⟨(R u65 Z449 65),(R Z3943 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1224 120),(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,Z1436,Z2250,(R Z3259 u128 128)⟩,⟨(R u79 Z807 79),Z1554,Z2375,Z3574⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3825,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1083 21),(R Z1815 u100 100),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z504,Z3992,Z504,Z504⟩,(R u121 Z1277 121),(R u120 Z2047 120),(R u121 Z3027 121)⟩,⟨⟨Z695,Z4148,Z695,Z695⟩,(R u85 Z1481 85),(R u37 Z2278 37),Z3337⟩,⟨Z829,Z1588,(R Z2406 u15 15),Z3620⟩⟩,⟨⟨⟨Z285,Z3881,Z285,Z285⟩,(R u21 Z1133 21),(R u101 Z1895 101),Z2771⟩,⟨⟨(R Z538 u15 15),(R Z4024 u20 20),(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1339 u122 122),(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨Z720,Z1514,Z2332,Z3446⟩,⟨Z922,(R (R Z1631 u28 28) u64 64),(R u79 Z2427 79),Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,Z1637,Z2439⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,(R u21 Z1144 21),(R u37 Z1907 37),(R u120 Z2794 120)⟩,⟨⟨(R u79 Z544 79),(R Z4029 u20 20),(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2142 u10 10) u58 58),(R u121 Z3143 121)⟩,⟨(R u79 Z761 79),Z1519,Z2341,Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,Z985,(R u101 (R u65 Z1704 65) 101),(R Z2487 u128 128)⟩,⟨⟨Z378,Z3923,Z378,Z378⟩,Z1213,Z1957,(R u120 Z2842 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4058,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1425,Z2202,(R Z3209 u122 122)⟩,⟨Z790,Z1543,Z2362,Z3540⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3789,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u36 Z1771 36),Z2607⟩,⟨⟨Z491,Z3950,Z491,Z491⟩,Z1235,(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z647 79),Z4115,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1441,Z2259,Z3317⟩,⟨(R u79 Z812 79),Z1566,Z2380,Z3591⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,(R u85 Z1106 85),(R (R u36 Z1840 36) u44 44),(R u116 (R Z2697 u100 100) 116)⟩,⟨⟨Z509,Z4008,Z509,Z509⟩,(R (R Z1310 u28 28) u58 58),Z2064,(R u121 Z3038 121)⟩,⟨⟨Z705,(R Z4166 u60 60),Z705,Z705⟩,Z1496,(R u37 Z2291 37),Z3385⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1596 79),Z2413,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R Z1654 u128 128),(R Z2459 u64 64)⟩,⟨⟨Z300,(R Z3900 u20 20),Z300,Z300⟩,(R u85 Z1159 85),(R u37 Z1911 37),Z2799⟩,⟨⟨Z548,Z4034,Z548,Z548⟩,Z1375,(R Z2166 u122 122),Z3178⟩,⟨(R u79 Z767 79),Z1527,Z2345,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 Z1025 116),(R u36 Z1726 36),Z2541⟩,⟨⟨Z403,Z3930,Z403,Z403⟩,(R u120 Z1217 120),(R u37 Z1961 37),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z595,Z4068,Z595,Z595⟩,Z1429,Z2214,(R (R Z3232 u59 59) u64 64)⟩,⟨Z794,Z1547,Z2368,Z3560⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z1782,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z497,(R Z3958 u60 60),Z497,Z497⟩,(R u57 Z1248 57),(R u36 Z2016 36),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z660 79),Z4124,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u21 Z1449 21),Z2268,Z3322⟩,⟨Z816,Z1580,Z2385,Z3610⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3873,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1110 85),(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z515,Z4016,Z515,Z515⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u57 Z2076 57),(R u116 Z3087 116)⟩,⟨Z709,Z1504,(R u101 Z2304 101),Z3432⟩,⟨Z883,Z1601,(R u79 Z2417 79),Z3660⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3733,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z959 u20 20),(R Z1658 u128 128),Z2465⟩,⟨⟨(R u79 Z335 79),Z3908,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1169 85),(R u101 Z1932 101),Z2824⟩,⟨⟨(R u79 Z555 79),Z4041,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1390,Z2170,(R Z3183 u58 58)⟩,⟨(R u79 Z772 79),Z1533,Z2349,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 Z1035 116),Z1732,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z434 65),(R Z3937 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1221 120),Z1983,(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z615,Z4077,Z615,Z615⟩,Z1433,Z2220,(R Z3237 u59 59)⟩,⟨(R u79 Z804 79),Z1551,Z2372,Z3569⟩⟩,⟨⟨⟨Z139,Z3821,Z139,Z139⟩,(R u21 Z1080 21),Z1809,(R u116 Z2626 116)⟩,⟨⟨Z501,Z3984,Z501,Z501⟩,(R u121 Z1268 121),(R u36 Z2029 36),(R u121 Z2944 121)⟩,⟨⟨(R Z692 u10 10),(R Z4138 u60 60),(R Z692 u10 10),(R Z692 u10 10)⟩,Z1470,(R Z2274 u100 100),Z3328⟩,⟨Z821,(R u79 Z1585 79),Z2394,Z3616⟩⟩,⟨⟨⟨Z262,Z3878,Z262,Z262⟩,Z1129,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z522,(R Z4020 u20 20),Z522,Z522⟩,(R Z1336 u122 122),(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨Z714,Z1511,Z2325,Z3437⟩,⟨(R Z906 u20 20),(R (R Z1628 u28 28) u64 64),(R u79 Z2424 79),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u37 (R u1 Z1678 1) 37),Z2483⟩,⟨⟨Z353,(R Z3915 u60 60),Z353,Z353⟩,Z1182,(R u101 Z1937 101),(R u120 Z2837 120)⟩,⟨⟨Z565,Z4048,Z565,Z565⟩,Z1421,(R (R Z2193 u44 44) u59 59),Z3204⟩,⟨(R u79 Z776 79),Z1539,Z2356,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3783,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),Z1758,(R u116 Z2583 116)⟩,⟨⟨Z455,Z3944,Z455,Z455⟩,Z1225,(R u101 Z1988 101),(R u57 Z2924 57)⟩,⟨⟨Z628,Z4086,Z628,Z628⟩,Z1437,Z2252,(R Z3260 u128 128)⟩,⟨(R u79 Z808 79),Z1557,Z2376,Z3575⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3830,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1085 21),(R u36 Z1822 36),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨Z505,Z3996,Z505,Z505⟩,Z1282,(R u120 Z2051 120),(R u121 Z3028 121)⟩,⟨⟨(R Z697 u10 10),(R Z4151 u60 60),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u85 Z1487 85),(R u37 Z2281 37),Z3339⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1589 79),(R Z2408 u15 15),Z3635⟩⟩,⟨⟨⟨Z286,Z3882,Z286,Z286⟩,(R u21 Z1140 21),(R u101 Z1898 101),(R Z2776 u56 56)⟩,⟨⟨(R u79 Z539 79),(R Z4025 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1340 u122 122),Z2117,(R u57 Z3118 57)⟩,⟨Z721,Z1515,Z2333,Z3447⟩,⟨Z923,(R (R Z1632 u28 28) u64 64),(R u79 Z2428 79),Z3707⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
