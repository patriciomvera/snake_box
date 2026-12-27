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
private def s2755541 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3309933) (lf 141838207991812) (lf 141838207991812)) (lf 6778429477) (lf 117111747289221) (lf 16040911047)) (node (lf 112710479093893) (lf 3288719399) (lf 14966989007) (lf 16577781943)) (node (lf 10268893331) (lf 1396149973036711958) (lf 123709622509781) (lf 3358995)) (node (lf 121506840682645) (lf 9298023808194401697964) (lf 69825498701903) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 3154436103) (lf 127007486173319) (lf 15906480301)) (node (lf 44533509529617) (lf 8781505959783715618958) (lf 15101206735) (lf 1711436586065690684)) (node (lf 7896026202252887867526) (lf 101717040857240) (lf 16846151899) (lf 3293473)) (node (lf 14966546583) (lf 12953575611) (lf 14967070935) (lf 3260747))) (node (node (node (lf 11208417415) (lf 1245208) (lf 11208417415) (lf 11208417415)) (lf 3288653833) (lf 1794253) (lf 16040714415)) (node (lf 12013723795) (lf 1466419) (lf 14698602707) (lf 1720444884832075838)) (node (lf 119309428007049) (lf 68723839311931) (lf 68725987057693) (lf 3244331)) (node (lf 53330676293661) (lf 1581121) (lf 1585320401323032608) (lf 3473751))) (node (node (node (lf 84122371432583) (lf 1835104) (lf 84122371432583) (lf 84122371432583)) (lf 4094009381) (lf 14832738501) (lf 1666398938913718322)) (node (lf 117108525670533) (lf 169328347856932) (lf 990909030104334484) (lf 3318163)) (node (lf 14698111123) (lf 106115557187741) (lf 139103322218701) (lf 3424567)) (node (lf 88521223381137) (lf 869299194305118384) (lf 1876069) (lf 3309923)))) (node (node (node (node (lf 9798992004) (lf 3285391) (lf 9798992004) (lf 9798992004)) (lf 55528894275589) (lf 125358017388676) (lf 1892581)) (node (lf 1171471) (lf 7449468967) (lf 16040714439) (lf 8389615707)) (node (lf 12282175639) (lf 101717107859607) (lf 123159866687700) (lf 3375385)) (node (lf 121508719730837) (lf 9298023808193998979228) (lf 12913288357932669026382) (lf 3227973))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (lf 6912532487) (lf 126457663250566) (lf 139104127393965)) (node (lf 82209907429036952849055752) (lf 4362477613) (lf 123709085556881) (lf 139105067180253)) (node (lf 153933305790472) (lf 4094124083) (lf 1810525) (lf 3211559)) (node (lf 855771900466610318) (lf 140200686117047) (lf 17114587351) (lf 3178833))) (node (node (node (lf 1122313) (lf 1277980) (lf 1122313) (lf 1122313)) (lf 162730942431240) (lf 5436448837) (lf 1144045712428351662)) (node (lf 99516071190675) (lf 3959873587) (lf 1531274456545771588) (lf 1148555360443678942)) (node (lf 7969822190145161576584) (lf 35738221977629) (lf 68725718491165) (lf 3391789)) (node (lf 53330676293649) (lf 11806208975238779502624) (lf 123709890961617) (lf 3178845))) (node (node (node (lf 83572548509830) (lf 2080894) (lf 83572548509830) (lf 83572548509830)) (lf 11879686309) (lf 14832738445) (lf 2023603)) (node (lf 7822122132367603810436) (lf 101716973625493) (lf 52232641372183) (lf 3449251)) (node (lf 10478020867438799962124) (lf 139100906021021) (lf 121510330736797) (lf 3359035)) (node (lf 123705863938193) (lf 869298094524989600) (lf 1603340847750348836) (lf 3424613)))) (node (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (lf 125905692565637) (lf 6912925767) (lf 68726792429613)) (node (lf 11745239183) (lf 12819243183) (lf 16040714383) (lf 17114833147)) (node (lf 118209782161559) (lf 9076626847213796245654) (lf 1794139) (lf 3490073)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 15101321435) (lf 3408201))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (lf 100617059360903) (lf 5436399625) (lf 69826438291503)) (node (lf 7674638256168252850316) (lf 11215908654132681342992) (lf 5839167571) (lf 139105000063196)) (node (lf 101715631349911) (lf 94905178124558541550665754) (lf 68725718605909) (lf 3375401)) (node (lf 999903581619536014) (lf 12819325111) (lf 53332690051153) (lf 3391829))) (node (node (node (lf 73735) (lf 1490998) (lf 73735) (lf 73735)) (lf 1433773) (lf 6241755205) (lf 1941681)) (node (lf 117110136283283) (lf 12148170899) (lf 186923151433796) (lf 1148553160883421374)) (node (lf 1270064576834273307) (lf 68723839311901) (lf 139103322218715) (lf 3375413)) (node (lf 12953329821) (lf 1441187619047604256) (lf 1013431976714764448) (lf 3318163))) (node (node (lf 42333143965709) (lf 12684992677) (lf 5436465223) (lf 1859795)) (node (lf 30238247673863) (lf 828761849185206420) (lf 1540282755446259734) (lf 3522821)) (node (lf 88521223397525) (lf 106115557073053) (lf 8265136760400524181660) (lf 3211583)) (node (lf 123708011454617) (lf 5167947781) (lf 15369543845) (lf 3359079)))) (node (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 125355869642884) (lf 56630687883271) (lf 15906676941)) (node (lf 13892706439) (lf 16040452263) (lf 6510223437) (lf 17114816699)) (node (lf 12282159239) (lf 101717107974297) (lf 104576584825608357357961242) (lf 3326235)) (node (lf 14966595739) (lf 69823216672815) (lf 140202833862863) (lf 3539273))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 100067236438150) (lf 180325276221448) (lf 16040911055)) (node (lf 10109185075051814371347) (lf 106114751766673) (lf 5839151123) (lf 139104060407996)) (node (lf 119307817394325) (lf 9224227824150620029082) (lf 68725987057749) (lf 3506473)) (node (lf 35736342732825) (lf 140200551833775) (lf 12986944728738600452128) (lf 3539285))) (node (node (node (lf 1677860873) (lf 139650862661696) (lf 1677860873) (lf 1677860873)) (lf 1417261) (lf 100344827939109294114897932) (lf 1007667)) (node (lf 99516071190661) (lf 837769598330101906) (lf 121510330671253) (lf 3195139)) (node (lf 14698127515) (lf 68723570745373) (lf 139103053766813) (lf 3506485)) (node (lf 15100813465) (lf 106115691389105) (lf 1859683) (lf 3440993))) (node (node (lf 95118293082253) (lf 15906349229) (lf 6375989319) (lf 17114783975)) (node (lf 47832446984199) (lf 34638307680295) (lf 9076798002144061571222) (lf 3293455)) (node (lf 103914386186381) (lf 139100905971885) (lf 53332690034775) (lf 3375425)) (node (lf 3557138469) (lf 55531042086981) (lf 1612349146651181126) (lf 3506535))))) (node (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (lf 6778298373) (lf 125907840311429) (lf 15503777959)) (node (lf 112711552966797) (lf 4228259887) (lf 16040730831) (lf 16577650871)) (node (lf 100615582834835) (lf 1396146124410372118) (lf 119311441764505) (lf 3211543)) (node (lf 121508719763613) (lf 9298023808194401697948) (lf 69825364451415) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 6912598055) (lf 127008023044231) (lf 139104127590605)) (node (lf 82208726765350394861289480) (lf 1450033) (lf 123709085573265) (lf 1711436586065559612)) (node (lf 1253401) (lf 105565532897432) (lf 14967070875) (lf 3178789)) (node (lf 12819062927) (lf 140200686117051) (lf 17114587355) (lf 3293515))) (node (node (node (lf 13355901063) (lf 98966515908636) (lf 13355901063) (lf 13355901063)) (lf 162730942447652) (lf 1794255) (lf 140203773452463)) (node (lf 14161240211) (lf 3691421747) (lf 14430134419) (lf 1720444884831944766)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 68725718556749) (lf 3260715)) (node (lf 35736342700049) (lf 35738356260913) (lf 123710025212121) (lf 3490135))) (node (node (node (lf 84122371432581) (lf 1867876) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 15906480325) (lf 2056439)) (node (lf 117110136348821) (lf 1387141674136125476) (lf 990910679573102740) (lf 3326211)) (node (lf 14698373275) (lf 139101174472891) (lf 123709890863261) (lf 3473719)) (node (lf 106113677893785) (lf 869299194305118368) (lf 1603340847750594628) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 10773348927599370608644) (lf 1630279) (lf 1884388)) (node (lf 1216014783430647814) (lf 4228243471) (lf 13893165199) (lf 8389615675)) (node (lf 14429659287) (lf 7010591510958326464662) (lf 119311374647448) (lf 3408153)) (node (lf 121508719730829) (lf 1564735) (lf 12913288357382577635406) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 126458200121478) (lf 1135037413527748780)) (node (lf 6493974569610265067656) (lf 3288702993) (lf 14027432081) (lf 139105067180221)) (node (lf 1261025489527685128) (lf 4094124059) (lf 53332555817045) (lf 3227943)) (node (lf 999887088542466190) (lf 12953575599) (lf 17114587343) (lf 3244369))) (node (node (node (lf 13745036271623) (lf 116560312827956) (lf 13745036271623) (lf 13745036271623)) (lf 385069) (lf 6241787981) (lf 1958125)) (node (lf 117108257235091) (lf 3691405331) (lf 186923151433810) (lf 1148555360443678910)) (node (lf 7969822190145161560200) (lf 68723839311925) (lf 105181121531399715726917660) (lf 3178801)) (node (lf 10625612834976674545680) (lf 1441187619047702576) (lf 123709890961569) (lf 3277149))) (node (node (lf 83572548509828) (lf 12685025453) (lf 15906480269) (lf 2056419)) (node (lf 1237015) (lf 103915996881045) (lf 1540282755446358086) (lf 3457285)) (node (lf 10478164998020239958042) (lf 106115557138605) (lf 139103053717661) (lf 3391803)) (node (lf 123708011454621) (lf 1613893) (lf 15369789637) (lf 3457381)))) (node (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 5839052807) (lf 1639370194458083372)) (node (lf 13892722831) (lf 16040468655) (lf 8781650092566125265038) (lf 16980599003)) (node (lf 12282159251) (lf 9076653869361651826838) (lf 6376104027) (lf 3522841)) (node (lf 8117414157133615939724) (lf 69823350956087) (lf 123710025162959) (lf 3424585))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 180325276237892) (lf 1648378493358686254)) (node (lf 7674638256168252850312) (lf 106114751783057) (lf 6107603027) (lf 139105000063164)) (node (lf 101715094462601) (lf 12819341499) (lf 51133398294557) (lf 3408169)) (node (lf 999903581216882830) (lf 140200551866551) (lf 53332690051105) (lf 3424597))) (node (node (node (lf 1677795333) (lf 139650191573046) (lf 1677795333) (lf 1677795333)) (lf 1532077) (lf 7315497029) (lf 130857723101360)) (node (lf 86321931657349) (lf 12550856883) (lf 117112149942421) (lf 9408965512754617893054)) (node (lf 1270064576834265106) (lf 33538661785629) (lf 123709890977949) (lf 3391797)) (node (lf 15100813469) (lf 1441187618913386528) (lf 1013431976714698912) (lf 3342687))) (node (node (lf 9887797121271134814221) (lf 11611185293) (lf 6376005711) (lf 1859763)) (node (lf 47830433718279) (lf 846776247694688404) (lf 135804653084887) (lf 3547567)) (node (lf 103914654638235) (lf 139101174472877) (lf 9298167940976811278492) (lf 3277119)) (node (lf 123708011454609) (lf 6778691653) (lf 130307497435301) (lf 3408231)))) (node (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 125356406513796) (lf 12027736550504854511622) (lf 15906676909)) (node (lf 13892968591) (lf 12819226767) (lf 5436448785) (lf 1144052860663316666)) (node (lf 14429642887) (lf 106115288719513) (lf 14967087323) (lf 3391773)) (node (lf 12819112087) (lf 11732417495893935570990) (lf 15101321423) (lf 3162443))) (node (node (node (lf 13355786375) (lf 1179664) (lf 13355786375) (lf 13355786375)) (lf 126455515504774) (lf 745549) (lf 16040911023)) (node (lf 10134659219) (lf 12953460909) (lf 14430150867) (lf 2089087)) (node (lf 101715094446217) (lf 1548349) (lf 53332555767837) (lf 3522857)) (node (lf 53328528777241) (lf 17114325175) (lf 1585320401457348640) (lf 3359063))) (node (node (node (lf 1677860873) (lf 117661971955796) (lf 1677860873) (lf 1677860873)) (lf 3288703013) (lf 14027432133) (lf 811091)) (node (lf 117108257235077) (lf 1482805) (lf 990910679573217476) (lf 3227907)) (node (lf 102814874558611) (lf 95507501207548606221221916) (lf 123709890928845) (lf 3522869)) (node (lf 12953329809) (lf 106115557171377) (lf 6913040483) (lf 3490145))) (node (node (lf 112710479126669) (lf 15906218125) (lf 7449731143) (lf 17114783959)) (node (lf 10256632912558071889926) (lf 34638307680279) (lf 9076770979996205891734) (lf 3440913)) (node (lf 121506572230797) (lf 139100905971869) (lf 69825498701915) (lf 3408193)) (node (lf 3020201989) (lf 55531042021381) (lf 1612349146651181094) (lf 3539303))))) (node (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 125908377182341) (lf 131407143297191)) (node (lf 774704907479523460) (lf 7449485359) (lf 14027448463) (lf 2056315)) (node (lf 118207768879251) (lf 1396149973036613654) (lf 123709622509721) (lf 3293463)) (node (lf 103914386137229) (lf 9298023808194401632412) (lf 69825364418639) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (lf 3691307015) (lf 126458200178887) (lf 139104127590573)) (node (lf 82209907429036952849072140) (lf 4362477615) (lf 14027448465) (lf 14020088513050138345532)) (node (lf 1261025489527685128) (lf 105565532881048) (lf 14698569883) (lf 3227941)) (node (lf 14966546575) (lf 106115691372719) (lf 140202699579599) (lf 3342667))) (node (node (node (lf 13356032135) (lf 116558702215196) (lf 13356032135) (lf 13356032135)) (lf 162730271342600) (lf 14631420108) (lf 131407143362735)) (node (lf 7748434236364146507923) (lf 3959857203) (lf 1744981) (lf 1720444884026638398)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 51132995575837) (lf 3309867)) (node (lf 53328528744465) (lf 35738356260897) (lf 123710025212113) (lf 3539287))) (node (node (node (lf 79174032212100) (lf 1884262) (lf 79174032212100) (lf 79174032212100)) (lf 7315365933) (lf 13758931085) (lf 2023651)) (node (lf 117110136283269) (lf 169328817643556) (lf 1761367) (lf 3350935)) (node (lf 981886983818403986) (lf 103916399665309) (lf 139103322218653) (lf 3506487)) (node (lf 123705863938201) (lf 869299194305052832) (lf 1603340847750594596) (lf 3375461)))) (node (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 5839118407) (lf 1941613)) (node (lf 9731956871) (lf 7449600047) (lf 16040845519) (lf 8523833435)) (node (lf 100615582834823) (lf 9076653869361651925158) (lf 123159866687640) (lf 3424537)) (node (lf 6936696433977169445004) (lf 35738356244535) (lf 123710025195735) (lf 3227975))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 5436399685) (lf 1957999)) (node (lf 7674566190327676371080) (lf 35737416605713) (lf 15101206673) (lf 139105067049149)) (node (lf 153933775577096) (lf 8254890043) (lf 68725987057755) (lf 3309863)) (node (lf 999903581619568790) (lf 140200686117039) (lf 9371954918371161194702) (lf 3293521))) (node (node (node (lf 1677795335) (lf 1474612) (lf 1677795335) (lf 1677795335)) (lf 483373) (lf 7315529805) (lf 1958065)) (node (lf 99516339626131) (lf 12282405043) (lf 186922681647172) (lf 1148555360443547838)) (node (lf 1269787) (lf 35738221912093) (lf 105181121517887267174711324) (lf 3309873)) (node (lf 10805813401) (lf 1441187619047702560) (lf 1013431976714764496) (lf 3211615))) (node (node (lf 1155085) (lf 11879686285) (lf 8707854109071898083468) (lf 2056403)) (node (lf 30238247673875) (lf 846777897163571364) (lf 1540282755446358038) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 139103053652125) (lf 3522875)) (node (lf 106113677861009) (lf 5704884293) (lf 15369789605) (lf 3506533)))) (node (node (node (node (lf 9592613182895642705925) (lf 3252619) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 98967590576260) (lf 6912794631) (lf 1639378441399271468)) (node (lf 113811198713999) (lf 12819226791) (lf 1712209) (lf 16980598971)) (node (lf 14429642899) (lf 9076653868811560468630) (lf 6241869851) (lf 3244315)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 140202833862871) (lf 3457353))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (lf 127005338427527) (lf 180324605132808) (lf 1648386740299874350)) (node (lf 7674638256168252833928) (lf 12953460911) (lf 5704933395) (lf 139104999932092)) (node (lf 119307280507017) (lf 12685107355) (lf 68725718605853) (lf 3424553)) (node (lf 1318945) (lf 17114325179) (lf 53332689952801) (lf 3473749))) (node (node (node (lf 1677795333) (lf 123158187999296) (lf 1677795333) (lf 1677795333)) (lf 1532079) (lf 7315628109) (lf 1007715)) (node (lf 99516339658901) (lf 12282388627) (lf 121510599237781) (lf 3162371)) (node (lf 10537361555) (lf 68723570810925) (lf 139103053766869) (lf 3424565)) (node (lf 10805780625) (lf 106115691421881) (lf 1013431976446263456) (lf 3375457))) (node (node (lf 86321394720901) (lf 15906218149) (lf 7449747535) (lf 1728691)) (node (lf 47832447000599) (lf 846777897163456660) (lf 9076798002144061571270) (lf 3383707)) (node (lf 86322065875085) (lf 139101174472861) (lf 9298154428528259072156) (lf 3326271)) (node (lf 8265006124671490523280) (lf 5704818693) (lf 1062975421309026468) (lf 3424615)))) (node (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 127008023109831) (lf 16980484301)) (node (lf 927837190414786694) (lf 16040583343) (lf 6510223377) (lf 2072701)) (node (lf 14429905047) (lf 106115288703129) (lf 16846135515) (lf 3522845)) (node (lf 14966595735) (lf 11732696719070832541742) (lf 17114603743) (lf 3195211))) (node (node (node (lf 11208351879) (lf 85772107743256) (lf 11208351879) (lf 11208351879)) (lf 3288653861) (lf 181425459019852) (lf 17114718415)) (node (lf 10403094675) (lf 11879686289) (lf 14698586323) (lf 69826438225983)) (node (lf 119309428007061) (lf 35738222026805) (lf 68725987057741) (lf 3162411)) (node (lf 35736342732817) (lf 17114325167) (lf 12986944728738600452128) (lf 3408215))) (node (node (node (lf 139273) (lf 1736788) (lf 139273) (lf 139273)) (lf 4094042157) (lf 14832771277) (lf 811059)) (node (lf 117110136316053) (lf 1387141674136125476) (lf 990910679573217428) (lf 3252619)) (node (lf 120407060603027) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3359031)) (node (lf 15100813457) (lf 106115557171361) (lf 194620404039779) (lf 3514795))) (node (node (lf 112711552868493) (lf 8707709976289488437388) (lf 7449862223) (lf 17114783927)) (node (lf 10256777027746147745798) (lf 34638307581975) (lf 9076798002144061472918) (lf 3457297)) (node (lf 121508719730843) (lf 139100905906333) (lf 53332690001999) (lf 3440961)) (node (lf 6778363941) (lf 11953940565911115702276) (lf 1612345298024710182) (lf 3178861))))) (node (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 55528357404677) (lf 116561924366468) (lf 9076870067985174806694)) (node (lf 918828892453707908) (lf 4228243495) (lf 14966972615) (lf 8523849851)) (node (lf 10268893319) (lf 11437260579116744491030) (lf 123709622493337) (lf 3326231)) (node (lf 121506572181645) (lf 9298010295745849426076) (lf 12913153249393756520526) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (lf 6912663591) (lf 117661570228358) (lf 130307497500845)) (node (lf 82209907429036952849072136) (lf 3288719377) (lf 15101206733) (lf 1711436585126035516)) (node (lf 153933775577110) (lf 4228358203) (lf 9224371956933029675162) (lf 3309861)) (node (lf 14966841499) (lf 12953575607) (lf 14967038159) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 162730942447624) (lf 1679437) (lf 140203773255855)) (node (lf 86321931657363) (lf 3557187603) (lf 51132995625029) (lf 14093884496544365527102)) (node (lf 7969822190145161576596) (lf 35738221977645) (lf 68725718556701) (lf 3326251)) (node (lf 53330676293657) (lf 35738221944865) (lf 123710025212065) (lf 3490139))) (node (node (node (lf 83572078723204) (lf 2064508) (lf 83572078723204) (lf 83572078723204)) (lf 90673421238059478307602444) (lf 15906611405) (lf 2023635)) (node (lf 6641530511650192507012) (lf 103916265447589) (lf 47834326425623) (lf 3416479)) (node (lf 1286173) (lf 139100906021045) (lf 139103053717709) (lf 3522871)) (node (lf 106113677893777) (lf 869299194036617376) (lf 1603336999258325028) (lf 3391845)))) (node (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 6912860231) (lf 68726792429645)) (node (lf 96216999387271) (lf 11879702695) (lf 14966972559) (lf 8523833403)) (node (lf 118207768879239) (lf 9076653869361651925142) (lf 123159866671256) (lf 3473689)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 140202833862875) (lf 3375433))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (lf 10847144912193109417990) (lf 4765294601) (lf 69826438291535)) (node (lf 7674638247921714299016) (lf 4362477585) (lf 1728595) (lf 139104127525053)) (node (lf 88520954929289) (lf 4228341787) (lf 53332555816989) (lf 3326247)) (node (lf 999903581619568782) (lf 17114341567) (lf 1843297) (lf 3375445))) (node (node (node (lf 1677795335) (lf 105565330604086) (lf 1677795335) (lf 1677795335)) (lf 163831125229612) (lf 5436448781) (lf 1941713)) (node (lf 117108525670547) (lf 12550840499) (lf 1531274456545771588) (lf 1148555359906676926)) (node (lf 1270064574820999186) (lf 68723839311917) (lf 123709890978005) (lf 3326257)) (node (lf 10805813393) (lf 11806208975238779502624) (lf 8302034753247350751392) (lf 3293535))) (node (node (lf 24740957921293) (lf 15906250925) (lf 1695823) (lf 2056371)) (node (lf 47830433718291) (lf 846777897163571348) (lf 1540278906820018198) (lf 3514795)) (node (lf 10478164998020239958028) (lf 139101174472885) (lf 9298167940976811344076) (lf 3178813)) (node (lf 123705863905425) (lf 6778626117) (lf 15906676901) (lf 3539301)))) (node (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (lf 125356406571173) (lf 56630687948871) (lf 16980484325)) (node (lf 11745222791) (lf 11745419407) (lf 6510223439) (lf 17114816731)) (node (lf 118209782145171) (lf 106115288719541) (lf 6376087635) (lf 3293467)) (node (lf 8117414157133615890572) (lf 69823216705591) (lf 15101321431) (lf 3490121))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 180325276237832) (lf 17114718439)) (node (lf 1812127763) (lf 11879702673) (lf 6107619411) (lf 1139548160517701820)) (node (lf 119309428007063) (lf 12819325083) (lf 53332555767885) (lf 3457321)) (node (lf 18143888220177) (lf 12819292335) (lf 1585320401457348688) (lf 3490133))) (node (node (node (lf 73733) (lf 1572928) (lf 73733) (lf 73733)) (lf 12483674284) (lf 7315496973) (lf 1007699)) (node (lf 117108525703317) (lf 12550824083) (lf 119311307415701) (lf 3187075)) (node (lf 12550643867) (lf 68723570810909) (lf 121510733455517) (lf 3473717)) (node (lf 12953329817) (lf 106115691421873) (lf 1013430876934635680) (lf 3408225))) (node (node (lf 112709673787525) (lf 12684992653) (lf 5436465167) (lf 1126035161941164210)) (node (lf 47832446984211) (lf 1499191) (lf 8191327264458147414166) (lf 3293453)) (node (lf 121506572230805) (lf 103915996946589) (lf 1826911) (lf 3350935)) (node (lf 1351717) (lf 6778560517) (lf 1892455) (lf 3457383)))) (node (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (lf 3691372583) (lf 118211393151111) (lf 16980484269)) (node (lf 1187857) (lf 16040452239) (lf 12396644407632502292496) (lf 1711436586065690716)) (node (lf 118209782145159) (lf 105565532897460) (lf 14832853147) (lf 3211553)) (node (lf 10403111055) (lf 106115691405495) (lf 140202699612375) (lf 3244363))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 2617548809) (lf 1695949) (lf 17114718383)) (node (lf 12013707411) (lf 12953460881) (lf 14295916691) (lf 1720444884832075870)) (node (lf 119309428072601) (lf 35738222026781) (lf 53332555702301) (lf 3195179)) (node (lf 53328528777233) (lf 9371810785588751548590) (lf 1585320401457250336) (lf 3424599))) (node (node (node (lf 204809) (lf 1753174) (lf 204809) (lf 204809)) (lf 7315267629) (lf 15906513101) (lf 679987)) (node (lf 99516339626117) (lf 169328817643570) (lf 972894631594852500) (lf 3293443)) (node (lf 12550627475) (lf 106115557187765) (lf 123709890928797) (lf 3408183)) (node (lf 15101075617) (lf 7121298999747529801888) (lf 15504023779) (lf 3539297))) (node (node (lf 95118293049477) (lf 1433647) (lf 14027448519) (lf 16577781975)) (node (lf 10256777044238889312262) (lf 1396149973036711974) (lf 9076798001593970114710) (lf 3522833)) (node (lf 103914654638229) (lf 7084401006900703232156) (lf 69825498701911) (lf 3473729)) (node (lf 3557072901) (lf 125908377247941) (lf 1612349146650951718) (lf 3195245))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13aa435c41109d5 0x2122436c4170afa 0x19a4189486f8ad6 0x205c3ec430b8616) (w 0x16ec438c70d0627 0x8341bb82f490e7 0xb34187487581be 0x21e634386c290ef)) (q (w 0x132243dc4b109d9 0x95a43ec69f0cae 0x1b0a1d1c3a3075a 0x20843f3487f8cae) (w 0x1bd43dd84f09103 0x221609588838e12 0x13d2443c2c305bd 0x1eea444c67b0b4a))) (q (q (w 0x1974181488b905a 0x1bbc3fb87650bfa 0x13c43e087c30dda 0x1d72376c411044e) (w 0x223e384888d905a 0x224616181270602 0x1f5c449c821103d 0x16ec44bc69f112b)) (q (w 0x226e307853d1133 0x227602680530001 0x93c1cc821f05fd 0x436d86dd0e82) (w 0x228607a8126913f 0x228e333866d0d91 0x137430b80270811 0x12f434986b109b6)))) (q (q (q (w 0x229e4458708914b 0x16c09588a989da 0x1b0c32c83009157 0x1bbc4188765115b) (w 0x22be3df87c30dd2 0x184458c2af1075 0x22d632f84ec9167 0x1ac445bc66d09b9)) (q (w 0x22ee16183009173 0xefa45ec6910d61 0x132a45fc2d705aa 0x19ec27c48c18962) (w 0x20aa462c10b1187 0x3340c648c7905a 0x199c27e48c982aa 0xd2416f44f789ee))) (q (q (w 0x592465c65f09fb 0x1ac2466c2d505a6 0xeac12b48cf8cc6 0x75c0a448d18742) (w 0x1c6e410871a91a7 0x137246ac6910d69 0x20b43d748d781ba 0x77c42b48d98f76)) (q (w 0x20843bd48db90c2 0x237e40d879c91bb 0x1f52470c36f11a9 0x239641588e3905a) (w 0x204433048e78b7e 0x7640a248118dea 0x23ae40b875491d3 0x23b62d483af0d99))))) (q (q (q (q (w 0x23be3fb880f0f81 0xc2a478c88d0ea1 0x196c2f348f38776 0x19f41dd830e91eb) (w 0x23e641087b091ef 0x238c3dd48fb8fae 0x1f6a47ec4eb11c7 0x23fe3c087db8fba)) (q (w 0x16f2480c8dd0ea5 0x1a0c18749038fb6 0x216447b884e920b 0x1b9c3a982e0909f) (w 0x241e40b87b290b3 0x16e2484c6570d7d 0x1a44359490b91f6 0x243e1c986c2921b))) (q (q (w 0x3ea488c82d0ef1 0x22343bc47038e06 0x24560e681a89227 0x210e42180dd1089) (w 0xbfa422c1cd0355 0xb0c17049178eba 0x213406e885c9233 0x247630b86b89237)) (q (w 0x1aca370c6e10e09 0x1f443d147058cde 0x247e127843d0e8a 0xbba490c63f04ad) (w 0xe2c187492385a2 0x249e1b786b4924b 0x24a637487b309a1 0x24ae0eb83af07cd)))) (q (q (q (w 0x1d1a496c33b0d69 0x13723a3c24f0dca 0x19f4187492f8976 0x24ce43f84ea9263) (w 0x1ad249ac65d0bcd 0x1a5412b493786f6 0x23162d488c49273 0x212a49dc1cd0289)) (q (w 0x210e42180d501ae 0x1c1a425c56b09b9 0x9a412b47078dca 0x24fe4108752927b) (w 0x15b44a0c61d0d71 0x1edc3ee87589287 0x13344a3c2e1128b 0x1fac40787b49293))) (q (q (w 0x179c4a6c4cd1297 0x25461bd82ee929f 0x20aa1d9c3b304ad 0x24461e8882b9222) (w 0x133a4a9c90107a5 0x1eda4aac2e30cbe 0x78c42a49578fba 0x183435c485583ca)) (q (w 0x256e0f2814492b3 0x1fc24aec59709ed 0x1a34361495f905a 0x199c33a831092c3) (w 0x2596349852692c7 0xc424b3c5610b99 0x197c26649698cfa 0x1d163a2824e92d7)))))) (q (q (q (q (q (w 0x25b60ec859d0ba9 0x13b24b7c565126d 0x1a0c188497190fe 0x2546166895092e7) (w 0xc0a4bac9130799 0x208a4bbc6f50eba 0x205c41148eb91d6 0x25ee47586a292f3)) (q (w 0x20724bec5410d45 0xe4c35182ff111a 0xe4c17f497f8d0e 0xe4c4ba82fe9303) (w 0x237646e881e9307 0x20843994985879a 0x205c3be49878ea6 0x148c2d649898e6a))) (q (q (w 0x6c40d484871317 0x15044bd82dc931b 0x197c16f498f86ae 0x10f446f88049323) (w 0xe544cac6331327 0x20c43e18932932f 0x1d843b286e90dde 0x24ce1c9857f05fe)) (q (w 0x20c44ccc8170f7d 0x243c4cec4eb1337 0x15fc49986590cbe 0x1e4e40b87929267) (w 0x268621b899f8fb2 0x1a4436449a38b7e 0x20c440b8760934b 0x269e36182ff0ec3)))) (q (q (q (w 0x1b6a41bc05d106d 0x43a089a9902a 0x26b61bc82569357 0x26b24d7c8170e69) (w 0x26a43cf49ad86ce 0x16da4d4c43d0002 0x19bc3694897912e 0x1b9c40f86a29363)) (q (w 0x26d644a86a29367 0xb0c16e49b78b82 0x26ee32a85e49373 0x13aa4dec2cd05e1) (w 0x20843c849bf8afe 0x156429349c18f62 0xe4c1e849c382b2 0x271e16182fe938b))) (q (q (w 0xda61b4837d04ad 0x1b0a4e4c2010bcd 0xcdc1df49cb91ca 0x1b8a1dfc1b10356) (w 0xb4406246e38dca 0x273632d85e28dcb 0x1b9c3d887e70992 0xec413882568fcf)) (q (w 0xb3443b82f105de 0x2746445881c939f 0x1d944e9c7dd0f85 0x248e066892293ab) (w 0x21e24ebc2d304ad 0x20c42dd86a3078a 0x1bd437487d5103a 0x12c427587bb0f7e))))) (q (q (q (q (w 0x13321e2c5390d0e 0x14ec26547bb8cb6 0x276634386a28f7f 0xf324edc39f07c5) (w 0x16ea4eec5bb11fe 0x12c427548fd91fa 0x27864c286a293bf 0xb7c4f1c9010799)) (q (w 0x279e4da85ba93cb 0x95a4f4c8e30b75 0x237435049eb8d32 0x27be1a583d313db) (w 0x1e5a4f8c9d50605 0x91c21b87390fba 0x1c4e37987128f2f 0x27d641489f3825a))) (q (q (w 0x23424fbc5a109f1 0xfa41f389f986e2 0xfcc26449fb83a2 0x27fe483882293fb) (w 0x280635186570995 0x1ba437788230f6e 0x2377c7550eb2 0x245a3aac6dd0db6)) (q (w 0x1ecc26546f58dea 0xb7c411865f0dd2 0x4b2374c6ef0d46 0x23644df47b38e16) (w 0xf8248bc4b10996 0xf92501c295051e 0x4b2502c295051e 0xe9c187487390e6)))) (q (q (q (w 0x28264e08434940f 0x4aa505c1570359 0x17c21a4a0d80b2 0x28461a586e8941f) (w 0x1a7a509c7471019 0x275c1874a1588a6 0xbb250bc23313af 0xc4c39a4a19859a)) (q (w 0x1cd6379873a8627 0x1b0239dc6f30ecd 0x55c0c947678716 0x1bce379875a9437) (w 0x26ac127475b9232 0x26ae4cf85c09233 0x196450ec6ef05bd 0x2846508834b143f))) (q (q (w 0xbfa3a0c741049d 0x27fc2654a218cba 0x289632a85e29447 0x95a3cfc79f0879) (w 0xd9412b4a2786be 0x195c3514a2986ee 0x1ec440f84c91457 0x5642934a2d8dce)) (q (w 0x28c634b85a3145f 0x28ce3a988210e15 0x19a51ac8810e65 0x9c41774a378036) (w 0x1e5640787949473 0x1e413e4a3b8e1e 0x28fe51d812c947b 0x1342520c9c10999))))))) (q (q (q (q (q (q (w 0xf42521c6e70f62 0x21c42e04a458efa 0x19643614a47825a 0x223e447812a9493) (w 0x1334525c8f90e15 0x1b5c36a8000949b 0x1b5e40787368dab 0x229c27747378e1e)) (q (w 0x294629d85ba949f 0x13ba529c1bb0b75 0x15fc1e24a5593e2 0x295e1dd86d2878b) (w 0x49a52cc6f305c1 0x1b4a52dc4cb1496 0x4aa52ec6970b46 0x22740008a5f81e2))) (q (q (w 0x1c3236dc6dd0db6 0x1c363be86dd902e 0x281244ec6910d95 0x284a530c37503a2) (w 0x1b0c1468633071e 0x28cc1704a138d7e 0x1540964a63825a 0x299e161830294cb)) (q (w 0x4aa534c65f09dd 0xe4c4f04a6b80be 0x8041224a6d8d0e 0x25d64ba89c694df) (w 0x2c2538c1550321 0x19643514a7380f2 0x1d4c40f8a7585be 0x238c2df46e78dce)))) (q (q (q (w 0x1c6c385475389e2 0x28ec095416b82d6 0x28ee160830e903f 0x138a53bc2bd0161) (w 0x17c5374a79880a 0x29f60aa80c494f7 0xed43694a7f819e 0x2a0e4f987de9503)) (q (w 0x29d6413875914e9 0xf44542c8ff0b81 0x1f743f685e8950f 0x2a2e03180ac9513) (w 0x1d74546c82d0e61 0x2a3e0ac81908ebb 0x6aa50ec3571439 0x278c16e4a91817a))) (q (q (w 0x2a4e25d84f893c7 0x1f3254ac4990b6d 0x162c46fc43d11be 0x2a6603a8a8a952f) (w 0x2a021c0c3350701 0xa5c04e4a818d32 0x2a6e15783d2813b 0xc1e18389d509dd)) (q (w 0xe224eac36b144d 0xc121c1c38304a6 0x173a1c4c3d11226 0x27fc264491388fe) (w 0x137a513c3f30d4e 0x6e41e94a9d8976 0x151c50e4a9f86a2 0xd5c2a386e8943b))))) (q (q (q (q (w 0xb8432e85e49543 0x23044ff86a29547 0x4b2552c3570a8e 0x17c1234aa78e6e) (w 0x17e432a86c69553 0x2ab632d85f89557 0x151c4604aaf89de 0x1acc2f782ec9563)) (q (w 0x19bc13482ec8bdf 0xf9a134c26f0d66 0x2440594ab3856a 0x2ade2a384ca956b) (w 0x10e255cc079032d 0x25e43f449c19382 0x2aee2c984f492f3 0x2af6260858d09e9))) (q (q (w 0x2afe1f988f50999 0x132a560c1170011 0x95a561c87b11b2 0x1b32562c36106e2) (w 0xfac2fa4ac78b3a 0x2b2e15d82569593 0x1a8a566c2bb07d1 0x2b3e2a38a239446)) (q (w 0x213a568c8ef09dd 0x864176484f81d6 0x1fca569c253059e 0x1141884ad59042) (w 0x940044ad78086 0xb341778a190176 0x2b6e139819695b3 0x2b763178631123d)))) (q (q (q (w 0x13ba56fc65b0bf9 0x12c420888c111b2 0x52c00d82f091b3 0x1fe42fe4ae181b2) (w 0x1f0e3e1865d0fba 0x25561ab854712a9 0xf9c1f483a51589 0x95c56289da95c7)) (q (w 0x276e57182bb056a 0xc1a571c2b513a9 0x2b32183c4ef0f86 0x205c3f447c386d6) (w 0x1a944bc85e48fd3 0x1fb2566c61103fa 0x252c2f14ae58fba 0x2ba630686b295cf))) (q (q (w 0xf8c1f482bb11a1 0x1fde40787f695d7 0x17523d8cad50f61 0xd645664ad58b2e) (w 0x12842c985d4959b 0x16342a985d095db 0x1fc654687f095df 0x1eda546c40b0c0d)) (q (w 0x25e435247b79512 0x1d5c4aa49798bd2 0x203c3f549558f6a 0x52400c81468fd7) (w 0x2bc606a82f49513 0x2342579c28f07cd 0x2bd61f183e90572 0x17a257bc0910541)))))) (q (q (q (q (q (w 0xbbc0fb866f15d2 0xe945654ae985ea 0x2b2e1f183e9073e 0x17f257cc2330619) (w 0x55c19c4afb8816 0x19f41d4830c95fb 0x2c062808a9295ff 0x2c0e00c801b05e9)) (q (w 0x1aca582c1570321 0xa4449e4b078c2e 0x35455b8848927b 0xbd4167893c9613) (w 0x137a585c3e905de 0xe8c5594b0d81ba 0x2c4633982ec961f 0x2c32589c6370d91))) (q (q (w 0x117c2eb4b0d8976 0x1b8e3718000962b 0xc3258bc05d0871 0x2752579c3a515e6) (w 0x2c661f483e7074a 0xeca58dc0910361 0x151c35143b38772 0x2c7e12a8384963b)) (q (w 0xc32590c21305e1 0xa541884b238532 0x95c14ac2cd10ee 0x17ea592c6630d2a) (w 0x28e41784b278bb6 0x2ca62ca88c29473 0x1e0a595ca410869 0xa5c0d847838f0a)))) (q (q (q (w 0xc2a596c3b70616 0xecc43b4b2f851e 0x2cce25680b49663 0x17f259ac021032d) (w 0x273a59bc4110bb6 0x19f459849cf852a 0xea433e88769663 0x2cee04984929673)) (q (w 0x1c4259ec9eb0d95 0xf40554ae595ca 0x23441f34b3f8072 0x205c3fa4b4183be) (w 0x205e2ae84dc8feb 0xd8c12b83a51565 0xa4c4f54b4386e6 0xdcc1b18256968b))) (q (q (w 0x94412a8386968f 0x2d1c149889c9693 0x2b0e2588ac28527 0x13225a5c01d09bd) (w 0x1a1c36047b78f6e 0x1b3431f89ea969b 0x42447b4b4f8da2 0x2b8c5654b51859a)) (q (w 0x19ac2fa4b199632 0x1b325aac6b116a7 0x2d5e4f58257076a 0x2c2e1b78b0b07c5) (w 0x1b3e36786630da1 0x84368c2730431 0x27601e809c96b3 0x2d4259cc3171671))))) (q (q (q (q (w 0x140c5864b518632 0x2a660f08a98961b 0x285a134c37904d1 0x3d44274a178d02) (w 0x2bd60ed8af4909f 0x236fc6df0001 0x1bac00a40018db2 0x5637880148db3)) (q (w 0x93a05cc7010171 0x1cfc12746eb8e7a 0x93e3a1824e8de3 0xcc2133c74904cd) (w 0x1dac19847018ed2 0xcc63b683308e7b 0x10f239fc79b0879 0x1e8421e47438f3a))) (q (q (w 0x1da63d1843c8e93 0x116221ec7a50879 0x1f1c28c44598f4e 0x1dae3f185dc8a33) (w 0x19822eec7e10bb9 0x20b405c46619026 0x1c0641687008173 0x1cf2133c82104cd)) (q (w 0x208422c473d9042 0x1986410866088b3 0x1b6237ec80f0df9 0x1f7438846d9901e) (w 0x14663ee85188e23 0x1bfa38ec7850e39 0x1e1400a46ff8f0a 0xcc63c28330802b)))) (q (q (q (w 0x1cfa375c8190dd5 0x206c3ff473f9032 0x640d80008edb 0x1d0a378c81b0de1) (w 0x205439247439036 0x1cae40a872a8e4b 0x1e323c2c8150f11 0x20241274789902a)) (q (w 0x1d264048748849f 0x1be237bc7d10ded 0x1f4438b46f98fa2 0x1c863e887208e2f) (w 0x1f3a3c6c7d10f59 0x1f4436f479b8fa2 0x1da63e887688dbf 0x1c623bac7770ee9))) (q (q (w 0x1ddc39747198eee 0x1d3e3bb874e8e5f 0x22923bbca170615 0xf5c14944418882) (w 0xf5e1008aa28527 0xb723cec2010bd1 0x24623d0c201126a 0x7fc3d1c2c7058a)) (q (w 0x1e823d2c2e505be 0x223d0c93f1102 0xc023d3c10d0206 0x1ad23d6c8350e76) (w 0xe1417747c784f2 0x1f3e33786991472 0x179c12f8453123d 0x104c3aa47d18bca)))))))) (q (q (q (q (q (q (q (w 0x1f7627684f10972 0xfbc038849b08b1 0x173222cc60f0a92 0x1f8e2cc87e18942) (w 0x1ffe46b84bf0011 0x1b34367826b1689 0x16a41d783e707c6 0xeb41f348098cf6)) (q (w 0xb72149cb470526 0xa4c1f1480f92a6 0x204e31686c08527 0xb3c40ac02505d9) (w 0xa4412b881995a6 0x2c2c1f483e304d2 0x20865ac81969037 0x12cc4d4482d85ea))) (q (q (w 0x292c26848a5896a 0x254e29d8935825a 0x247a4d5c9ab0871 0x12cc0fe8287064e) (w 0x92412383d307a2 0x23e436b877d0996 0x4b4385870f0dba 0x23e44b582de850f)) (q (w 0x9bc49c496b927e 0x1ba2137c6b90d6a 0x8a448c46e9943e 0x1a4436649398446) (w 0x206e1b7881a942f 0xbbc01282750431 0x1ae435a866f05da 0xb3c40c82ee943f)))) (q (q (q (w 0xae415982569033 0x2b4e07687549547 0x25825a2c38b07bd 0x2dc0a749618af6) (w 0x2d6e33684fa816f 0x2bf2593c227164d 0xbf41234b5d859e 0x13044e14b5f8256)) (q (w 0x3124e1c6930b42 0xb445b0c4c3022a 0x2d7a5b1c0cd02aa 0x2b625afc7350e26) (w 0x3b40934b65823e 0x14c02686e296cf 0x2d9e5b3812d16d3 0x25845b5c8e50b75))) (q (q (w 0xc025b6c52b0af6 0x1d1c37182c901da 0x80c0fe8225043e 0xc025b7c249048e) (w 0x2dce0768b718596 0x2da65b98b6916dd 0xb3418b811d140d 0x16ea503c8510d06)) (q (w 0x2dd62958b6f8af6 0x25625bbc67b142d 0xebc4294b798a52 0xc5c50c4853874e) (w 0x231c43f84ca96f7 0x16ec3eb87d511f2 0x2dfe2cf844496fb 0x19ec44e8b77091a))))) (q (q (q (q (w 0x2e0e34a86b49703 0x2dba5c2c6dd0259 0x11940434b6f8a5e 0x2e2611385fc970f) (w 0x2da25c5cb690879 0x2d7a5c6c73b0e6a 0x38c26e4b8f80be 0x1ad25c9c56b1723)) (q (w 0x1a444868b8108ce 0x2e562aa84449703 0x1a4448686b508ce 0x2e6607284dc972f) (w 0x2e6e2d385a10889 0x10e25cec65905fd 0xc0a5cfc05f07e6 0xebc1f24ba1844a))) (q (q (w 0x2e9618b830e9747 0x22b2569c0f115a5 0x1f7c3ea873b118e 0x2e9e29c85c0915b) (w 0x9f21adc76f06b5 0x8c2044ba9841a 0x38c0cb84e108ca 0x1a8c3448a969757)) (q (w 0x2ebe2d384f6975b 0x1b4a5d8c68b0d45 0x155c2224bb38cf6 0x2ede2b48444976b) (w 0x2ee608a811b0011 0x1b02560c11f1581 0x204a5ddc283050a 0xb3419148138d0a)))) (q (q (q (w 0x2dda5dec2f505e6 0x7445d14bbf8776 0x1cfc3fe86149783 0x2eea5e1c25f089a) (w 0x2e761418281173a 0x1d2e15886eb0e95 0x204e35988130ca5 0x18523d4c73f0f51)) (q (w 0xc5c1774bc584be 0xedc57b4bc7859a 0x2f2e1dd8a169793 0xea41f0836b169d) (w 0x19742fe4bcd862e 0xa0c1408304979f 0x2f4e101824497a3 0x1f9a5eac25d0d4d))) (q (q (w 0x2ec21fcc60f07f2 0x76c5d147e78682 0x1124512869e9763 0xd42fe4bd78c1e) (w 0x11e423e85f8806b 0x2f6e02f812c97b3 0xd25eec36f178d 0xe2c17f40358066)) (q (w 0x2f8624b879e97bf 0x2f8e18b836f1431 0x2f96341811d0629 0x2f9e179866f0d69) (w 0x2f145f4c7471005 0xe3c34786c2978b 0x2fb631b86ce97d7 0x10da5f7c4bb09c1)))))) (q (q (q (q (q (w 0x11d435f4bf180be 0x1a825f9c5810b7e 0xf325fac61104ba 0x28943504bf7871e) (w 0x2e961668ba4944b 0x225fcc497086d 0x26ec5fa4bfb8052 0x187c10c4bf58c22)) (q (w 0xdec0e78baa97fb 0x13452f4bff8976 0x2ffe2b58bfe94bf 0x1b4a5eac25f17a9) (w 0x14c1244c018c6e 0x1c440934c038406 0x2e963418ba4980b 0x301e38786d7048d))) (q (q (w 0x302609687370491 0x1382605c65517e5 0x2ef2606c4bb01c6 0x201c31948219042) (w 0x303e2c086c2900f 0x15ca608c68f0d81 0x2692609c4df08c2 0x187c4864c158c7a)) (q (w 0x95a60cc379182f 0xaf415b8c1b9032 0x6ac0bd80b0983b 0x23422285a7094a) (w 0x12940584c1f8236 0x10742494c218126 0x169c04984a50c72 0x1124226887c9847)))) (q (q (q (w 0x2d3c15d83e490fb 0x184a612c3af03a2 0x18ca613c7691002 0x187c13e4c29901a) (w 0x18fc4d64c2b80f2 0x2fde1a08bf6985b 0x30be15282a90e89 0xf441a78395123d)) (q (w 0x30ce1b68bc09863 0xea45e682bb169d 0xe9c1f04bcd8cfa 0x73c41d4c35862e) (w 0x208451f8439093a 0x17c60683eb0246 0x14a42a0884901c6 0x30de29c885d10be))) (q (q (w 0x16fc4cfc99f0871 0x4740e78b1a9873 0xee4157883b0b52 0x30f65c2877c9877) (w 0x30ec4344c3f87a6 0x1504424885110ae 0x1e0c5fb4c3b90be 0x10e448f87991883)) (q (w 0x14b429e85b10b02 0x1de446386c29887 0x247c1c78bf7188b 0x1a1c6218c39092e) (w 0x9fc61f82a91876 0x17c61b833b1452 0x21744248c0d07d6 0x14e42a0853d0a5a))))) (q (q (q (q (w 0x30de42b885f0a52 0x30ee3ef871317b5 0x2cfc51b4c438b82 0x9f2623cb59016a) (w 0x95c22280790c42 0x55c0488093188e 0x73c0d683150362 0x2a5c288811d0776)) (q (w 0x217c34181230932 0xa8c2bb8869059a 0x11cc24a82af1076 0x162c3cd8c2e988f) (w 0x1c741e6816d065e 0x113c35388290f06 0xd44239843b0c1e 0x162e02f89f482db))) (q (q (w 0x5b454b86890d46 0x11cc623884906a2 0x5b642888631886 0x2ea21cec7730739) (w 0x95c03a8621057a 0x24c0ab8009088a 0x6c40d6808d0122 0x4741dd81cf0a22)) (q (w 0x21a442f8a9716c6 0x214462184730aee 0x21241a88c3e8e3b 0x126424e883b0e3a) (w 0x5b60b68c4300be 0x2a5c34489f50d45 0x11cc19d805f0932 0x16ea0b6c16d1886)))) (q (q (q (w 0x5b60b6871d9876 0xfbc3c18bf7123d 0x16042e089ab0fbe 0x23745fb47738af6) (w 0x12643b949f58fce 0xa94154891f00be 0x1dce2bd858113ea 0x2ea61e88989048d)) (q (w 0x126461e8c3107a5 0x15ec3b9805f1886 0x6323b9c9f50b02 0x1dcc38e4c3181be) (w 0x215c4318c3702da 0x1dce51f843882db 0x212460683eb00be 0x14e42a085b110ba))) (q (q (w 0x2f4c3aa4c378a52 0x3b45e9c2fd0e82 0xf3452f812b071a 0x20a43c187130e6a) (w 0x28dc05a4c3b8d46 0x2ef42b48c1f16b2 0x20860e780e31042 0x217451bc3f31269)) (q (w 0xcec1a888491042 0x2a5c28886891876 0x310c24a84730932 0xa94154883b00be) (w 0x30dc09182a3055e 0x218c42f885702da 0x224c5eb8bac977b 0x11cc1e9877b1102))))))) (q (q (q (q (q (q (w 0x87c1c88ba8975b 0x208660e882097af 0x1444410828710b9 0xcec1a88849152e) (w 0x126424e8bad1076 0x17c621849508e6 0x218c42f8c37177a 0x5b417b832310ae)) (q (w 0x3b40a742878246 0x1df438086dd0256 0xe3416483cd0ef2 0x1d120a7c3410d16) (w 0x30bc5eb8c3f069e 0x1da421e8719029e 0xfac02f8c39092e 0x217442480e317de))) (q (q (w 0x14e42a0853d0a5a 0x29943aa48218a52 0x1d0402f812b01da 0x1c4c52f82a50552) (w 0x1f5c44987e70fbe 0xf4254bc8210b76 0x1f7c3c18a97171e 0x217c14388210b76)) (q (w 0x2e32143c16d10ae 0x1c643cc814f185e 0x16c43b4843d0872 0x14f42a083930b02) (w 0x20d20a7c05f0a5a 0x17c0a7890f13e6 0x21240718bef07d6 0x14a429c854110ba)))) (q (q (q (w 0x14c36c414f8d0e 0x1d54224844f0406 0x1f6c5b98a5f0b82 0x2094413873b0e26) (w 0x247c307869f1052 0x113e15282a90e82 0x1a7c5b4860f0879 0x1df44468893135e)) (q (w 0x113c1e887790ef6 0xe4c34385810af6 0x2dac487444f93ea 0xa1c343814f089e) (w 0x215c42f886302da 0x5b633586d2829f 0xa1e3418ac109f1 0x1a4460c83b30d99))) (q (q (w 0x1b663c183cc889f 0x2174410c4bb09fd 0x1e6421b8b9f0816 0x17c43185b113e6) (w 0x26842e048258aee 0x27d661e83cc9343 0x2ffc4248a97867e 0x268424c891f071e)) (q (w 0x17c25d84ff0816 0xabc41d82a9054a 0x102c50484c8971f 0xfcc27c84f7095e) (w 0x1d12504c85d0a1e 0xe3c1ca8bad869a 0x2ef661e83d107a6 0x20ec3b48bff1092))))) (q (q (q (q (w 0x2e3c621849d0932 0x15ec08e88251412 0x15dc22788690b02 0x219c42b85af0246) (w 0x1a0c02f8863029e 0x2e02227c85f10a2 0x30641d9889d185a 0xf32412c68310ce)) (q (w 0x153419f8b8f988a 0x247c3e4838f0d1e 0x8741224bd78e7e 0x2ffc4244c1d862a) (w 0x2f5c61dc52f186f 0x16fa5ebc44b092e 0x13145eb8c439506 0xaa4157883b10ce))) (q (q (w 0x17c4128869054a 0x20d43614bd790ae 0x247c1c7868f13e6 0x14ac1f98c39092e) (w 0xaa45eb885d0a6e 0x21a402f8863054a 0x15325ebc857104a 0x1cfc3b487c9177a)) (q (w 0x131461d87c980be 0x9942f44bbd90ce 0xf4c1c7835d03fa 0x1dbc5c2877d07a2) (w 0x14ec29583f30e7e 0x125c41d8bbd10ba 0x1fbc2df844b093a 0xb6c5eb89f30fbe)))) (q (q (q (w 0x2094434805f10c6 0x2fac48f435d90ae 0x209625984c88edf 0x2144227835d10e5) (w 0xd7602f814f10be 0x1ac2227c9ad1835 0x111430e865308ba 0x1b2c2cf85a50522)) (q (w 0x3064227863f134a 0x113e433867b0d22 0x2ef629f8a97123d 0x2ffc42e8a3f173d) (w 0xaa441d8bbd1092 0x218c42b82af054a 0x11443e44a3f80be 0x27cc3cc8b9f0872))) (q (q (w 0x218c43385b1147e 0x160442b839300be 0x2dcc36d47c98af6 0xfbc39d87130f3e) (w 0x17044d587df07ee 0x1c2c5b346db80be 0x2ffc42e83f31486 0x20ec48f8a971092)) (q (w 0x218c15782a50552 0x2da251fc43d00be 0x1de43be888d135e 0x126421e8a3f07a2) (w 0x16042bd87c90db6 0x215c1c9886310ce 0x20d43898b668f93 0xaa4152876f087a)))))) (q (q (q (q (q (w 0x14bc61b885c947f 0xabc41d8a3f0a56 0x28fe227886910ce 0x258444689af1715) (w 0xf4441a87790efa 0x112c24b8a3f13e6 0xe4c02f88631886 0x113c43487c910ae)) (q (w 0x21cc09182f70646 0xc8c22788690f92 0x48c02f835d05ee 0x1b120a7c14f10be) (w 0x1564222435d918e 0x1a5435b444f8ada 0x2ee45cd84f68f93 0x2754119860a947f))) (q (q (w 0x2ce457f811f15b2 0x212254bc2cd062e 0x182a5c5c5411866 0x15dc1d786cf0c6e) (w 0xe8c5a74bbd90d2 0x1fc63f8824697af 0x18dc4328227164e 0xebc3674beb8c5a)) (q (w 0x2ef65de814e97ff 0x306e38787950871 0xdb40f385691755 0x179432a86a49867) (w 0x220412f825b04ba 0x240c3fc46a59126 0x76c41d8b27093a 0x18b431b83e510ca)))) (q (q (q (w 0xebc5eb86cf06d6 0x218c1518b8b0b52 0x1fe654b88510cf6 0xaec15a83a31679) (w 0x2fac2d48bfe9207 0x214402f88630ff2 0xe8c5c047f9952e 0x1fe4433836f1832)) (q (w 0x53c42f8869177a 0xdb40e88baa8ff3 0x150442e88490976 0x1d1a54bc5290a72) (w 0xe5c1cc843d0d4a 0x170436d83ef0fae 0xac259ec05f1356 0x1cec35288c7173a))) (q (q (w 0x2e063cc87910f1e 0x102c5c5c3f70869 0x3b407884ff0eaa 0x2f441584bbd81d6) (w 0x1c2c38486a5111a 0x28d412246a58256 0x28d62ed82270bce 0x80c1fb84350836)) (q (w 0x1a9407680f10eaa 0x10f43c4874f1702 0x2cf424e84990f3e 0x2d7c3ef46a580be) (w 0x1d3e02f85c10db6 0x18441cb83990e8d 0x223436b869f16d2 0x1c2c384870f1126))))) (q (q (q (q (w 0x126421e812d0d0e 0x281c54b86a50e9e 0xf0442f85810af6 0x1fe402f8863029e) (w 0xdb40718bc68d4b 0x150442e8849167b 0x20ea439c8730a72 0xdb45d5849d03ce)) (q (w 0x217442484bb1886 0x2da629485390a82 0x1844146839717a5 0x1a7c35f887901da) (w 0x224c4638a5f0256 0x1f5c3ea87130e6a 0x21445b485bb0fbe 0x217c34386a510e6))) (q (q (w 0x1fe402f8863029e 0xc0c164891e8d4b 0x1e541238bbd0556 0x1c24387888d0dae) (w 0x20ec29f879f025a 0x7440ed821d1092 0x26c32083e50542 0x95c222827f056a)) (q (w 0x19b434a869311a2 0x1ad430e861f0cc6 0x21ce02f85290d72 0x2c9c3c48a5f0835) (w 0x1af43cf871312be 0x1b6c1f787df0faa 0x17c4d089ab0b82 0x281c439857b0b02)))) (q (q (q (w 0x15dc3fc85810af6 0x53c352886706de 0x143a36dc86310be 0x180422284f50ace) (w 0x19b4349860b0c72 0x1acc35c86530cc6 0x76c1f288d10c3e 0x1b6c24a849d1076)) (q (w 0x217c2d781230546 0x53c352886706de 0x1d3c43146018aee 0x204a36dc57b0b02) (w 0x23445c6861f106a 0xafc0ed83e50716 0x127424c883b087a 0x21cc30086db092a))) (q (q (w 0x15dc2c0857b140e 0xdbc3fc886310be 0x18060a786a510ce 0x91410e8b650621) (w 0x7dc096870f0dae 0x1a0c166831717c6 0x74442446db86de 0x234443983e50a5e)) (q (w 0x1874222846f1736 0x187c12b82b50d26 0x14a435a86950d72 0x89c122474f90be) (w 0x17c54185b88ff3 0x21241f989529027 0x11142b3856d10ba 0x194c349860b0c72))))))))) (q (q (q (q (q (q (q (q (w 0x234430f86b30d72 0x20ec15f81db07ca 0x1d3c4098495093a 0xdbc30086db10a2) (w 0x218c02f86a510ce 0xc120a7c14f10be 0x76c1f24601911e 0x25405946a5857e)) (q (w 0x1d3e31c84448db7 0x2ed2409c38b10fd 0xdb425d8bab1866 0x2403a80b090e7) (w 0x155c60f8093094a 0x12ec5d588731866 0x21ce15f8b6306da 0x67c2b7845d0161))) (q (q (w 0x1d40c681970a3e 0x2a5c5048bb901be 0xdb443185af0d3a 0x223e4a18444833f) (w 0x308c0cf88671386 0x21cc15f836d0cfe 0x13dc4af8afa9413 0x37c2688bb90f5e)) (q (w 0x2a5c0cf866905e6 0xfcc2d7850f06da 0x67e43185db10ba 0x219c1f28c2b11a1) (w 0x89c51a81f7033e 0xafc1b68a0910ca 0x218c439885d07e6 0x6946188066833f)))) (q (q (q (w 0x12ac05880b5011a 0x17c0cf8b9b00f6 0x20ec15f836d0246 0x7144248857140e) (w 0x53c0da81bb038e 0x1184204414f90be 0x3440cfc4dd09be 0x73c0564873800a)) (q (w 0x110c04984a50ae6 0x26164c289d89413 0x21e254bc6950d65 0xa745ab4afb96d6) (w 0x2c9e60c8b77134a 0xf42572cae50259 0x187c3594b65987a 0x25e25b4c257135a))) (q (q (w 0x25e60fe834f0c22 0x91a5b5c8f50991 0x1a1c4f342218442 0x137c230844496ef) (w 0x1cec3fd4b8189ba 0x2f6a5dec2ff171b 0x2f4639c8bc78e22 0x28a45e9c3bd169d)) (q (w 0xd444f04beb86ee 0x27b41e649e18a82 0x16042bd876893db 0x16042bd879e97ff) (w 0x1a3c16489a6983f 0x91c4c483c89863 0x30de1fa89349867 0x16ea1aec35d0fa9))))) (q (q (q (q (w 0x1fc42fe4c3991fe 0x4923f8c5db044e 0x47447b41258e22 0x91c39b812a9877) (w 0x30f629c85ba8e6f 0x95a622c5410b75 0x3a2623c2bb056a 0x1e2c20d41818302)) (q (w 0x3ac20584fe9893 0x267e4cf85b69897 0x2c2626c0e50011 0x22341804c4f856e) (w 0x23741e94c518ef2 0x31360688c4c98a7 0x91a522c6dd1489 0x23ec2654c558626))) (q (q (w 0xbba62bc5bb11f7 0x130c0044815902a 0x316e38987fa98b3 0x31762dd88e50d7d) (w 0x30ea62fc6870d7d 0x1ec0cb4c61859a 0x319631f86ca98c7 0x319e30e85671179)) (q (w 0x31a615b80910161 0x31ae31f83bd0d95 0xbba57cc3b715f1 0xbca636c0e31452) (w 0x11e42df44d989b2 0x178a637c4970866 0x1022638c3ef0c1e 0x2f642df4c7388c6)))) (q (q (q (w 0xe4411582fe97b3 0x31de116830298eb 0x31e623a84710bf1 0x201431a4bd997b2) (w 0x2cc00b80b098f7 0x31fe22d844498fb 0x13d2156c2ad07a5 0xd2c3504c818b3e)) (q (w 0x321624484289907 0x16fa643c7fd0c25 0x322e0e28c89893a 0x2c40598017010d) (w 0x29460e08a50802f 0x7c2348187010d 0x323605680b304da 0x862647c67d1139))) (q (q (w 0x324635982750c2e 0x1ac2649c55d09c5 0x19f41494c958c2e 0x2d0c56542938752) (w 0x325e32786b09687 0x51a267c957099d 0x18dc4814c998222 0xec21449038cf2)) (q (w 0x327620889a29937 0x13b22dec8950b79 0x178a44ac5bb11c6 0x44427c45e38c1a) (w 0x1a1c4d9882e91c7 0x26ce2a0835710f2 0x13ea64fc61f0d71 0xf8a650c11112c6)))))) (q (q (q (q (q (w 0x52a651c7c30746 0x2252652c147006e 0x2d2653c9e70cae 0x12f42704ca980f2) (w 0x2b7e56f886a9957 0x17f23dbc3f30f6d 0x224c3fb86a30caa 0x12c443587bd0f82)) (q (w 0x1b32656c4110a72 0x18c0a14caf8cde 0xa745914cb181a6 0x32ce25d84fa9647) (w 0x13c265ac3f309a1 0x10411d4cb78822 0x32ee10e830a9973 0xd861b08aa313f5))) (q (q (w 0x1b8a4e5c9cb0b75 0x1f7465ec0ef01e6 0x17f265fc79f087a 0xd8457a4cc191de) (w 0x1b3459189ea86c3 0xf7a591c3b30d9e 0x24ba661c1db1546 0x257c5574cc58a02)) (q (w 0xa3c11d4aaf9116 0x33263c78436998f 0x1332665c55d0d71 0x15dc43d4ccd95ce) (w 0x334606f8b20999f 0x6860ce81a1031d 0xf4a669c4b71129 0x33561a78bd597aa)))) (q (q (q (w 0x335e28985170995 0x1d6266cc0f509dd 0x1372602c2df180a 0x17f266dc4db004e) (w 0x254a66ec7630fee 0x7c42e849538376 0xbbc1688bfa99bf 0x71c0934bfb85ea)) (q (w 0x2fee5fd84e099c3 0x338e2bf8393115d 0xb7a528c57f14a1 0x18fc3674ce5928a) (w 0x1b3c14f81b099cf 0x235e28388d699d3 0x2612675c4ad0ba5 0x3002676c3510a8e))) (q (q (w 0x26c0d84c018cf2 0x2c4e33c8b1299df 0x33c625d85031189 0x173a489c5931225) (w 0x16643674cf38942 0x12140d84cf58c7a 0x26aa67cc5d519ef 0x19fc27d4cfb893a)) (q (w 0x33fe1ba86b899fb 0x1382680c1d7028d 0x166c6774d038be6 0x34162ce86ce99df) (w 0x341e31e85ab0d9d 0x1aca684c56b0d6d 0x342e312869106e6 0x1fba635c69118d5))))) (q (q (q (q (w 0x121c27d4d0d8de6 0x118426f4d0f89f2 0x304c26e4d1189ba 0x344e62883cc9827) (w 0x243a68ac2af07a1 0x7ac2e94d178d0e 0x346e2ad84e29a33 0x2ca268ec1dd0ba9)) (q (w 0x10c27c4b298236 0x107c27b4d1f89ea 0x13fa691c11b1a43 0x10427d4d258236) (w 0x34a625385d69a4f 0x1022695c1e50ba1 0x24ca696c6170c3a 0x15fc68b4933844e))) (q (q (w 0xe2c04481b09a5f 0x107e20f84fe9a63 0x12ec28180d71095 0x34ce46883de9097) (w 0x347a69ac35705bd 0x1ae269bc6630cda 0x129c2e74b15962a 0x7ac1b681909a73)) (q (w 0x34f62ce85d29a77 0x32416884c30189 0x16542e64d3f820a 0x2a5e30b8a969a83) (w 0x34826a1c2910ca5 0x16344b24d21821e 0x351e67284cc9a8b 0x17526a4c66d0d61)))) (q (q (q (w 0xe4c1804d4b83e2 0x34762ce8d1c9a9b 0x2a826a7c4c11a3d 0x1e4c3be4aa18d0e) (w 0x1b1647386c49aa3 0x2d26a9c691160d 0x355e2558d5580f6 0x24726acca4b0251)) (q (w 0x7041e64d5b86f6 0x357e21484f49abb 0x24be06e8503125d 0x13e24fbc4c113ed) (w 0x7940a34d618982 0x359634183149ac7 0x295a6b3c6911929 0x32bc47b4a578cfa))) (q (q (w 0xea41854caf8776 0x35ae33a830e9ad3 0xbc26b6c55d09b5 0x7640a34d6f81ba) (w 0xe401d8ca09ae3 0xa8c1e54ca18d06 0x1a0c5494d738716 0x2f2e33e8bca9527)) (q (w 0x30526bac1e50285 0xeec18a4c158b32 0x18b44d88d778cfa 0x26c62fe85f9043a) (w 0xc0a6bcc34b0799 0xed45ae4d7b916a 0x2d7612b89eb1452 0x31626bec2bd056e))))))) (q (q (q (q (q (q (w 0x19fc27b84f90846 0x158c03d818e9aff 0x25fc2d989a69b03 0x360e1c986871306) (w 0x2cdc208823f0869 0x1154289843c9b0b 0xe5c1cc891e9b0f 0x14e434388989b13)) (q (w 0x362e0ef8ba29133 0x1f22404c1df1011 0x28b23e4c25706d2 0x3443724d8d8a72) (w 0x2ec5484d8f897e 0x15442608d449523 0xcde19b81649a8b 0xc02647c3b3191d))) (q (q (w 0x222c44680f5116a 0x364e19982569b23 0x365635a86b104f2 0x32023d1c7a305bd) (w 0x24ea640c67b0982 0xcdc0d5493b820e 0x1a1c1ab897c9b2f 0x30a63a38c2892fb)) (q (w 0x51a6ccc3550d45 0x141427b4d9b8a12 0x189c2fa4d9d8222 0x1b7c07c8ba09b3f) (w 0x23bc2784ba18e8a 0x279a477c411166e 0x17f26d0c54106a2 0xabc5b24ad195a2)))) (q (q (q (w 0x16546ce4b6580b2 0x2be63408af89b47 0x4b2484c90909d9 0x32840a44da580b2) (w 0x36a630e890c9b4f 0xbc26d5c55d125d 0x27c42764dad8cea 0x36be33c889c93e3)) (q (w 0x1d843604db18c6e 0x1b4c33684fe9b67 0x36de4af85fa9b6b 0x36e6343857f0d7d) (w 0x17026ddc5391181 0x75c6994dbd893a 0x36fe0db812c9a67 0x328c3e18b0f13a9))) (q (q (w 0x264e4c98634961f 0x2562651c6f305b9 0x252c4fe49598676 0x370633684e09297) (w 0x1cca6e1c6f30ff5 0x18fc5a3485990b2 0x371e24085d69b8b 0x26fa6e4c44b0a99)) (q (w 0x372e5f984710cae 0x1ba26e6c9450995 0x12412246e98a72 0x2c562b08b149b9f) (w 0x37460f784ad0ba9 0x374e25d8501102d 0x2ec26eac3751285 0x7a46c04bb1857e))))) (q (q (q (q (w 0x11062aa84409b03 0xfe23e7c6910f9d 0xc5c58c43f98a86 0x27860e089e09633) (w 0x2fd25b2c1c316c9 0x10fc5044bf584b6 0x2c8e33e8b229413 0x1a6034800300d5)) (q (w 0x21f2035c4bf10e5 0x19ec59348738a86 0xc003818090fb 0x14ac29b843c8303) (w 0x375e2ed89c8964f 0x340a6adc5651ab5 0x1ad435c8be70cda 0x340e071837b0ad6))) (q (q (w 0x13846ecc0290431 0x2f9c35c866d04ea 0x15ac071837b126e 0x20de02f883684eb) (w 0x216610082c310b1 0x1d6c3f7842f0bcd 0x17f442c8ddb848a 0x377610085db044e)) (q (w 0x176c1138ddb0bf9 0x1b8c3b588109bb7 0x104c20880f705f6 0x231c27584ed10f2) (w 0x1ebc26542fb9116 0x12c41f983f505f6 0xe641328c2885f7 0x1a8c2068411064e)))) (q (q (q (w 0x13ac43c86bf0d3e 0x255c44588c7104e 0x12c417d84c90f5e 0x1dae10482e085f7) (w 0xfcc408c9c10991 0x25141724ddf8962 0x1acc294833b0996 0x74c0cb4de18d62)) (q (w 0x156449b4b5996b2 0x1ec459b4de38d26 0x1fac6c285e68f63 0x1ebc3da895f0f2a) (w 0x36162ed84b113fa 0x35ee446888b1af5 0x104425c80ef09dd 0xb8468685e69bcb))) (q (q (w 0x37a628585d09bcf 0x37ae09388a710f5 0x197c35189ff156d 0xca417f4ded8cb2) (w 0x28842fd4329864e 0x37be14282831443 0x17c601485f10811 0x176c6f8c4110bf1)) (q (w 0x37d607a81289be7 0x37de30f83790d71 0x37e62ca85051ba1 0x16226fdc0ef09d9) (w 0x13ba2c4c7430f9a 0x130427f47cd8822 0x7340b24dfd8cf6 0x13226ffc1b10366)))))) (q (q (q (q (q (w 0x224c47c8543142a 0x380612d820a942b 0x51a701c7230415 0x23ba702c1050192) (w 0x190c36948ef81d6 0xb0c1a58d829c0f 0x371e6e385d09b07 0x382625385630ba5)) (q (w 0xf5a705c5011ad9 0xd3c3514e0d9102 0xab60e182ac9c1f 0x364a628cc510795) (w 0x63c0c8829b04ee 0x13da14dc1ad108a 0x6aa6c9c0370076 0x161448f4e1183ba))) (q (q (w 0xb1416f4e138b06 0x12a425184449c2b 0x386633884e09c2f 0x386e2df844b0b75) (w 0x217a70ec497123d 0x2270fc8410a06 0x1f2a710c0c701a6 0x37266e48e238e92)) (q (w 0x30ba712c0f51bd5 0x389e1e683d3071a 0x38a624b840d0865 0x271a622c1c11889) (w 0x8ac31883991b66 0x1a0c08b84f89b67 0x6640cb4e2b8986 0x1a4c2b84195832a)))) (q (q (q (w 0xb820ccc6b30d72 0x371444e4e2d8402 0x38be33786b09b8b 0x38c60f885050bad) (w 0x2a9655286591439 0x38ce13d8279032d 0x59214ac3190529 0x512061c0c30a4a)) (q (w 0xc3a292c10f1b26 0x19d433381110636 0x2a4e0888a929c6b 0x38de6bf842909ed) (w 0xe72381c0010e05 0x15e43cf424f849e 0xa14319439d8afa 0x36418c8b209c73))) (q (q (w 0x38f61d986d29c77 0x138271fc3ed1351 0x19cc19c4e4181ca 0x8745464e438cd6) (w 0xb0c07a83009c8b 0x8e611c86069c8f 0x3492724c2010491 0x15fc17d4d258846)) (q (w 0x1d7412342fb8d0e 0x271a3aec227138e 0x3e44d44e4b844e 0x1c4c0944e4d81ee) (w 0x80442c82429c9f 0x257c6ee4859844e 0x32e41874e518e62 0xfcc6c24cb9861a))))) (q (q (q (q (w 0x395602f81289ca7 0x175a72bc05f0491 0x261c16e4e5983e6 0x396e10082c30492) (w 0x101a72ec6790d95 0x742044e5f804e 0x398e07b84ec9cc3 0x3262732c5750ba1)) (q (w 0x2f40044c998636 0x157c2e94027804e 0x382e25d8e0a9ccf 0x39a62ae84bb19b5) (w 0x98613082650bc9 0x247a735c10b0285 0xd1c3a34e6d851a 0x21fc4354e6f867a))) (q (q (w 0x1de4738c88b118e 0x64c00f81909ce7 0x240648083ca9ceb 0x39de16282c71271) (w 0x2ea273cc5391421 0x247a73dc1c700be 0x375a73ec341069e 0x104456f4e7f87e6)) (q (w 0x3a060e383d095bf 0x3a0e34485310d3d 0x2b1e33e83bb158d 0xbfa742c22705fd) (w 0x3a1e4af8bcf979e 0x4441854e898e76 0x4744b184fe9d17 0x3a3608584f692c7)))) (q (q (q (w 0x326e27d8c9b0289 0x2b7a693c0451a4d 0x1f32747c88b12be 0x2f1c3ac4e919116) (w 0x3a560fb82e49d27 0x1fd4435865b1be1 0x15fc6dc88311332 0x3a5e2bf85b69b73)) (q (w 0xf4a74cc4b10991 0x22d43d64c399872 0x3d468b87ad915e 0x27fc4fe48af8726) (w 0xb7274dc69f13ff 0x26241244e9d8402 0x20ac1e54e9f87a6 0x3a8e01f84289d43))) (q (q (w 0xf9a752c3f30999 0x2b4c3a04ea7874e 0x3aae01282149d53 0xb72756c38b12c1) (w 0xb2417f4eaf858a 0x160431786be9d63 0x3ad62058bf09d67 0x3ade2cb85010b9d)) (q (w 0x3ada48ccbf51231 0x14c44124bf58abe 0x13aa75bc3f3104b 0x3ae620884b70b06) (w 0x30ba75dc9390bf9 0xaa41244ebd8dbe 0x1ea424f4ebf83fa 0xb540898a7e8f53)))))))) (q (q (q (q (q (q (q (w 0xfec2f34a7f897e 0x11442e04ec18406 0x3042761c4990872 0x14c36f4ec5871e) (w 0x17c21c4ec7825a 0x1d0411287549d93 0x1a2c1a286a09d97 0x35e60e38d789d9b)) (q (w 0x1702529c54114a5 0xe2c1e64ecf8a6e 0xe541c787449da3 0x3b5604e81b09da7) (w 0x24ea76bc4b11429 0x19542fd493b80c2 0x3b6e02e84369db3 0x1a9a76ec2271d1d))) (q (q (w 0x3e43aa4edf889a 0xf2c11e89c69dc3 0x3b9616a8a7c9dc7 0x23d23adc2010eb5) (w 0x345247ac9fd07e6 0x7f43a24d158392 0x13407981289dcf 0x3bae2ce8bca9dd3)) (q (w 0x3bb601e82970475 0x152e3a487cb0a95 0x1b3a3a4c59d19d5 0x1f2e31b859d0776) (w 0x8ba777c6110d41 0x3bc612282490502 0x2f745f1802501d1 0x3bd602681289de7)))) (q (q (q (w 0x1afa77bc36f143d 0x1b0277cc6b70d0a 0x38041234efb8726 0x10bc0944e01848a) (w 0x10be25884cd09de 0x2d3a77ec59d1bd1 0xb92612cc2506e2 0x3bba102c347040a)) (q (w 0xef444e4eef869e 0x3bf244ec6790c86 0xb243a24efd83a6 0x3541b6882c9dff) (w 0xc644a8482d863a 0xc644b4495181aa 0xfd420689a892d3 0x35a618d8d689e03))) (q (q (w 0x20b2781c36f07d1 0xea4187482d83c6 0xe9412b4f058636 0x3c1e187839f873e) (w 0x3bc24b4c2cd12d1 0xa9c3a047298e52 0xc740f88f029e13 0x7e41a382e49e17)) (q (w 0x3c3e346843c9e1b 0x181a788c25f0491 0x7e444f4f138c76 0x18942fa489f8586) (w 0x3c5e04680469e2b 0x1772782c67d1e09 0x177620684110ed2 0x1e7a78cc67d0629))))) (q (q (q (q (w 0x3c2278dc5430a62 0xd147574f098556 0x1e363c6849e9d5f 0x104421e872f045d) (w 0xdd41f2422f881a 0x3c76145808a8e5f 0x36c278fc4530d4d 0xc7417a4f21875e)) (q (w 0x3c9601e823a9e47 0x247419d8e9516a9 0x104c7804e958c2e 0xea450b4f0187da) (w 0xd4c1724f278cfa 0x1af42ff435383f2 0x3972794c2271c96 0x114c3094e5d8c6e))) (q (q (w 0x104c02884349e57 0x3cbe11385fe9e5b 0x2692798c2630491 0x2dc2799c6790c86) (w 0x96c3a54b7181ee 0x3cde13286129e6b 0x1d1265dccbb0489 0x1bac1ad4f398722)) (q (w 0x16266c4858886b7 0x8cc15b863b1791 0x3cf60ee8cea9e77 0x10ca773c6df1dcd) (w 0x211a23cc47908e6 0x10da79fc1d103be 0x4246574f41805e 0xef46734caf8cfa)))) (q (q (q (w 0x95a7a1c9ad19cf 0x365c0d84f45877a 0x1b4a7a3c1070132 0x248633782cf1242) (w 0xb727a4c34b0d4d 0xd1c3a24f4b8cb2 0x3d2c3514f4d867a 0x3d3e20984ee9e97)) (q (w 0x33a27a8c5db0bcd 0x3d0c5834ce9877a 0x19e41de8e069ea7 0x3d3e07c8f4e9c0f) (w 0x20e60e681d51071 0x95a7a1cf4311a9 0x64403c8f5582ae 0x95a7abc369032e))) (q (q (w 0x2b0a7acc3b70762 0x24448a4f5b81d6 0x3d7e0aa829a9ebb 0x3ac42788531261) (w 0x214e1c581b0909f 0xa52498c1011ebd 0xfd471f4f5f8d02 0x44c08c80089c7f)) (q (w 0x3d8e14686329ec3 0x95a7b2c4a10ba5 0xf2a7b3cf591416 0x74c4ed4f699776) (w 0x3db662383e49ed7 0x273a6b8c1091ae1 0x1e9c5984f6f8212 0x294429d88fa9ee3)))))) (q (q (q (q (q (w 0xd4456748fb8962 0x16c41d4a518d0e 0x4040838008959f 0x3dd62a984449ee7) (w 0x17542e88e090942 0x35666ac84cc9eef 0x12c42668a4b1141 0x36f60e48dbc9ef3)) (q (w 0x175a660ccc119b1 0x166c4474f7b895a 0x166c222488f8d26 0x25bc4478de89efb) (w 0x223e0e9886706f6 0x174a7bfc59b1ec9 0x1874222445f88be 0x3e0e35c86931f03))) (q (q (w 0x227c2c6410ca5 0x3e1e06480d91e8e 0x1112447c565111d 0x338c43d4f898b46) (w 0x71441d4f8b8afe 0x1c444e9842e9f1b 0x3e3e3af876511f2 0x6c2578c37b15e1)) (q (w 0x27fc3514f918522 0xbee29c82fa93ff 0x3e4e06a8a2905e9 0x1f124a6c94d15d1) (w 0x8b41834ae99c9e 0x9fc12b422d8832 0x3e563088e129c9f 0x1b02573cae70991)))) (q (q (q (w 0x5642224f978512 0x3e6e51884449f33 0x1b4a522ca450255 0x306c0954f9d8c8e) (w 0x33ae0f48cea9837 0x3e7e4d2829d1b29 0x2d5a7d0c795086d 0x20cc5554b5797a6)) (q (w 0x13ac3e089d30fee 0x2aae20b85850c5e 0x3dd25e9cb1310c9 0x16642224f758ac6) (w 0x16ac7c44fa38b1e 0x2b9e1f98ae69f13 0x103468b899b13bd 0xe547b4499b8b0a))) (q (q (w 0x3e960e1883a9ed3 0x38fa7d3c1550011 0x104c4d44fa98b0a 0x1c444ab842e9353) (w 0x221c3a887591116 0x27644e8887a885f 0x2b5c0044fab8afe 0x1efc4a284fc95af)) (q (w 0xd1c56e49458586 0x150c298891e9f5b 0x2fa65f486129f5f 0x282a7d8c59d195d) (w 0x12842224fb3876a 0x3ede25384449f6b 0x175c2e88dc70b22 0x3eee1db83149f73))))) (q (q (q (q (w 0x20ec3df849d1215 0x6d40f181ed1092 0x11147ba8d289217 0x3dde7bb85910b36) (w 0x339655b835719c9 0x1ee2217c0f5085d 0x28cc44349f393e6 0x3efe0ac818e9f7b)) (q (w 0x3c027e0c0930165 0x3e640d64fc38a56 0x15442b084449f33 0x3f1e1618d4c9f8b) (w 0x95a7e4c4270c0d 0x4246cd4fcb8c3e 0x3ce61c68f389f9b 0x15944248dcd09f9))) (q (q (w 0x191c7cd4dcd8a52 0xef436686cf0cce 0x1ac435a862306d2 0x188c7c446478d22) (w 0x191e34886470d62 0x15dc2bf8bcb10d1 0x14ec0dd8a5a9f37 0x3f462948e949f9f)) (q (w 0x376a7e9c709024d 0xb843a88fd592be 0x3f5e16182011ca2 0xb8444fc1ff113d) (w 0x257c79484ea9fb3 0x9ba794c88d1116 0xfcc4a44fdb8522 0x3f0c2664fdd8402)))) (q (q (q (w 0x222c4ab89bf0996 0x3f0e25887510eb2 0x9227efc9570f7d 0x104c52a4fe18626) (w 0xfc2134fe3844a 0x3f9624e8b16884f 0x1fbc3f287351fa9 0x3f562ed82010bca)) (q (w 0x1e727f3cd0b0745 0x235430685291296 0x285a3cec3f3121a 0x252e34886cb091a) (w 0x206a4a6c3f31299 0x172c50f4fe983ae 0x23422e5c36f1036 0x3c0c7f5c3e304d2))) (q (q (w 0x1a5416785ee9e07 0x1efa2f7c26904ae 0x7145064947928e 0x3fbe0e28da49fdb) (w 0x3f767ee865d129d 0x3fc607a8f8f1c8d 0x3f7610083f31fb9 0x38fa7f9cae90f99)) (q (w 0x32e27fac5850b06 0xc2a65cc30d1406 0xd4c3d242998532 0x3cc3dc86f31fef) (w 0xb0c7c783029ff3 0x25641eb4f8f81ea 0x12c47ee4ffb85ca 0x33361f98ccc9ffb))))))) (q (q (q (q (q (q (w 0x4a27ffc66b0d69 0x3ff442650019466 0x95a801c841063a 0x146c2225005812e) (w 0x243446a8467200f 0x36bc4a58643168e 0x119e68583a3142e 0x218c685c60910c9)) (q (w 0x218a801d0032013 0x78c575500b8c12 0x251c42483751082 0x251e25882010586) (w 0x3d6a806c1d71595 0xe7c42487770a76 0x2194806837306ea 0x21044a388511f36))) (q (q (w 0x8dc0044947a006 0x251c7f4884c9eb7 0x251e2f090031082 0x242c0f1853b1091) (w 0x206c7ee884c9217 0x17844a3886103e2 0x251e80188410962 0x17ba233c67908cd)) (q (w 0xdbc1f183e90522 0x251c80545ef83ae 0x2d1c1f2494790ca 0x400e1b988d09fd3) (w 0x376a321c6431b5d 0x8043b186d70fee 0x247429488c09b5f 0x1ebc3f28e7f10c6)))) (q (q (q (w 0x12c418d88511e52 0x15fc485500d8822 0x2bac25881f110c2 0x1743f8490ba01a) (w 0x2c1c5d888631076 0xebc1f282a30d22 0x104418d885103ae 0x1e76258879ca01b)) (q (w 0x1e741f18fe710c5 0x75c4858869201a 0x36123cec841128e 0x17841f98a1f0a52) (w 0x218c18e85ee9217 0x1e74426831d1216 0x33a22f7c841128e 0x3ca427588690aee))) (q (q (w 0xb7c07587511116 0x214411382c314aa 0x2344559479d8636 0x75c20884b10f3a) (w 0xdcc1b78b47109a 0x21044a385ef0676 0x1c446df88488bdf 0x164124873902ae)) (q (w 0x1a54169883b0672 0xa8c1ec8c47057e 0x132c5bc83d68f3b 0x242e49f88f91102) (w 0x20ec3dc87131fdd 0x212446d81db0f7e 0xf924a3c4b103a2 0xe9c4284ab3874e))))) (q (q (q (q (w 0x251c1f1838b1fe2 0x15dc2948de896f3 0x8641348c3499d3 0x16444664d8597c6) (w 0x190a6f4c1b10352 0x190e5a383730746 0x1e7454b820110c5 0x48c190884d188e)) (q (w 0xc844a383a707ca 0x17bc091884d16f2 0x2de65d8883a8f3b 0x218c485870b1fde) (w 0x2432485ceeb10c2 0x3c9c7c4890b0c46 0x89c7c7490b8962 0x3f3c7fc87be9e53))) (q (q (w 0x23447b64f8f8962 0x3f9e51982e49f9f 0x3f0e7e18fd1122d 0x2d1c379827f1fed) (w 0x13ac3ce87c50676 0x21847bb884901e6 0x3bc59583eb1f86 0x182443284111fe6)) (q (w 0x17c2588fdd10c6 0x1314285884d128e 0x3fd42f7812309ca 0x3fcc59580f301de) (w 0x17c30488650822 0x21342f78fdd10c6 0x166c67c479d8962 0x12c41f98d58928f)))) (q (q (q (w 0x342a67cc0f500be 0x3ed26acc0f50dda 0x2c542e885d50aa2 0x15dc2bf886111b6) (w 0x142c67c88631ab2 0xdbc09184e5098a 0x311a58ac5ef0f3a 0xe7c1f08d59952e)) (q (w 0x2f8c18b836f041e 0xb3440a8d851f87 0x2c544288d85862e 0x21823cec79d06de) (w 0x3bac424827f1f1e 0x242c19d8375168e 0x119c4328f2910a2 0x21342588fdd10c6))) (q (q (w 0x119c7f988649217 0x12c407a8cf910c6 0x60456c446780be 0xc5c5ee8b390526) (w 0x21420c0c8e106de 0x21a4485818108ce 0x1e742f78123098a 0x156435a418190ae)) (q (w 0x119e1da82568527 0x11122f7c2b71569 0x6440cb81590106 0xe4c6d78e4a8f3b) (w 0x13f44788e4a91c3 0x323a478c2c30726 0x242e1b4837d0c7e 0x292255acdcf0285)))))) (q (q (q (q (q (w 0xe4c4c183cd1056 0x18f480386cc95b3 0x187c30e8c8f0766 0x19f4348890d0d6a) (w 0x2f2e7c48bca962b 0x1ada423c1b9108d 0x3aea2acc6930ab2 0x2b725eec2c7058a)) (q (w 0x373e36186bf071e 0x3d123dbc2010f6d 0x10444994f29876a 0x13ac0798fa89e8b) (w 0x13be78084b109de 0x21a2780cf590361 0x24744868529122e 0x21847fe88630c2e))) (q (q (w 0x20ea48bc8650822 0x16dc0e4849518d2 0x14a40c1818b11fa 0x3e3e4b587bc8317) (w 0x3e3c7d4c3eb1d29 0x1efc42483690316 0x222c37988f90faa 0x3e6c43587c50f7a)) (q (w 0x104443081810962 0x182448b833b10ca 0x62e4268ffd10c6 0x7343238189028d) (w 0x2104434884901d6 0x89c499894514aa 0x214418f82c3085e 0x104448b833b0316)))) (q (q (q (w 0xf04258860910ca 0x21347fe88630302 0x1394262850910c2 0x1e943188df08313) (w 0xfac3048f2d10ca 0xd4c17281f70bea 0x1ed4379895f0f2a 0xd2426587b90f5e)) (q (w 0x1594434865d1092 0x243433585291b9a 0x6042588b07123a 0x62e7fe88630c2e) (w 0x230466b85850a95 0x1d64445895709d6 0xfac1f68e950ea2 0x10be2d7869d0962))) (q (q (w 0x1443798f0d0f49 0x10bc2668b2b0f72 0x219420881810962 0x359c13f88690c12) (w 0x218c0b3856506d2 0x6240c5833b1ffa 0x104475d442f909a 0x7fc4af860910ca)) (q (w 0xb146f087af03f2 0x1ab4265865d058e 0x60425885291b9a 0x62c7fe88630c2e) (w 0x2cac02b89388a97 0x197416382c50bfa 0x25ac6a384110fe6 0x2d5430483eb10ca))))) (q (q (q (q (w 0x1a541bf825904e2 0xf04258854b192a 0x3ff443186170302 0x10bc426818b0676) (w 0x3d643bb41898312 0x1640e18c088317 0x136026812a86ff 0x71c217c05f1885)) (q (w 0x191e342892c8a97 0xda412b86290d71 0x1ab61198fba8c53 0x1e9602f81b9187d) (w 0x13f2460c2710be9 0x1a1435849178586 0x24ce0fc82dc925b 0xb7a356c6810d59))) (q (q (w 0x24e616183931202 0x3f8a4a2c0610011 0xa7c7e44c3f81f2 0x2e1a14fc09b012e) (w 0x167c6fe4b878046 0x2a4e2818a929a8f 0x39a26e6c2cd1c75 0x7743a44de18a02)) (q (w 0x2fd60e98bf48e93 0x2f1243ec5a910f9 0x19f471e4bc584be 0x258e34189629bfb) (w 0x24826f6c5471bd9 0x1c7a349218cd2 0x8b607c822c9c77 0xa6a14fc297053d)))) (q (q (q (w 0x8ac6f7429b839a 0x30961d78c248457 0x376a427c2f7109d 0x104c1174ddb8402) (w 0x37be2218f86845f 0x31ca491c37b1245 0x13842f98bfb0006 0xbbc33786b70cea)) (q (w 0xdec07182f50ad6 0x9d6681827497f7 0x24c2681c4431c75 0x1aec4274931818e) (w 0x37be06a8dee909f 0x38ee50b8f331b29 0x2da26fac05f1be9 0x1ec47524e3d876a))) (q (q (w 0x159450f47b18962 0x87c7734e6986f6 0x1a3c4c08ec1129e 0x2602773c6590caa) (w 0x33342f4865d047e 0x15c371843d089a 0x1cec1f98b2b0866 0x1ed43f587950f72)) (q (w 0x89c3d8423f9d4a 0x1ae434a8fca9657 0x3d1e1b48f338d6a 0xc526d2c1c31b49) (w 0x3df27c3c6630cde 0x339c7a34f7d8b22 0x3a9443590089f1f 0x1c2c38488f91116)))))))))) (q (q (q (q (q (q (w 0x15fc258805f025a 0x21040c08f9b838e 0x21227ddc86910c2 0x21a40c4895111f6) (w 0x21444308fbb0302 0x223e34e888e91f7 0x21227ddcf7d0ba9 0x223e42081b9111e)) (q (w 0x3d6a7e4c84117b6 0x273c18888150192 0x21947af8681135a 0xb34276886b01d6) (w 0x37bc7e243118632 0x2cb44d6894d143e 0xc442bb810903b2 0x1c4c4458fc90632))) (q (q (w 0x178475287b90f5e 0x60425884c509ca 0xc4647d88510312 0x2536258886b1a15) (w 0x10446f284ef0869 0x25342c18d0b00be 0x1c24387888b0f2a 0x60426284e51f92)) (q (w 0x218c47d88690312 0x2c924a6c8410622 0xb3458382ed041e 0x194c49e8b2e9eb7) (w 0x11142fa84a10c82 0x32542b08551080e 0xde414a8b250cca 0x1e9c7ad89ad06ce)))) (q (q (q (w 0x185c4a683191b9a 0x624262831110c6 0x3d9a188c8fb10a2 0x389247dcf591636) (w 0x62426284e5111e 0x21a407a8f8b10c2 0x24f618881811082 0x231c3f58ee7121d)) (q (w 0x1ee43d787b50e76 0x219480583f31d4a 0x3dc2bf84b11e8a 0x21a44a6cf8b01f2) (w 0x2c6e18888610302 0x222c5b984ef1ef1 0x160c4508709111a 0x1394420893d111e))) (q (q (w 0xc441c98189098a 0x13be58d88690302 0x223e3dc8e890f5d 0x12542568b171075) (w 0x3df46f78444927b 0x9bc22382f30aa2 0x200413f8615135a 0x1b7c3aa87410ca6)) (q (w 0x3b040fb81fd0c1a 0x197416485e7199a 0x24f43f5869d0582 0xfcc75287b50f2a) (w 0x115c30a4b1783b2 0x80c00a8ebf0bd2 0x1cd43b6800100ae 0xa2458b82fe88af))))) (q (q (q (q (w 0x1b1c206862d0c66 0x13bc58d818913be 0x115c4028ee7118e 0x2dc43d7888b1e9e) (w 0xc4443483930e76 0x3a943dc87b50fd6 0x1a740c083f30962 0x15443a78b1688af)) (q (w 0x13a42e983010ac2 0x16142c1823f03b2 0x62443284570aee 0x1ee439d8b7109de) (w 0x3d3c43481810726 0x24f418887af1116 0x12c475287b50f2a 0xc445958b1b07e6))) (q (q (w 0x132c2998e3e847f 0xc1c44780f7099a 0x1044113822d1556 0x356c304884910ca) (w 0x624258823f10c6 0x21a40c083110726 0xcac0a841819636 0x2c546168c8e82a3)) (q (w 0x12c462b423f9832 0x227471e8db0860f 0x14a46b343118d22 0x2cdc47c88630996) (w 0x21ac3de87c10fee 0x12c41888865044e 0x6240c0823f10a2 0x1ec47a988628623)))) (q (q (q (w 0x15dc5898865044e 0x8fc42886910622 0x49a0c0c1890302 0x25dc38441898372) (w 0xcae0ac81ac8623 0x2d0a22bc1ff05c1 0x71c41e44e98636 0x197452a44ef8382)) (q (w 0x291230ac0f51982 0x1cca3a7c0590386 0x14a46ef476d8f42 0x20f67a28d0a8f63) (w 0x22762d583bd1f39 0xb346e68a391ee1 0x18c0a2493d8632 0xdec5ac8be692ef))) (q (q (w 0x3e441df49df8aca 0x2aae2538f7c948b 0x2c560e98f7d0ba5 0x1f0439d87f7179d) (w 0x2e0c12b4b178f8a 0xcf45e24b1b935a 0x1f7c17283d71d86 0xa9449f88810f2a)) (q (w 0x3024385870f0e26 0x2fcc4cb43d7825a 0x20d470d887f0d7e 0x2f224cbc6570fbe) (w 0x3cec7a34b25856e 0x8045314b2b8ad6 0x71c1eb4a6380be 0x3fea1ebc20100be)))))) (q (q (q (q (w 0x2cbe100893f1102 0x21240c582511e8d 0x2f6c09481b901d6 0x21842ae8b2f0e16) (w 0x2134431805f07ae 0x60434e832510ba 0xf5e42888410782 0x12e407788a9024d)) (q (w 0x2d0e25f8a7c9153 0x1e8a441c883024d 0x82610282e50412 0xf5a5acc93f1c19) (w 0xa045e243d78c12 0xb845378ec3058a 0x2d6436b87950fbe 0x1c2c3878713127e))) (q (q (w 0x80402f812d1812 0x2e0e438812696b3 0x2d625e2c64311a9 0xafc3974b598d3a) (w 0x6ec41d8849074e 0x218c5ac81b5038a 0x1cbe420884d0c12 0x215a012c02509c5)) (q (w 0x1cbe42883d70e5e 0x2cbc5acc70b17b5 0x21343048bcf90c6 0x21840c0885d0aba) (w 0x18ec14f82a097cf 0xc541f28673168e 0x3ac10e82a3074e 0x1ccc0948a6f0492)))) (q (q (q (w 0x80402f8b2f0e16 0x2134272860910c6 0x60442e855d0d02 0x1cbc4308be7036a) (w 0xf5c420885110ae 0x1a443e388bc87af 0x1f1e0488b468e5f 0x65a45ec47b1cd9)) (q (w 0x6c25f3c07501c2 0x315e2cd8c2d8126 0x2ca647c8cd0351 0x330604981b10902) (w 0xfa61f18fdb07d1 0x15fc27684b7132d 0x15542b38444999b 0xa4614882569bbf))) (q (q (w 0x3d340ab807f1c9d 0x38436f8191032e 0x3e843874def8016 0x2eb619f8bac9c1b) (w 0x38ea22dc45b0811 0x389634886790b3a 0x29c271dc3af1295 0x38944344a71819e)) (w 0xe2c6d888689c4b 0x96c1e94db19c8e 0x1a3c34705ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(10,15975186632399147565061),(11,515044718053547161499015979150),(18,8117540287062857785477),(19,108312298430598),(26,1612345298024325127),(38,1261025489527685127),(52,10201727113),(53,1026939476591943827),(78,113260906021007),(91,1270064574820999191),(92,15237379927543069720595),(97,116010960257179),(146,1932061834005889032),(167,1026920227353051161),(168,1270064577035599899),(181,10367484533577982648346),(182,9408947493957323702462),(192,16979255381),(196,1261043631738003478),(197,1040432681274671254),(202,8228238752157111845004),(204,76473265962750964663812252),(207,8412688192243149996164),(208,8228238735114278961292),(258,1387164214929825837),(260,93091014645396300466864134),(272,1333091881134915591),(277,13209264929289064030255),(278,3800421137435886804999),(279,27204041017110589860069415),(284,609138438938087850119729102982),(287,140204712583349),(295,4648863265240792809516),(304,1603336999258267693),(307,126034501461787381667758092),(308,1139511872942645421),(311,1139531664621707438),(314,139102516584605),(323,8191327264458147291268),(328,105015844151468),(329,1139548159376588957),(330,9076622342514455814294),(332,8818399452329718177942),(333,67103500263154165560295572),(335,9076838540038198648975),(342,11806208974138261053457),(381,4686035998007800537143),(387,3579091739247999885344),(389,855785096552431766),(392,1265541735216627734),(393,2892073),(404,1396149423549374502),(405,8191340761509778399382),(408,130870721258093759498174490),(411,981889732597473426),(419,11807303351597028188192),(425,169328347815965),(429,19345063877848428137775132),(430,1589840494832894014),(432,106115221397649),(436,139100905914525),(447,292760366474272785),(448,9298023808193998979227),(449,1135012671898681500),(452,19647332212727234408218646),(462,1783478785128718412),(463,106115691372716),(465,140200686117036),(473,140200551833772),(479,628940642424331266672850813070),(482,38388006895679902000398401),(491,9335092931777203462198),(500,9335043399330544681120),(508,1878069770868924493),(527,74357129229057803783684231),(531,117661570228367),(535,436900846270414873),(542,224306412503116),(544,139102919524565),(551,139103053660317),(555,169328347856901),(556,15385147562957692182545),(557,125358352932996),(559,8744770122915042140320),(563,140200551760044),(572,180326282944580),(615,1932094823381745732),(620,66801010733996155004666020),(628,1139516820879048857),(631,702645111263600673),(635,999917878962077846),(638,1387144422915194909),(652,129661795582611912733114394),(658,67103352950413652806238343),(677,436900846270685209),(684,1139540462795194525),(708,237713202851774116047855476780),(709,25568739353),(734,14056855885013754445856),(741,76472970819352132979196085),(750,3689794720588882346055),(753,1603411766250586180),(759,936844940499099784),(760,13691822245),(768,18740379517029239962648584),(778,31133049957879182753316889),(788,9335043405927480148125),(801,1148557008704118973),(803,139102985871421),(816,1878068121400131634),(850,106115624304785),(854,1040432131183337622),(866,38387453493361538668937248),(871,140203706269886),(872,125355399684228),(874,213856219611140),(875,3481897),(876,1950094376940568608),(877,62871780364736985262334088),(878,3449113),(879,222652312633348),(880,3318039),(881,224851335888900),(882,7748447747163028619411),(883,1878069770264739893),(884,563003285440004149),(885,213858904293420),(886,463922444504588310),(887,1391681010508931132),(888,216057927548972),(889,3547445),(890,1860020734655873062),(891,3318029),(892,3318031),(894,3481873),(895,3547409),(896,124826092160020613624643610),(897,1992356458997280194564),(898,139104060145843),(899,3350807),(902,2629913),(904,3514649),(905,3547417),(907,3318043),(908,3350811),(909,3416349),(910,436900847075721241),(912,3318049),(914,3252517),(916,118485651254122146397487110),(917,3252519),(919,140204712886445),(922,3547433),(923,1771058585455820980232),(925,3547447),(926,126035017979635242799349786),(927,213861052039244),(928,217707194990636),(929,216060075294796),(930,222105241501740),(931,224854020571180),(932,140202833838225),(933,2361444477154332344336),(935,2398355979149095649297),(937,29319919505397767626555414),(938,218254266122244),(941,238051045859381),(942,3800308532601191530504),(944,3137847),(947,1720480069539807342),(948,222657145061452),(949,1387164214124494853),(950,1337624619230134325),(951,7748194933777994114737284432904236),(953,360325355732672520),(954,3350847),(955,8523251547150365327510),(961,3547457),(962,3252549),(964,3252551),(966,14942295089804420415504),(969,3449161),(970,3481929),(971,360326456318148616),(973,3318111),(974,66498520984134821384265876),(975,217709342736460),(976,1878056574514593845),(977,93089501958331363569483780),(978,292766964349378585),(979,100615582834820),(980,3542180230654153293840),(982,115759333124481663594061846),(984,8153915791976446951432),(985,228700566265864),(987,3984951634066867372085),(989,186923621195844),(991,1531277205324840989),(993,869295895300382880),(995,1139516821281579151),(996,9335115471767049961629),(997,140203236532407),(998,1540287703248683030),(999,77078282130749907755303060),(1000,7220787912409933663545093641322532),(1005,3514721),(1006,14648255077280829849604),(1008,1013431976714764495),(1009,1148541614803321039),(1011,1711436584052072507),(1012,3449189),(1013,3481957),(1016,3800484181233130405896),(1018,3449191),(1019,3481959),(1020,1333122118241779720),(1023,66498890031610683836121220),(1027,1783486482179801134),(1028,1148541614467588280),(1031,19647258416744840498020384),(1032,3394583760616229994504),(1033,1720480069539577939),(1034,846777897163571333),(1035,9335065929974743187604),(1036,1026924081684349109),(1037,9335079428127295185056),(1039,1481701871268839432),(1040,9076798001594171441302),(1042,1531292598890307652),(1045,3137857),(1046,8412706195644597117081),(1051,10201726985),(1052,88520953921552),(1054,8449180796243803643959),(1057,689132662241525788),(1058,8191061518541202309262),(1059,8264843959344669401113),(1061,1139528917520195737),(1063,631405037375556232685008658455),(1065,999887088273965119),(1066,725165861937872960),(1068,463926290647785520),(1077,1540287703718486098),(1078,12618036870511105556559),(1079,139103053717532),(1080,2892057),(1081,14021056788617746849869),(1082,828761848849604741),(1083,9076653869361651949718),(1084,1720444885033271358),(1085,1540282755446382614),(1086,140204712845493),(1087,1720444882952806462),(1088,3416421),(1089,3468379737510031597590),(1090,28412966809682178847457288),(1091,169328817659957),(1092,9408812373322977894598),(1093,3383639),(1094,3383607),(1095,12581143367518601535526),(1096,2287643992258695602198),(1097,3416445),(1098,29319919527919614859411478),(1099,37783433354953239219109968),(1100,38388006945224996063715360),(1101,37783433323428041827393568),(1102,1148555360443424943),(1103,767561209891778574583108616198),(1104,1261055728110796825),(1105,140203706269907),(1106,3136320334185749331972),(1107,2810137),(1108,423386195876323347),(1109,28412966863725374375903249),(1110,13023973324872827199510),(1111,38388006882169101775986713),(1112,9664208945),(1113,689126068594417713),(1114,1540282755446104086),(1115,1130524467246309524),(1116,9335115471769868869780),(1117,1396149973036736534),(1118,33551012250551835888664620),(1119,9371810785588281720979),(1120,8707894651363545030829),(1121,9408839395470833500310),(1122,1148536666665402521),(1123,3383679),(1124,6936791011218812985484),(1125,1387154319325175837),(1126,981885336094474395),(1127,139104798736604),(1128,12953575596),(1129,7969862735735947444360),(1130,140204712886460),(1131,8302025742199402438809),(1132,463921344993206294),(1133,10805313600),(1134,3121473),(1135,192970331111500),(1136,4685936921013545001013),(1137,74357129233564152391721113),(1138,3137889),(1139,1724931989905735712),(1140,8302007694811517321352),(1141,3121461),(1142,1148555360443490497),(1143,5571380636553549897766),(1144,4685936901221664595997),(1145,1148519072331514006),(1146,13135613059886018633764),(1147,1148519072331612310),(1148,3416405),(1149,67102135271650004267352209),(1150,29319919527919614859722784),(1151,2892097),(1152,1391648023146627120),(1153,140203236270257),(1154,7932955736791659724950),(1155,3449173),(1156,115465033918161135642271766),(1157,1148557005885464733),(1158,140204713017532),(1159,14093884496543291547703),(1160,1724914395571945504),(1161,68010194893611054185111712),(1162,7010469897823791005838),(1163,1387144423049437213),(1164,63145550647117941295935112918241165316),(1165,84122639433780),(1166,139103590645948),(1167,3320765255823988736044),(1168,9408839381174900383916),(1169,1139511872942481555),(1170,9076626847213796114495),(1171,1139548159443738805),(1172,231453372358724),(1173,1148524020201029785),(1174,139104060407931),(1175,990910129817165977),(1176,8191345248616529993875),(1177,1387141674136125485),(1178,3394583752916427022344),(1179,1139548159443640477),(1180,4685765761687045447728),(1181,7969700589106596290695),(1182,9408870902524001067156),(1183,3416373),(1184,139102986543292),(1185,139101979771037),(1186,689131017068421252),(1187,8302007724501015724182),(1188,3136315825087020679204),(1189,1148557009710866622),(1190,4685909891720541642807),(1191,3726683702387559399460),(1192,1139511323186667673),(1193,3579051193653321211912),(1194,128150748948012475185659933),(1195,3514709),(1196,139102985756733),(1197,68010047053911997807755400),(1198,1013428677844189334),(1199,3383655),(1200,1720444883154198590),(1201,8191322751510926254246),(1202,9335052421375286984858),(1203,9335065933273479381197),(1204,9408663735840623763606),(1205,1878047778421571637),(1206,1148541614534819993),(1207,1139548159779184797),(1208,115465033918152339079282710),(1209,7932928714643804045462),(1210,19647332235249081842450464),(1211,65287897906426778783719557),(1212,37783433323425291303395373),(1213,1391681012522254396),(1214,14020097521897922011165),(1215,314474552304843223513463930918),(1216,11437553318590417354790),(1217,38385793119740276106379296),(1218,38388006873149807692054560),(1219,2531625),(1220,2629929),(1221,9371954918370892693659),(1222,628941247698974383220416757902),(1223,37783433305389451108974621),(1224,169330361204789),(1225,4649079455616703496238),(1226,4095636601008770613294),(1227,8762315416378687601646229107777568),(1228,3449175),(1229,38388006850642805812371511),(1230,1724930340168548422),(1231,3579091739247529984008),(1232,3579082725450534092808),(1233,3579091732649788833800),(1234,1148557009711120606),(1235,38387896201690914952200230),(1236,27204041026120539034501124),(1237,3579082725450399875080),(1238,139100905971886),(1239,3449129),(1240,59488125434957518210386168877912178758),(1241,38388006895683748747452445),(1242,1589839396126556220),(1243,37783433305410893599178784),(1244,1387141674270367780),(1245,1603349094557589540),(1246,828762948898160788),(1247,12618144956902162448454),(1248,187472101801992),(1249,139102919516317),(1250,11806488200064608370720),(1251,1396149973036736550),(1252,1603336999258325045),(1253,38387896215219308503482400),(1254,1603340847750471748),(1255,9076626847213997441172),(1256,3121495),(1257,3514711),(1258,106115557138606),(1259,74355948497810652302508182),(1260,1711437685778513980),(1261,869295895434494109),(1262,29319919527907518889558048),(1263,9335079445719279706260),(1264,4612235510912603635741),(1265,19647332235247982129479712),(1266,2398355985748044693536),(1267,37783433305411993916112928),(1268,1544788004811014176),(1269,140204578291884),(1270,37783433354935644885319712),(1271,37783433354935644281241632),(1272,28412966863738020437475350),(1273,187468880224264),(1274,2398355985746635202568),(1275,1108005919353659542),(1276,106115691421853),(1277,106115221553309),(1278,1531279404817883218),(1279,37783433323425292444385340),(1280,14021056788618216644668),(1281,869298094524981415),(1282,869298093920936096),(1283,118210453479478),(1284,76170591772475986719899784),(1285,8191210155471317213334),(1286,1261025489527685137),(1287,180324605132825),(1288,563000536660975669),(1289,945824577910268267328631742508),(1290,15385147574503101579341),(1291,1148557009710989502),(1292,846777897297813668),(1293,8117414171977224265868),(1294,562996686222671901),(1295,9335079442970970620085),(1296,108210298332287599078989862),(1297,4612235508165166907452),(1298,114861087508179586625601596),(1299,37782916814591228576940092),(1300,103915996954781),(1301,1711436584052219964),(1302,15385147558010427047996),(1303,9224371956933029675165),(1304,1148538865957093533),(1305,2531609),(1306,3800484180133618679816),(1307,3726656680786439381000),(1308,828761849185280148),(1309,9076653869361651695667),(1310,71333560125763489279221905),(1311,972895730703843460),(1312,180875367694404),(1313,229254349103172),(1314,628940642424331268322118254734),(1315,3579082725447983898632),(1316,1720444882952634419),(1317,2793753),(1318,154487088627780),(1319,1265559329550417942),(1320,4686035991410395062301),(1321,12987070831177568067609),(1322,26297162157928486757777430),(1323,1148555359906676919),(1324,238047824592932),(1325,3394583760613008416790),(1326,1148553160883396798),(1327,1261038134381191175),(1328,1139516820342235293),(1329,454892702778261529),(1330,153933775577093),(1331,1396146124611698710),(1332,1540278906014556182),(1333,153933775577110),(1334,38388006873149807557795872),(1335,1333121018595950600),(1336,8117526762517664342163),(1337,62870636653085369849487502),(1338,1927609366165815349),(1339,7674624745369370738828),(1340,8449599696438547349637),(1341,1333121018595950617),(1342,7748434238013413949587),(1343,117110270566547),(1344,1148553160883421371),(1345,194065949990920),(1346,1445708812874547232),(1347,29319845686888028522807328),(1348,7969822190145161576581),(1349,62870046267194771252543621),(1350,9076870067985174544455),(1351,8117553784115428565140),(1352,999887088206897294),(1353,999917329071923353),(1354,1585320401457348685),(1355,139103590383803),(1356,7674552683927042113669),(1357,1441187618913255441),(1358,972895731307806868),(1359,11806479192864883712025),(1360,572025877857476637),(1361,106115355779217),(1362,562997787881807901),(1363,163279624413192),(1364,162730942447641),(1365,15101321425),(1366,1612349146651058246),(1367,15237506057473788264470),(1368,1531292598621872157),(1369,869298094457880736),(1370,732916119748294632485666734116),(1371,1531292598487629853),(1372,66497856833787026402869393),(1373,74357239914028594649227462),(1374,9076811514592278274246),(1375,1603468391099310116),(1376,118209782145156),(1377,423388948346871830),(1378,106115557081245),(1379,140204511600823),(1380,1062975421308764229),(1381,869298094525046944),(1382,37783433323428591448727581),(1383,9663881225),(1384,31133455808773400576704534),(1385,1787959290313760772),(1386,1013428677844271264),(1387,74356280539203979342659716),(1388,38386863053417298511839264),(1389,66497856833789775383339156),(1390,38387490413869084560539692),(1391,13209409044479757443110),(1392,65288783476258500376731781),(1393,106115557138609),(1394,196264973246472),(1395,3984951637365872042066),(1396,188567922065416),(1397,106115490054304),(1398,1013428677844263072),(1399,8302021240249377882269),(1400,9334881263145278742681),(1401,74356059178275094828277920),(1402,106115490054289),(1403,8781505959783715618961),(1404,1040432681274720431),(1405,38388006895683750760792096),(1406,9224227824150620029085),(1407,9408708773487305965734),(1408,9076811516241478590614),(1409,846777897163235461),(1410,8117414171977224265876),(1411,139105000005820),(1412,102765373077730827700969554),(1413,9334921797192333394068),(1414,968391031027835033),(1415,1148524020201070752),(1416,1022420481855627428),(1417,140204511650014),(1418,1013430876397731997),(1419,12654930343813439741990),(1420,106115154485408),(1421,1139531664151920812),(1422,14020088513048594579485),(1423,9298023808193663434908),(1424,8449437547608159715461),(1425,9408839377876499710124),(1426,1071957328373530769),(1427,1837521980522930254),(1428,9408852906269715611783),(1429,9335092949921226268817),(1430,8191183131675536392342),(1431,1878140147599188021),(1432,9408668240540769550486),(1433,8301827554674377588872),(1434,66497856797758229383905413),(1435,1612345298226176038),(1436,1148524020133961878),(1437,8781650092566125265041),(1438,959372835784401053),(1439,6494006103054195196039),(1440,1013416031379914924),(1441,7859114702455671259283),(1442,7121289990348714803263),(1443,139101174472878),(1444,1135011022027219100),(1445,7969952822021810364549),(1446,1720444885033402430),(1447,1148553159809417388),(1448,140200014946457),(1449,1130533264211607716),(1450,9335115476717939490980),(1451,140204243140780),(1452,27917549593),(1453,9261373529272213880982),(1454,1148517422460141725),(1455,130868544510761265497579528),(1456,968371786755506323),(1457,118209647976595),(1458,35738288857105),(1459,1842126182913671193),(1460,1139548157161939118),(1461,107606942186586264648056868),(1462,4685909893919564873760),(1463,12987079838376621506589),(1464,1396163717401862163),(1465,1396149973036507155),(1466,12987079838376621940768),(1467,38388006895683750760775712),(1468,140200686092304),(1469,869298094457921700),(1470,38386973864503724162400288),(1471,1148540514956067020),(1472,8043753310768959438996),(1473,194065949990934),(1474,231449345335304),(1475,108313439338637),(1476,1612345298024710199),(1477,1477236207812411397),(1478,2941239),(1479,38387896201692564689485856),(1480,8117540287063797440669),(1481,9335025395928627847325),(1482,1139532216055480524),(1483,1148557007496265916),(1484,8117540287063797440645),(1485,14967038156),(1486,14094708658021262041135),(1487,1477236208819634201),(1488,6287762396230307239056984519098372),(1489,1148524020469465248),(1490,7932969250889076744342),(1491,12987070831176964505632),(1492,2398355979149968146440),(1493,564567156693471044646867304605),(1494,1819489987679600669),(1495,972895730905170070),(1496,140200686092433),(1497,9408965508355497582782),(1498,995412629463335069),(1499,995415378712182941),(1500,14429642884),(1501,1720444884831576111),(1502,1616826354777866278),(1503,1148557008100319415),(1504,1148524020469465245),(1505,4575283472122811891761),(1506,1148557008704340161),(1507,28789964825),(1508,8781474434586324025489),(1509,140204712755383),(1510,1148539963723669685),(1511,9335079442961909678105),(1512,19931594777),(1513,140204511576166),(1514,940931148534558564588571697184),(1515,1148553159809441964),(1516,108211847827261846859669536),(1517,18790744089),(1518,886396201584064473090490728452),(1519,1396220891536703526),(1520,1783478784793124940),(1521,1139516820879220900),(1522,968378385771675814),(1523,66498779238544706290983045),(1524,4021840609816753848364),(1525,9408947485158680207517),(1526,140203236507838),(1527,990910129817288852),(1528,180325276237849),(1529,115465402853049207104331808),(1530,1013428127954239645),(1531,11806488233050628382752),(1532,1477234009393643528),(1533,1139527816062607517),(1534,1139541013154799748),(1535,1824027674583752780),(1536,1148555359436914878),(1537,1333121018260299781),(1538,2213848007115335213078),(1539,154484605239304),(1540,216192575470772232),(1541,115465402853036562720612384),(1542,8117535783463230546077),(1543,14093884496543492988990),(1544,1720444884026376251),(1545,623989487689483388551901184148),(1546,1148557009711014095),(1547,140204712624301),(1548,140204712566957),(1549,2951785314162053398536),(1550,732934859205438427042565881864),(1551,1783495277937418316),(1552,932341890627543180),(1553,127008023109777),(1554,1148553159809441949),(1555,4021840617514677665836),(1556,4095636594410358423596),(1557,76471494859125663271723153),(1558,8191286718314249896081),(1559,222105711362097),(1560,4685896367176019271718),(1561,19647332235245232545071112),(1562,869298094457921712),(1563,3394583733124747821061),(1564,29319919527907518755242016),(1565,1148536114828992690),(1566,12987070831177568526368),(1567,391858251249369095),(1568,15975452393708987047968),(1569,3579091732647238639624),(1570,12987070831177568362525),(1571,12953534641),(1572,14462706768234515324934),(1573,9076798001593969074199),(1574,117110136283270),(1575,7674633752568625479820),(1576,19647332235249081641205782),(1577,1715907196182986784),(1578,194067023839240),(1579,8301967182756507205777),(1580,118211661054084),(1581,2941209),(1582,38387896273767753061204000),(1583,1720444885033402462),(1584,1148536114828992693),(1585,66498484090639526938181777),(1586,1148555360443285679),(1587,140204712829133),(1588,936844940499099788),(1589,140204713099439),(1590,7859141737249454276765),(1591,12987985061900917964832),(1592,1603350193599430733),(1593,130307430326404),(1594,11437445232199360462895),(1595,11437445226701466550279),(1596,1612345298024800335),(1597,1765480330611507246),(1598,7674638256168252850309),(1599,119860794867909),(1600,1148538315999994054),(1601,14020088513050138124341),(1602,131407076188294),(1603,1747456585514975276),(1604,1585320401456857105),(1605,1585320401456799761),(1606,66800826099900788803485832),(1607,539799287857172058024212349070),(1608,1139548157296025732),(1609,9335065929974743072916),(1610,139105000005852),(1611,139104999932113),(1612,65289927228437014676447380),(1613,40878426359450087458638480498427609236),(1614,31133418946813199999303688),(1615,139102986404013),(1616,65289927187904617560219783),(1617,1950091627557437476),(1618,7969822190145161560199),(1619,309514329740872988338164072470),(1620,62870636653085369849487496),(1621,990912328840544404),(1622,309516143240291881925116133414),(1623,1148539963119689881),(1624,55616491367525793297211525),(1625,9076770979996407218326),(1626,186923755470933),(1627,1540287703718486038),(1628,609136019684333936175444582578),(1629,89467521242993515374608392),(1630,1842020078028251140),(1631,846779399948766841137961050116),(1632,62568921720526574835605640),(1633,7121298999747664085137),(1634,1013430876867567764),(1635,126455716831366),(1636,226504764604424),(1637,1139540463198052540),(1638,8762847738151551168705753575063574),(1639,1540353673946374166),(1640,8449437547608159789189),(1641,29319919527921814218211350),(1642,114859759342597481028755488),(1643,186923352809557),(1644,12617964804669589348377),(1645,990910679573217413),(1646,1400676115538296870),(1647,8302034753247350628505),(1648,1261061226339966998),(1649,103670074941846170930438166),(1650,4612068869479248314397),(1651,17114579119),(1652,68009973514637530899406941),(1653,1013431976714281105),(1654,38388006841624610300231709),(1655,8301967182757513920662),(1656,140202162692249),(1657,8302034753247350743200),(1658,140202833731774),(1659,8191295734861366821014),(1660,454911396824932377),(1661,3579082718850914066440),(1662,8523368657784919343254),(1663,1139540462862344349),(1664,7969862735735947444372),(1665,8191286701821307068551),(1666,140203706294462),(1667,17114456254),(1668,9335178530960543547549),(1669,1876070),(1670,2924853),(1671,9076770979996205965462),(1672,972894631594926228),(1673,19647332235249081641074710),(1674,1441205211435089937),(1675,14093884498192558989367),(1676,8302034753246813757597),(1677,8302007727800557535380),(1678,1148541614534819985),(1679,9076798002144061571207),(1680,8191327264457945718919),(1681,999917878962151559),(1682,9076838537839242788999),(1683,9076770979996205637767),(1684,1013430876934611104),(1685,8302034753247350333593),(1686,139104127328388),(1687,115457101809195093984813111),(1688,999887088273317903),(1689,7121289990348714901657),(1690,1387177408264028189),(1691,1130525566757953671),(1692,8302034753247350726816),(1693,68010194790009567702106260),(1694,1148541614803255456),(1695,968373436022988947),(1696,9408852908468806017232),(1697,1071986467646464175),(1698,1139534415481462938),(1699,1148538315932745878),(1700,139104060408019),(1701,8302034751047790502041),(1702,11437553318590417354774),(1703,9076798003793396162695),(1704,2695489),(1705,140204712960188),(1706,62871706577752443885592712),(1707,7563957791726800871560),(1708,1139536612759666865),(1709,1139536614907093149),(1710,11806353092076257116189),(1711,609136020754362200886062203014),(1712,9076798003793396162710),(1713,68010047175511386971357332),(1714,7932955736241568268438),(1715,140204712960220),(1716,9408708772936409096342),(1717,9076748448252428738710),(1718,9335065929974743187652),(1719,7859141737249454194841),(1720,8302007711856162185364),(1721,1441256895997812796),(1722,68008866462291280396451976),(1723,1148518522240155798),(1724,96718677692073663508422681),(1725,15237433991081509568534),(1726,1148517422661345425),(1727,8523395679932774531204),(1728,8301958157414907936913),(1729,38388006895667805359087654),(1730,1139516821214781621),(1731,1837528577726980174),(1732,38386715538020300621275180),(1733,1148541612991152304),(1734,15385147560759206117436),(1735,959366236768223379),(1736,15237433991081979469849),(1737,999917878961578119),(1738,1139548159443722414),(1739,549711270947254737214635131022),(1740,14020088513049064284205),(1741,554661822953447983371139596436),(1742,8302034750497363517593),(1743,8449626711987856973988),(1744,37783433305411992103944221),(1745,9408852905718818726041),(1746,153935990169617),(1747,534855083523314630902685024391),(1748,140204712763580),(1749,9335065929424987136153),(1750,950360688592978068),(1751,1400676115739500597),(1752,767599297437989659172065943577),(1753,4686022490505305563183),(1754,631423777755100336306609701014),(1755,1860047126156558374),(1756,4686036005155699957847),(1757,1531292599292977237),(1758,1585320401322909713),(1759,1261023840260202504),(1760,1130524467044843668),(1761,2941237),(1762,9408979023550479843517),(1763,1013430876934627488),(1764,307037240588872628475169177628),(1765,7748752081750438496603893685411872),(1766,1031424932129742981),(1767,7748194942240954539450896461865004),(1768,1013431976445812881),(1769,1139534415213011092),(1770,139101979811997),(1771,1603338098971279413),(1772,125357547421861),(1773,13209201878897367900213),(1774,1612345298225913909),(1775,139103053717710),(1776,1139534415213011077),(1777,139102919237789),(1778,1540287703248216083),(1779,3726683693039764258852),(1780,557130448407167381872800088206),(1781,3468379745756368805910),(1782,562996686692442141),(1783,299483877399302814987216626358303240372230),(1784,1612349146651181143),(1785,1612349146651205719),(1786,153937466810393),(1787,139102986346669),(1788,1148541614467260561),(1789,12617996332616565071891),(1790,9408965508355497320620),(1791,549711270910478341008260219022),(1792,89471284000410157895974916),(1793,14315123789751604518916),(1794,65289927187903518518485139),(1795,1148555359436914863),(1796,1013431975707672733),(1797,1139534415213011140),(1798,154486752985096),(1799,14020088513049064382509),(1800,8302034716959037333646),(1801,38386900045993434027507756),(1802,169328817692725),(1803,123709689569425),(1804,1022438075987951764),(1805,1585320401457225760),(1806,29319771904421380357472300),(1807,119311306506264),(1808,86321931657350),(1809,191870819483724),(1810,1139537714419040382),(1811,14906410399176231149600),(1812,1477234009930588228),(1813,999917878961954963),(1814,169331569106994),(1815,139104060407987),(1816,8302025743298779947161),(1817,8744747577974843482260),(1818,7933050317332106633369),(1819,67103352950438941372235908),(1820,1648378493358686257),(1821,1148557009710866625),(1823,3320796782121629925382),(1824,8117526774614708363397),(1825,1022421581635739802),(1826,9076870067985173766183),(1827,11437373172956055117849),(1828,1333121018596032520),(1829,1396172513494884405),(1830,27204041026120537960800260),(1832,1337625720956313653),(1833,463926293131092053),(1834,18790686742),(1835,162730942431257),(1836,8302025743848535761041),(1837,3726512549107098583048),(1838,140204511649982),(1839,116561924366485),(1840,125358017388681),(1841,12617996332616565317651),(1842,5111724360241326109880549926764700),(1843,8302034749398522790045),(1844,9335079445719481229469),(1845,7932928701997742456968),(1847,1842007985816510510),(1848,15237582618667923464254),(1849,11843381709105365966910),(1850,8117414157133615939717),(1851,3800267998004917886980),(1852,563003285440045109),(1853,3578961118363514093593),(1854,37782252628212986168188974),(1855,1603338098971418677),(1856,11806353092076257017881),(1857,1711436585126027349),(1858,1396172513494884402),(1859,124833028320445410897748006),(1861,7932955736791659626649),(1862,999917878962077849),(1863,1860043277261791270),(1864,1860043276791988246),(1865,20736901145),(1866,11364333886019655467061),(1867,12987079838376689066064),(1868,1531274456680013892),(1869,37783433354955438108090450),(1870,1387164214594281522),(1871,2398346971950579187720),(1872,1724914395572043824),(1873,126457663250575),(1874,186923755413586),(1875,869295895434625184),(1876,17531453733450004876681220),(1877,98967590576277),(1878,1720480069539602523),(1879,1387177408666705956),(1880,1396149973305188390),(1881,14093884496543895789647),(1882,180333262274585),(1883,1531292599561445461),(1884,1540300898462031959),(1885,886396201584064475838799822852),(1886,2398337965299872088068),(1887,1333121019401314312),(1888,1603336999258464261),(1889,12987985061900783452168),(1890,1720444884026400827),(1891,14943123725194264461318),(1892,180325276221465),(1893,17531453733450005816164356),(1894,1711436585125765173),(1895,12986944723789992796192),(1896,1441256888481579040),(1897,1819524072808636460),(1898,67102983902946036691419280),(1899,15385147574503235821645),(1900,1612356293946564646),(1901,180325276237841),(1902,1860043277261791287),(1903,14020088496555651866684),(1904,14647106637931078631428),(1905,792375319292019495444658167845),(1906,7748456756011550802067),(1908,153937466564615),(1909,140204712927415),(1910,15436406927),(1911,14020088513049668362285),(1912,89471357796394751366332422),(1913,626461740068109465145184551058),(1914,153933305790471),(1915,9335079442971306164405),(1916,945862663279975253389777682526),(1917,14093884496544365289527),(1918,77077323026175359179792536),(1919,1819484489450373164),(1920,8191178622027588354190),(1921,9334921799391558148256),(1922,9408708772937214402710),(1923,74356059178275094828253334),(1924,217707195015185),(1925,9335065917328211706009),(1926,169329153187885),(1927,1837538475210555468),(1928,1333125416105574408),(1929,9076838540037124907174),(1930,9335083949869669654692),(1931,7305658333200229924999),(1932,9408695262138332397718),(1933,1783494178157273166),(1934,1216014784571498502),(1935,14020088496555383365692),(1936,140204712976577),(1937,7121289988698641997972),(1938,126455515504783),(1939,1148557008100139191),(1940,17114325164),(1941,1639370194458026028),(1942,180325745983495),(1943,1612349146650951735),(1944,1333125416306974728),(1945,139102986404014),(1946,2361444477154332286992),(1947,1639370194458083389),(1948,1819489987813892140),(1949,127005875363985),(1950,123709958094993),(1951,106113677393948),(1952,1477224662940442631),(1953,1148557008100360373),(1954,4685936918815998222391),(1955,139102986289309),(1956,14020088505352482988085),(1957,114859316620739711664037924),(1958,1819489987679658030),(1960,1603338098971279396),(1962,95669055627419),(1963,76472675441732034132869265),(1964,12819292332),(1966,57430433499270498303000721),(1968,12282159236),(1969,1648378493358686271),(1970,1013431976714690720),(1971,67102135280663800793243798),(1972,115464222261428487545389103),(1973,1013416031379972253),(1974,869299194305134752),(1975,9076626847213997465748),(1977,10268893316),(1978,123709890871453),(1979,123709554950301),(1981,1013430876934242449),(1982,15101321420),(1983,123709823770784),(1984,139104127500494),(1985,1139548709199659196),(1986,1062963875161702575),(1987,1130507972356915350),(1988,17114587340),(1990,79171347030041),(1991,1148557008100360349),(1993,6789217066326187810969),(1994,2576175537620538743601358491303982),(1995,14093884496541143916583),(1996,67102983966009075858382998),(1997,4685909891720541642777),(1999,77078356178969068593447103),(2001,140202833862860),(2002,79169199546393),(2003,86322065752196),(2004,11364333886019654426677),(2005,314474552489432276285918773270),(2006,2576140873485644109581607389052981),(2007,37782363340203724858834988),(2008,1148541612387131545),(2009,9408839379524223475862),(2010,123709689569484),(2011,123709689569486),(2012,123709823844512),(2013,1013428677374476448),(2014,154485410684981),(2015,8117553768722064375948),(2016,7674777876553801015432),(2017,1139536612759625909),(2018,139103322218702),(2019,11437553318590417379350),(2022,554661822953447996015993102484),(2023,869298094659174560),(2024,11364333886018044010549),(2025,226501543010326),(2026,486445391383289909),(2027,56631627276341),(2028,6288309586581752468477132283199494),(2031,1932097572160815133),(2032,194067023822856),(2034,180326417072145),(2035,154485410668580),(2036,9334921800490532847776),(2037,76471679380615644350652576),(2038,1261061223655587857),(2039,153938137653265),(2042,38386900045998382567800838),(2043,11363464594522871406598),(2046,55531176370229),(2047,139103456428220),(2048,169876224393224),(2049,139101174489277),(2050,102266125279367),(2052,835684),(2053,1892452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755541,get4 s2755541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c244468fc71b61 0x1d943888df49b63 0x15747e38e249c7b 0x3d471e818110ba) (w 0x21846d88ce09c4b 0xf5c07a88571c4a 0x38961b18c469b63 0xe2c46d83e907ce)) (q (w 0x16bc1e08e3d1c8e 0x38f60c0885d0aba 0xe5c27684b91fb1 0xb0c18182250afe) (w 0x2f144a58dde9c9f 0xe2c72788690cf2 0x24fc446888b1c8e 0x217407a870b0e12))) (q (q (w 0xd84424494b8302 0x49c7f681bb1076 0xc8471e88611296 0x36c41eb80f505ee) (w 0x9221b0c841109a 0x193c71743d7855e 0x252e1ff84448c9f 0x26a25e2c2331e8d)) (q (w 0x26a621c843707de 0x24243ee847b100d 0x104c44247dd89e2 0x7ac1f44807809e) (w 0x1ca600087289b63 0x38f605486ff0fbd 0x201a026c0f30099 0xa3443f480781e6)))) (q (q (q (w 0x1f763ee890909da 0x15ac34984bd145d 0x393e7da8b149c8f 0x36c25d0c1f91741) (w 0x1d844b84db186ea 0x15fc1c98fc719c6 0x222c46387dc99c7 0xf6453988d08fbb)) (q (w 0x1c240954e6d83ce 0xe3c6174e898fba 0x252a773c3d3079a 0xb0c5d04f4f897a) (w 0x3d4e48589429743 0x1024011801d0159 0x3d7e25b84ec9eb7 0x12e47314f718b06))) (q (q (w 0x3d5e0e78f569cc7 0x386c2df8b6f17c1 0xe6410f89c697c3 0x37a60468de89ef3) (w 0x1114545848f0b9d 0x138c20080231c2e 0x2a2e28384dd097a 0x3eda7c5c08d0159)) (q (w 0x3e462eb8dc70882 0x7647cec5070aba 0x1dda7e3c3611f43 0x75c2744777873e) (w 0x1a5430f8fce9f93 0x21827e5c6b50d72 0x10246b64fc79f8e 0x261e4c382e49f9f))))) (q (q (q (q (w 0x3f6e0a480490492 0x2172564c60d1591 0x3a727e3c1811f8e 0xb0c74e49019202) (w 0xd2443786b49fbb 0x1cec725486f8676 0x190c71d8b969fc7 0x3e2458946438cf2)) (q (w 0x49a71dcc670d22 0x6ec6024fbd9f7a 0x6c2602c2c301ea 0x190404d86530902) (w 0x5927f8cddf0d5e 0x25c0d881a90a46 0x336c26e80cb0012 0x356442c88628a47))) (q (q (w 0x22d416f4ff38546 0x1c2c384893f1116 0x1c447f74ff9824e 0xb945e487591076) (w 0x218c42882010466 0x18ec4208609180a 0x12040b281ae9793 0x3fc404d86530202)) (q (w 0x4062aa8ddf0d5e 0xfdc206852f1351 0x12747f284370b72 0x30c0d4455580ba) (w 0x87418180eb0a46 0x6fc2aa45238542 0x148c04886af9076 0x222c3ca87db1cc6)))) (q (q (q (w 0x1d443ab8759111a 0x40430488631d3a 0x75c7e488510586 0x311c31d88d11792) (w 0xdcc1b18b471092 0x21a42bf833b06ea 0x15ac0e88fca8203 0x11fc68182388a47)) (q (w 0x194c331866b0902 0x23441d5861f0d66 0x18e47e481d707ca 0x92418985b88473) (w 0xeae32d84ea8627 0x252c7f28cc11075 0x19b434984e107d6 0x1e3c74e8863192a))) (q (q (w 0xb0c1138e8f0ea2 0x6a44c581b09353 0x1abc5e4c0911982 0x222c3ca87db1cc6) (w 0x3a743a887570eb2 0x26a4432860910c6 0x4dc0a0813d1fe2 0x21244688c4707ce)) (q (w 0xdd41b98363168e 0x15fc2d784e50676 0x214416181d710d2 0x1fdc56f46af9f92) (w 0xe2c7258b170ec6 0x10447f9822707ca 0x80418949a98afe 0x218c0df849d00ba)))))) (q (q (q (q (q (w 0xa8c15f8d591076 0x377c4d488650472 0x148c7e588490a52 0x75c7e488510d5e) (w 0x3c4a189c8690afe 0x37dc7ff8b1b0cc6 0x17d2357c36f124e 0xed468344d989b2)) (q (w 0x377c7c18926876b 0xed412b49a986de 0x3e247a18ce71bbe 0x2c2a1dacc671832) (w 0x2b7e0eb831d01ba 0x1aba585c36f1b09 0x1f7c10e85b90a52 0x4ac38487131af6))) (q (q (w 0x1254252847f106e 0x12e42aa45b981ea 0x1c4c45587950fbe 0x1a94095883b0e1e) (w 0x187c43188d100be 0x15560dd86530c2e 0xe8e1b983a31b89 0xb62311c6230889)) (q (w 0xb6633b84e1017e 0xc34187821d11dd 0x1c2444588b48d5f 0x23be706812c906f) (w 0x4b2602ce9305c9 0x37161a48d859fce 0x10da6bdcd7b1fa5 0x196c66e481f903e)))) (q (q (q (w 0x197c52aca550606 0x7c47ce46158c2a 0x15741ee8f9099bb 0x343668682e487bb) (w 0x3d94706c48d0ca5 0x3aac2704e638942 0x311c7c24e938bea 0x2c4a1b1c363168e)) (q (w 0x205410c4eab8b1e 0xdbc1668be3062e 0x3e0e2d58ce69e27 0x3e161e088db1f95) (w 0x1974164823d0fa1 0xc042c285830792 0x22044468d910f02 0x180438587090e22))) (q (q (w 0xe4c07a805f0256 0x80c1fb85e6847b 0x1f465a38f328bcf 0x341a291c3750a45) (w 0x3d47de4f33875e 0x28360db8a0c9f23 0x3f3e2ae8cdb1f9d 0x89c20880f50c29)) (q (w 0x141c0f88dc68c2b 0x8d421086069fa7 0x2ec07342358c8a 0x6e41008dc48c8b) (w 0x18743368fce9fcf 0x15741ee8ccb0d6a 0x188c6a48d6c87bb 0x13a2311c55d1296))))) (q (q (q (q (w 0x37dc58d44e983e2 0x35b625083629a93 0x119a7e7c03f0361 0x1d0a233cd071f06) (w 0xadc00b4fef8932 0x9fc5d64ff184a2 0x1da46fb8b1b1c4e 0x386c24b85290a5e)) (q (w 0x2c6e0e085bf0b76 0x17027f9cbad1c4d 0xf427fdc4990a7e 0x3fcc1c89007854a) (w 0xf5e02e83d69fe7 0x17a421c8bc30491 0x3cb436f820300ae 0x3b1a2f4c76907de))) (q (q (w 0xe548034bc39152 0x2c413b80169e5b 0x2d5417584e0a00f 0x403615b825696ab) (w 0x403e0f6831b07cd 0x3dba808c0dd09c1 0x28ea7b7c0dd0632 0x153251dc3a70212)) (q (w 0x1840a1454d9c46 0x404e0298cbc9c47 0x231c4458dcb0b7d 0x3fc60488ff09b97) (w 0x40561a682a907a5 0x1e1a7b1cf630d7d 0xadc5e446d58daa 0x405e18c89ce8f0f)))) (q (q (q (w 0x81634682051425 0x31ea509c0f71dc1 0x37cc59b87430512 0x10cc00783fc966f) (w 0x10445074c7b886e 0x23064608e92941f 0x28c26f9c0d709b9 0x46418a4a31897a)) (q (w 0x2e2e02a8b8a9dc3 0x17fa6fdc4b91bf5 0x17fe4af8aaf05fa 0x3b8200ac2030029) (w 0x9546a44ee1846e 0x406e7638744a033 0x17d22f9c5f305e5 0x214280ec213080a))) (q (q (w 0x319c5e5501f9f92 0x1fac4dd890e9797 0x26ee3a88757118e 0x1ef2810c6151081) (w 0x15ac45c5023965e 0x40963c784349173 0x16fa813c38f123d 0x12740df805d1fc2)) (q (w 0x8e415182bf1076 0x148c7e588491bbe 0x21a4080857f03ae 0x8041b086430626) (w 0x8d40044101909a 0x250c5388def088a 0x21242b581cd1e8e 0xd24331866b0d26))))))) (q (q (q (q (q (q (w 0x24b211ac33b10de 0x1834424890f0ad6 0x1d444dd81c1118e 0x3dc11a82dd13c6) (w 0xb0c1c98ce301f2 0x1f5a11ac57f10c6 0x1db47784239965e 0xc4e1008413085a)) (q (w 0x104e32f8ca3132d 0x104c4df84310625 0x16fc5f0872b2046 0x15fc100823916de) (w 0x8143b743138692 0x1bcc3d088c707de 0xaa43ef87d70faa 0x30e42dd846f054a))) (q (q (w 0xd2418985291bbe 0x2c9441d42058afe 0x18ec11c85bf093a 0x21242b58bc51e8e) (w 0x21442bf85f7040a 0xd844268201046a 0x2cac41d420590c6 0x8140e081c91092)) (q (w 0x38ec434823510a2 0x182c1b0810110ae 0x406431884d0402 0x155410182a31811) (w 0x6ec07a85b91d12 0x2c2c420885100be 0x21a431c857f15be 0x17dc1b78f211352)))) (q (q (q (w 0x81613a884910c6 0x231c1e68647121d 0xe4c3ef87d50f06 0x1dbc2188ebe846b) (w 0x222c46389af137e 0x1df43c18997092e 0x2dbc2df8e1b0ef2 0x352413f82351636)) (q (w 0x17a211ac57f0382 0x1e4c07b8ff312c2 0x1e0c39a8881118e 0x1f5c3ea87d9115a) (w 0x377c2dd846f0fbe 0x1a741c982350a52 0x15fc13a88490382 0x18ec6ef8d48846b))) (q (q (w 0x222c66642398c72 0xc4e09587090e26 0x3afc5d68ed313b9 0x1c4c39a8f2d1786) (w 0x14a42dd87df0f06 0x3ac07986ad1a92 0x3dbc420805f0626 0x8d44288681059a)) (q (w 0xed40e088690afe 0x218c2fb820510ae 0x182c08082751092 0x3cec7ab410190c2) (w 0xf4c79e88b0840b 0x1c4474487810aee 0x3ac7b0812b0016 0x17c2fb82cd0d5a))))) (q (q (q (q (w 0x8d411e8850846b 0x15746a4827f10c6 0x212442088570372 0xd841da886904ea) (w 0x194415042359f42 0x198c14f82331eb2 0x287c35a8fff0646 0x139411a833b1996)) (q (w 0xd846a48df70472 0x4042ae860b1f42 0x8d41b78f84846b 0x16bc3058fa106c2) (w 0x1b0a080c1010aba 0x15ba11ac68f072e 0x63422e85c90a3e 0x253a11cc0b5032e))) (q (q (w 0x8041f98de70cbe 0x9d60728b20847b 0x1a92189cd6b09f1 0xed61d381b10f8e) (w 0x2c02209c11d18ad 0x4741874431823a 0x264426545558716 0x15041ab89e68b73)) (q (w 0x190e10f8eca8bd3 0x1cec3798ba105b9 0x33dc2e742dd8586 0x11cc1d546478b36) (w 0x7242df43ab98f2 0x13ec2d384288ca3 0x198c3348afc8f43 0x2bac5718b408f8f)))) (q (q (q (w 0xfd44a4486f8f86 0x154464b48ad83fe 0x24b62a885cd0d26 0x327a4a4c0450629) (w 0x2a8c7f4494f86e6 0x193c6b249978122 0x4740d88997013a 0x35142218163074e)) (q (w 0x77c2c685510ba6 0x3254305416390be 0x1544493812306c2 0x2172327c1630d26) (w 0x604327884119ba 0xc5c40d416382c6 0x193c1b0860a8c9f 0x2c1c30b8d6c9037))) (q (q (w 0x206c64a881b1f8a 0x83c1cf83e2932f 0x26a65f1831706de 0x3a4c1ed8e631295) (w 0xdcc5a386ab15e6 0x19bc335866302c6 0x2474336855d1352 0x206c4cb885d0aba)) (q (w 0x38ac77943db83be 0x172c2ae85c710b6 0x3f0c3278e691dee 0x332a2e3c3db062e) (w 0xdcc42e8e0b18e6 0x1434181171e0e 0x45e1ed885f05aa 0x14046f080e7102d)))))) (q (q (q (q (q (w 0x15746d8885f0976 0x171c1ed811710ba 0x217c28083dc822f 0x29bc140824886e7) (w 0x21721eec20100be 0x45e1ed811706e6 0x378414385930c45 0x58c42f84bb0a02)) (q (w 0x45e1ed811710ba 0x217a143c4890ca5 0xf6e08b83738302 0x38fc48f82a70441) (w 0x12cc16f834307da 0xd4c265865f096a 0x1c3c49f88f90dae 0x6dc09689350e16))) (q (q (w 0x15947e2884908de 0x2472110c0590a52 0x218c49f82df0676 0x3ea426642a7965e) (w 0x23e449f82a70cbe 0x21341108b2f10c6 0x3e1a153c117062e 0x6c435a8485013a)) (q (w 0x21242cb83750ba6 0x4a40da81b701d6 0x884153870b025a 0x16408b8317109a) (w 0xa9e1ed883b074e 0x19bc1378a030619 0x25aa137c6b507c2 0x45c59788631f52)))) (q (q (q (w 0x6dc096870b127e 0xdbc426430d80b2 0x9bc19d830d090b 0xf6c3418db11092) (w 0x9a41f0426f874e 0x21341b78fc31e26 0x45c153826f0442 0x174a08bc83b074e)) (q (w 0x385c0f982218b2e 0x58e1ed811702c6 0x58c7e283a70825 0x21041ed811703e6) (w 0x133430689cc822f 0x58e47c88810d72 0x181a08bc4e9022d 0x11fc22242698ce2))) (q (q (w 0xa9e5768fc484df 0x38c2186c50503e2 0x17442c68dc71f6e 0xc3618681f10a0a) (w 0x24b21edc4a71c61 0x198c5ad44138b1a 0x4b400784d08913 0x1f5c47c87df0e26)) (q (w 0x171e2ab8a3089d3 0x3a7a103c2070bc9 0x188e0e382a9069e 0x2412327cf3918a1) (w 0x156c26d46ab874e 0xc6c7b546b59296 0x216e1aa89329037 0xe12482c6751a21))))) (q (q (q (q (w 0x10f2496c17d066a 0x3c45249338a5a 0x4b426884cb005e 0x38c662400f824e) (w 0xd4442182ee805f 0x311a4cbc2db0676 0x12744d149a985a6 0x1f3428b8b369377)) (q (w 0x2204445895f18e2 0x207c385870908e6 0x10442ed88850256 0x26fe0e18a9a8a2f) (w 0x24fc44588cb0f99 0x6260c4870b0e12 0x1f3611e865b1d49 0x17524e6cdc31bb9))) (q (q (w 0x237c2c34a038a0a 0x4443d08a9291bf 0x1e8628184bb0d06 0x36d250fc62f11bd) (w 0x6c433d848b0922 0x28c624c891e8923 0xf7a56fc4b50995 0x5940d54af3857e)) (q (w 0x2c2e0df8c8895fb 0x280a58dc47f0851 0x2ffc7694a038b2a 0x2cae1cb8c10964b) (w 0x2c02597c55f09c5 0x11742e84b418b2a 0x2e862a785d096b7 0xba5e1c11d1aed)))) (q (q (q (w 0x47447d402f8abe 0x1414085895c978b 0x2f8e2d484fe92bb 0x136a608c5310d45) (w 0x1e40c64c518a02 0x14a462684e098e7 0x17d41388ada98f3 0x157c27042719c66)) (q (w 0x2cbe2838b2e95b7 0x32262cd81d91a05 0x396264bc58d1a3d 0x3cc43504c9f895a) (w 0x2b9a651c3590556 0x2bfa573c6570caa 0xb3418b8b390082 0x2b9e573869e8083))) (q (q (w 0x35d2662c0dd05dd 0x17c426f4ccd81aa 0x224c7a545f19a22 0x196432f8a2299bb) (w 0x2a6a377c6ef05c6 0x24fc66e4a238392 0x23e44408b6a9537 0x33762a4891e96d7)) (q (w 0x338e24c853d0b81 0x299a67bc1b91b89 0xa40124a67844e 0x24c25280ac804b) (w 0x3516342898e9a3f 0x288a4f1c34b13c5 0x2952542c49d150a 0x1d4a6b5c2270822)))))))) (q (q (q (q (q (q (q (w 0x252a3a9c57d092e 0x35fc27d851b090e 0x1fe26b6c67f0976 0x15a45da47f980be) (w 0x19fc20e8aba976b 0x34a62ad8d289577 0x190a6bac35705c9 0x5540c74db1868a)) (q (w 0x24c60e689309b6b 0xe060c78381032d 0xff240cc819188d 0x6f41e943fd8892) (w 0xc6c6d34dc386a2 0x132c1f58fd09b4f 0x16346b04dc5899a 0x37762d0894a9ac3))) (q (q (w 0x3a726f7c55709b9 0x2cba4e6c2c3139a 0xa3c78b4b2f81ae 0x37de046898d1792) (w 0x38c61c982c313c9 0x165c71b4e3b86a2 0x396608284fa9c6f 0x15ce21f84430ae5)) (q (w 0x16fa5bbc57f16ed 0x210c26e4b839706 0x210e26285290a82 0x341268dc3ff1a35) (w 0x7bc7bd4e638c5a 0x3a2602f89529cd3 0x31a23f6c7db0fd9 0x3ac60d4e938956)))) (q (q (q (w 0x35fe5dc8d7e9837 0x39a4f9c05f13e5 0x1fd451040e78006 0x1a0c21847f58e76) (w 0x28862bf8ac28863 0x16da183c539060d 0xf924dac539136a 0xb243214e9f958a)) (q (w 0x3bce2d48c249d97 0xc424d4c9a907c1 0x197c52f80f1044a 0xe5c1cc835a8623) (w 0x20d43fa883086b7 0x47418947f58d82 0x1eb443c4313874e 0x2bac15a8ac48f5b))) (q (q (w 0x37d24fdc9fb03a2 0x356277bcab11496 0x6326acc2b5168e 0xb5c0624f1382ae) (w 0x13e429086769e63 0x19da05dc0bb017e 0x137c28e8d6d0182 0x19fc25d80bb09ba)) (q (w 0x10a205dc0050bbe 0x13fa05fcc811a9e 0x1d52060c11d0d06 0x238a027c055009e) (w 0x7440d6451d8d06 0x103c71f4521823a 0x228c44448e3882a 0xd6e1c9835a9113))))) (q (q (q (q (w 0x120e241847f1111 0x31da444c86d123d 0x2448034c77806a 0x11b2640c2b303b6) (w 0x19ec4d24d4f8102 0x1b0a4d2c63d0b4a 0x11ec2194d6d9ec6 0x3cee2c084970d7e)) (q (w 0x106a7b1c0611f15 0xc621984390062 0x16da5e2c1cf1789 0x13227b5c581092e) (w 0x19ec5eb4f7b914a 0x3e1671f84c897af 0x2d2a211c42319f9 0x35c4ad4b4b81b6))) (q (q (w 0x33f633f84f892b7 0x2d827c3c11b0845 0x7742e74b6182be 0x28be2ab8a2e9f53) (w 0x3efa073c00701cd 0x307c5f04fbf8aae 0x3f2e04680b09f87 0xacc5518ac51435)) (q (w 0x3bce33d8ef29437 0x1b327e8c40517dd 0x173a7cfc6911f3e 0xe4c68a4fe183d2) (w 0x17a634385e89a2b 0x1f7c37989910f7d 0x13724c8c7d711f2 0x224c5124fe99c3e)))) (q (q (q (w 0x11942034a259102 0x42c46950238046 0xeae23883aa91a7 0xa426e5c57f1b95) (w 0x6a2135c33304d6 0xb4c0ab8315013a 0xcce0e08da08523 0x3686200807708d9)) (q (w 0x40a6107837905e5 0x367a770c6811dc1 0x83c5bd4d9f841e 0x3c525bdc39f13aa) (w 0x37b450e4f15841e 0x37b62588ce4943b 0x221b9c37310b9 0x370a815c0cb01b6))) (q (q (w 0x113448f4dc3855e 0xf4c1e686a70506 0x3c0a816ccd50fce 0x1343aa4f0386de) (w 0x41c711404d94ca 0x2d0633d8b40820f 0x16ec2df852d1c39 0x10a427d4e1d9c36)) (q (w 0xf2c12f86a089f7 0xfdc2194e23869e 0x40be3b484750c26 0x40bc23a8f410ea9) (w 0x13ac25b84b9123e 0x384c4018c5f09e2 0x222c3a287470e82 0xa3462f4f41918e)))))) (q (q (q (q (q (w 0x156c222502f90f2 0x2762819c54f2063 0xe4c1a883cb11ba 0x40d60ab81ae91bb) (w 0x2d82218c5970861 0x77462b42d785ae 0x280e0f88a0296c3 0x325a355c11d0d55)) (q (w 0x130c72c4c578982 0x120e2d28482992f 0x28ba4adc50712b5 0xe945bd4a2f897a) (w 0x18a62b68628874b 0x369a248c5ab0921 0xe9c290410d821a 0x28761ab8a1c8a43))) (q (q (w 0x1d4a47dc1cf11f5 0xfcc5b54753881a 0x286e0f38a1a96d7 0x1d3a1bfc2af06fd) (w 0x4646f4474f855e 0x2d565aa86b896f7 0x37226bdc0f51af5 0x343c64d444b8896)) (q (w 0x2a160e48a849937 0x369e2d78f3f0ba5 0x2d3a6e4c6971d55 0xd3c1564de98766) (w 0x37a633e8de8855b 0x35b272cc4a10925 0x3c3c406843d0b06 0x2c7e1288b1e9d57)))) (q (q (q (w 0x3c3e34485130d45 0x2c1a767c4991d9d 0x34aa79fc61716a6 0x1c4c4504d2b8aa6) (w 0x14e02981289143 0x196417c8e230c85 0x2b5217cc2cb0592 0x38da56ac59716b6)) (q (w 0x76454481490076 0x2d6e085895d0a0a 0x1f82627c4ad189d 0x34dc6af47e18b26) (w 0x38de3368663087e 0xe4c18082f90609 0x10dc1fe843485f3 0xcae0e6832a87fb))) (q (q (w 0x16445d050378b46 0x49609287589743 0x40e62e8845d0ba9 0x3a92525ca4b1ca9) (w 0x1c246fa503b8962 0x196c2674df59b22 0x229e4538e54899f 0x40f6563866f11ed)) (q (w 0x29062588a41141d 0x8f43dc865d14b1 0x2afa11ec2010f9a 0xff23e6c8f91102) (w 0x154c29343fd8daa 0x1e0c771452782b2 0x19bc36446d58e76 0x1f7c6e54a598cd2))))) (q (q (q (q (w 0x2ea255fc7090e26 0x168c3664ee3855e 0x11a4058503f8d2e 0x2d2c33a8ae0a083) (w 0x12f42a788d695c3 0x3640648ad691af 0x197c7425043859a 0x41e0ea81069d0b)) (q (w 0x132c25984b51c7d 0x165c6c9504589a2 0xb344b950478292 0x412612d824692e7) (w 0x3032825c31d161d 0x150c3d44c0d8ad6 0x1cc00a504d8a62 0xfcc02e89aa802b))) (q (q (w 0x404c0964073893a 0x11ac31549ab824e 0x15fc817427b84f6 0x404e1d78bec88d7) (w 0x2af252bc68514ad 0x71c5d34abd8852 0x183c2a18e9a974f 0x413e32d85e69d37)) (q (w 0x22ba5fcc40d17f1 0xb2468950518afe 0x29a418050538682 0x138a534c88d1116) (w 0xfac50750558802 0x403615e900ca0af 0x29b282cc54711b9 0x23e465a505b8a8e)))) (q (q (q (w 0x20d43c18d14a0bb 0x247c6208834a0bf 0x314c7774c418ede 0x3cb2777c34f0552) (w 0x20ac23550619056 0x1f6c6e550639e5a 0x188a6e5c7790f02 0x14e474c41fb83f6)) (q (w 0x417e82f8d2e9d33 0x3e12832c3931ab9 0x1f5c767506791f2 0x2d9e5b3843ca0d3) (w 0x41ae24b840d1345 0xfe48344c419882 0x15e425b88fca0d3 0x29de03c8a76a0db))) (q (q (w 0x1b4a4c5c98b0351 0x9f2302c4ff0c0a 0x125c2df46d3a046 0x3b6e24e8eda8b7f) (w 0x1702069c0d312ed 0x41be2a08351205a 0x1a7a4d8c67d1361 0x41c629e85b7089a)) (q (w 0x41ce24c83ed1d91 0x41ba83ac3910dd5 0x41be0e08c450af2 0x3a8a77ac0f11de9) (w 0x2b8c1f34ea38916 0x356440c4ae387c6 0xdbc7f58f0a9033 0x2062785c1f1063a))))))) (q (q (q (q (q (q (w 0x1a1c4c7481986de 0x3fae825884c931f 0x21322ccc5991ec9 0x181c30549d593aa) (w 0x111414e8f65090e 0x198c3498a051eda 0x3ffc6a490190c3a 0x15746658927123a)) (q (w 0x1bc133436f86de 0x184413081fd0556 0x18ec57b406f9102 0xb241cb873c84c3) (w 0x5e463442678d1e 0xaae04881cf035e 0x2a3a303c667202d 0xa246144a058aae))) (q (q (w 0x320c23e8c26951f 0x231c41488790d82 0x26e257bc7510de6 0x11b236ac6f30daa) (w 0x1e627ffc4ab0c3a 0x16945bf50178dfe 0x2dfe2ad90548b4b 0x2132211c10f0845)) (q (w 0x4bc57047cf8f9e 0xb2c765412f826a 0xb3418c8d6e826b 0x35be02c874a95c3) (w 0x35ba765c5390995 0x91412f8f790652 0x21647288daf139a 0xca611382011faa)))) (q (q (q (w 0x216669a8a331b7d 0x35be42d88eb1b31 0xc1a6ccc65f14b5 0x16442934daf8afe) (w 0xd5c2a3897a8a4f 0x6b424781a88b23 0xc5e18b884c891f 0x32e280cc5951bd1)) (q (w 0x2c6442649a99352 0xe401b830a9633 0x2f365e6884c9973 0x4240c582bb07bd) (w 0x2132825c31b074e 0x2cf44264f6f9ede 0x2da65b4884c967b 0x23e118808f0541))) (q (q (w 0x2c123b8c7710735 0x74415a8c47158a 0xf844818cc6960b 0x1dc63788770998f) (w 0x6c283bcbc70f01 0xcf470a50798086 0x3cb47a68ee6a0f7 0x16ec54d87d69dcf)) (q (w 0x3d3632c8c829537 0x1324f4c9e909e1 0x14a40b14dfb9bf6 0x58e09689350e16) (w 0xb7a83ec34f0e8d 0x24fc1724f4d9e9a 0x6e449a507f8402 0x14b462050818a8e))))) (q (q (q (q (w 0x1a1c5bb90631136 0x14e447a4c418afe 0x1d644ab87570fd6 0x1ece83f87b291eb) (w 0x169c27f506380be 0x53c4265083883a 0x42160df85e8829f 0x421e15e809314e5)) (q (w 0x38242b180810341 0x422629381d3088a 0x1fac3ac84cf1391 0x8041ab895505ca) (w 0x3b0c5ff44cf8a8e 0x36ec43347eb9c3a 0x9e431549558302 0xb0c1008de684f3))) (q (q (w 0x51406989448c57 0x27262bc8f5e81a7 0x3a026ddc6550d45 0x1f6c53a4de7985e) (w 0x11145da905494eb 0x3d7e1a588869d87 0x1c44449878117a9 0x414a5eac34f0e16)) (q (w 0x4d41825053871a 0x240430950558602 0x2654400824b054a 0x144c22a847d0ed2) (w 0x27643508d170d82 0x1a1c36a8829106a 0x36c2480c34b0586 0x2dac3c84db186aa)))) (q (q (q (w 0xe4134508b9fca 0x2ebe0858bae84d3 0x3d8a6f7c4bd1bdd 0xe4c4804f6383aa) (w 0x2441de81ae9203 0x2d745148c72835f 0xef60668155035e 0x6bc0c6807916b9)) (q (w 0x4236601864298e7 0x1c2439d805305f1 0x29a43e28779103a 0x12c41c980f519b2) (w 0x3366029905485f3 0x134e33a84d30be5 0x17ce55483412119 0x2e6407280251b59))) (q (q (w 0x2b41368086804b 0x12a47f040878166 0x9b624a8b9e815b 0x406a5ccc47d11bd) (w 0x2fdc7968b7314be 0xe4c3c1873b0e26 0x15e42978cd29fc3 0x406e34389e099a7)) (q (w 0x2a7a768c7831da1 0xd742dd4a9fa0ee 0x415647c904486bb 0x1540968a330ed5) (w 0x1ccc49f8e2c8ed7 0x28ce02f82c314de 0x2792537d0011c59 0x77c56a433d867a)))))) (q (q (q (q (q (w 0xb0c0e38a6293cb 0x29be02f8a6e9c5b 0x2bdc3bd88291c45 0x150c298893f0de6) (w 0xe4c343834b110e 0x23ae475888695ef 0x34d2846c2a31c91 0xd44443508fa002)) (q (w 0x27be34389eea123 0x17342ea81e50ae9 0x41d2849c443087e 0x2ac44335075871a) (w 0x403463e4ab18302 0x21f643e884ca12b 0x291a1b6c36d1099 0x252c26d5097893a))) (q (q (w 0x83c1b582eca133 0x34060858d00a137 0x79e0f382bf1aa9 0x213263ccc791099) (w 0x311c5e04815902a 0x35562d58c2c9783 0xf8a84ec66d09bd 0x2c6a1f3c3e71c4a)) (q (w 0x1e453980ab0076 0x3efc2224e259d46 0x2ed403a8bef0802 0x3c3c816509f839e) (w 0xbe017884c9e1f 0x259a071c0e31099 0x350c3654967894e 0x16a45ab4d438c7e)))) (q (q (q (w 0x40b6296906c96af 0x2222836c57d0b7d 0xf4c32f82c50506 0xb7c1a3852d1af2) (w 0x24fc373888b0f02 0xd2c38587090e22 0x1f6c6de4889838e 0x35606a884c9af3)) (q (w 0x5c60d981710361 0x1c2c444853d0dcd 0x25de0ea8976a143 0x2fe221859f017d) (w 0x4b2168c2d11099 0x279a444c1c71112 0x1702851c6890a5a 0x341a53ac49914ea))) (q (q (w 0x36c5bf50a58716 0xeec81f4b7f8a0e 0xc7618e884ca14f 0x280a854c1b9068d) (w 0x20a450044838906 0xddc4264a018f72 0x836106884c86ef 0x2132176c2ed1099)) (q (w 0x21d442642f185e2 0x21de43b884c90eb 0x2132177c2ef1099 0xdac426435f86be) (w 0x37606e884c86d7 0x2132179c2f31099 0x232442642f585ea 0x37e06f884c9193))))) (q (q (q (q (w 0x2132066c0cd1099 0x34442640c98192 0x36606c884c81a3 0x2132072c0e51099) (w 0xc6442642e985d2 0xb36166884c8633 0x21321c3c2db070d 0xd9442642cf859e)) (q (w 0xd9e1b3884c86cb 0x2132107c20f1099 0xb6c19242138426 0xc8616d8320864b) (w 0x85218fc2db063d 0xb6c10d421585b6 0x85e16d82168437 0x21321c1c2db0705))) (q (q (w 0xbac42642e785ce 0xdee1bd884c85d7 0x21321bcc3791099 0x28644264937926e) (w 0x273e4e7884c9433 0x2132514ca291099 0x2ce442647c38f86 0x2c0e581884c9673)) (q (w 0x21325a8cb511099 0x28e44264b0d961a 0x26b64d6884c9473 0x2132584cb091099) (w 0x2c844264b319662 0x2c46588884c9643 0x21325a4c2db1691 0x2e4c4264a07940e)))) (q (q (q (w 0x2d8e5b1884c9727 0x21323ffc7ff1099 0x30644264ba5974a 0x30d661a884c9833) (w 0x21325d5cbab1099 0x2fac426406b80d6 0x31b6636884c97d7 0x2132626cc4d1099)) (q (w 0x2c3c426496f92de 0x3186630884c961f 0x213269dcd3b1099 0x34fc4264927924e) (w 0x3346668884c9a7f 0x21326d5cdab1099 0x363c42646e58dca 0x26f64de884c9b1f))) (q (q (w 0x2132497c92f1099 0x356c4264d7d9afa 0x378e6f1884c9ab7 0x2132702ce051099) (w 0xa544264e419c82 0x37366e6884c852b 0x21324a8c9511099 0x25a4426482d905a)) (q (w 0x2486490884c92d3 0x21327a1cf431099 0x172c4264b5d96ba 0x3e4e7c9884c8b97) (w 0x2132578caf11099 0x2fec426423f847e 0x277e4ef884c97f7 0x2132491c9231099))))))))) (q (q (q (q (q (q (q (q (w 0xb6c16c493d927a 0x136626c884c85b3 0x23027e3c2db1f8d 0x2d5442648c185b6) (w 0x407680e884c96ab 0x21326a4cd491099 0x21bc4264997932e 0xd8616d836090df)) (q (w 0x2132322c2db0c89 0x33344264f239e46 0x3316662884c999b 0x21321c0c2db0701) (w 0x1044265011a022 0xe961d2884c8083 0x21326cfcd9f1099 0xb6c0735029a052))) (q (q (w 0x9d613a884c81cf 0x213216dcf151099 0x25cc42648d791ae 0x3036606884c92e7) (w 0x21326d6cdad1099 0x2b844264f15a086 0x3c0e781884c95c3 0x2132785cf0b1099)) (q (w 0x181c4264ae395c6 0x4be097884c8c0f 0x213240cc8191099 0xef4426436f86de) (w 0x31ce639884c877b 0x2132269c4d31099 0x2e444264025804a 0x213684d884c9723)))) (q (q (q (w 0xbca821c505017d 0xcdc058827305a2 0x24c70883d911a2 0x2e6443c40b196c2) (w 0x10da19bc6870d82 0xb925ccc2471c8a 0x16c6df4e1183f2 0xc0c7bc8ea880b7)) (q (w 0x7dc79f4dbf8586 0x271c1cb8dbe9d53 0x1fe46dfc1ff03f2 0x1d443ab888d0dae) (w 0x1a641678676a137 0xb3c1b282f2a157 0x140425d9098a15b 0x320664089d4a133))) (q (q (w 0x2082857c95f1711 0xd0483e48218cf6 0x3a362d48e8ca0fb 0x6be63981af1451) (w 0x31ce0538d3107a1 0x146e28d845d0889 0x16f62a085bd12f9 0x154e2c7855319d5)) (q (w 0x29e22c7c31910ed 0x1b746fd40db81b6 0x29e63bc877d1116 0x1f7c5b78e1b0edd) (w 0x1c243898abf118e 0x40255fcf2d202a 0x14a427283731ace 0x21a462288670b76))))) (q (q (q (q (w 0x1343898abf0fbe 0xcca53cc8a914f2 0x224c7a64abf8cae 0x14d450f4ceb927e) (w 0x34c60e98e08943f 0x19ec34b859f0d91 0x14f42968c268b3f 0x1a1c35186a11d66)) (q (w 0x19bc72f82f28d93 0x24745838f3f08c2 0x34b47054e1b890a 0x219a665cccb1bc2) (w 0x4443034d2d8302 0x19a41784de18a3a 0x2c761ab8b1c9c17 0x24d2416c82d1091))) (q (q (w 0x23e42dc4f4d8a8e 0x7e478845b9927e 0x280c22e8cde9e23 0x3f142eb4a038b2a) (w 0x31c0044cdf95da 0xb0c1a48d12818f 0x231c44986c8a163 0x184a364c7790ef6)) (q (w 0xd2c3518c8308aa 0x42d65ff8e1ca167 0x209c3c987db0fd5 0x1d1c40190b31046) (w 0x1b247968ee717ee 0x71c02f8c0503f2 0x360a364c34b0d0e 0x400c57547eb844e)))) (q (q (q (w 0xfcc26743e787ce 0x1fd43fb8ed8899f 0xe4c3fa47f78ec6 0x12fc0cf4c05844e) (w 0x25d61a589749b07 0x35747969015204d 0x35417750038382 0x1fdc725502786f6)) (q (w 0x101472047f7844e 0x2d0e1688b42a167 0x3f285bc2d105dd 0xc6c4d440fd8596) (w 0x21be0ef886e9353 0x42e618d888710a1 0x42ee1ab85410dcd 0x252225ec4bd0889))) (q (q (w 0x19940b640438086 0x25261138d0a82db 0x42f60dd83571f21 0x320415980912081) (w 0x26aa159c1db13aa 0x88c7fb4c818dba 0x5a400882e49fef 0x2422008c71b127e)) (q (w 0x5a6463888b0afe 0x242604980191919 0x1dd427680f50735 0xe6e4ca8eab096e) (w 0x19423bac20f05e5 0x1ec6344651893a 0x3aae20885fe991b 0x41066be80751841)))))) (q (q (q (q (q (w 0x318a45dcb451175 0xb7c1bd4b458ad2 0x1afc77c86590676 0x1d406f81969df3) (w 0x13fc0168c58a17f 0x17dc272840b0836 0x141428e4c598cfe 0x1840878142a183)) (q (w 0x13f432f8dc4a187 0x173471b826e89fb 0x3b122e6c66d09ea 0x37166138be908fa) (w 0xa065dd82811db1 0x38c2552caa51a59 0xb48224bbb8692 0x1344224800e9c6f))) (q (q (w 0x3b1618c89ce801f 0x3c3e239834b1e1d 0x1a1432a85e30d6d 0x43161bd86b88bc7) (w 0x250281dc8f92075 0x15747bf49418ac2 0x32dc42f4f7f83be 0x21041868372996f)) (q (w 0xbdc1904f7f9efe 0xf9a7bfcf7f0246 0xf042d78f7f11b6 0x431e0c0885c9eff) (w 0x19b4349894b1181 0x185c48e8c950cd6 0x217c7e290c70202 0x3e741b948c19efe)))) (q (q (q (w 0x431e2c684449eff 0xbdc46d832107cd 0x230418683c10b5e 0x158422f86b89183) (w 0x15864608f0a88bf 0x2a440d583a102c9 0xdba1d0cb610162 0xdbe42e88c103be)) (q (w 0x198c2c98abb0b99 0xfcc0b145cd8cda 0x3e02548c8631082 0x121449386b90b9a) (w 0xa9a2e6c4131182 0x2a42153c5cd03be 0x2ee427f45cd836a 0x37c222847f0d73))) (q (q (w 0x117c2e986630cda 0x159449b89df1bc6 0x2a440db88490b2e 0x210402f84850b9a) (w 0x17364608d5a88bf 0x24de46084851239 0x13fc2fa82131771 0x198c335866d0d52)) (q (w 0x3aa43fc49df960e 0xfac4ef841d10ca 0x14a42e18fc509a2 0x1c3c47c86d7126e) (w 0x21240db812d0e16 0x17c15384850b9a 0xdbc41d845f1082 0x95a22fc8c10ac2))))) (q (q (q (q (w 0x5e21f8017012a 0x5c10786d305b5 0x1acc33586951546 0x24240744017890a) (w 0x2ee405840bd817a 0xce405e82f30426 0xf941f18aa3059e 0x5c354862511a2)) (q (w 0x164c25185d30aca 0xdbc26284850886 0x230422f81f30ac2 0x5c7e2891c802f) (w 0x88200bc8c1090a 0x7cc49386931c2e 0x24c07583a08163 0x13443dc87130252))) (q (q (w 0x15442e185c91f8a 0xfcc05885290aca 0x7cc00b88630b96 0x1214420805f08be) (w 0xa9c2b0836f1182 0x5e1b784c506e6 0x2c61b9810110bd 0x16b400484811531)) (q (w 0x6a40d8815902aa 0x3a630f8466817b 0xdcc110c67b16ad 0x3a630f80e91bbe) (w 0x22344638f97138d 0xbec69642a78732 0x299436f8ee685b7 0xce6070909e85f7)))) (q (q (q (w 0x31ea1b7cdc51b9d 0xe863cf87a90f0a 0x47c11883b71ac9 0xf8e2408e0c823f) (w 0x3042198c2c50661 0x174771445f8d12 0x219c29c885c8947 0xd4418e88568aa3)) (q (w 0x388c795456186ae 0x1ff475284cd1906 0x1cfc4ab877b1052 0x150c3ac893f0de6) (w 0x266c50888870a62 0x172e258834b0d0e 0x734247809d1229 0x17c55387f88b9b))) (q (q (w 0x1545698fc28d2b 0x1f6c09681271ff6 0x110c2b841278e22 0x7546164571887e) (w 0xc742818d008d53 0x141468046d381ba 0x217c18e80d910c2 0x7c470280088e7f)) (q (w 0x1cfc4308505063a 0x7dc176473f90be 0x141408790468f0b 0x1cfc430831d03e2) (w 0xdb4791473f90be 0x75c73548c181aa 0x249e1cf8ba49213 0x2baa49bcb8d1711))))))) (q (q (q (q (q (q (w 0x42da4efc31d03ae 0x17b433b4a918192 0x19404881b109e6 0x58417881430d36) (w 0xb442618d3f1c0a 0x27541af80090192 0xdac468831d090a 0x6a42d0816489e7)) (q (w 0x13cc00380970362 0xd7c1b5810b11a2 0x1e1b681d713aa 0x20ec0df849d136d) (w 0xd7e2a0890900c6 0x1c06c8687063a 0x12141b688671092 0x217c43189df0676))) (q (q (w 0xa52003c8690e7e 0xd7c42442958222 0x36418e833b06da 0x2c0c484435f8d0e) (w 0x217c18e835f09e7 0x13ca1afc0d90e7e 0x3641af8867090a 0x1ca1afc85f063a)) (q (w 0x2304424853b037e 0x217c369885d0e7e 0x414087800880e7 0x14a429d882c820b) (w 0x17b61f9908a89e7 0x2174279807303ee 0x1c2f0885f0da6 0x8d2039c83b0e7e)))) (q (q (q (w 0x31c40d8891f0aee 0x23440488f3b159a 0x20bc32d84b30fd2 0x27fc42888230f22) (w 0x9fc34386a31b1a 0x27544338849124e 0xcec242836d06d6 0x34ca33bc3f303da)) (q (w 0x2234dc31d057e 0x2cc06487e9811a 0x125421a80491212 0x414432803118b2) (w 0xc642f831d03da 0xc4416c5f70c15 0x2b9c30787430f16 0x1e4443388790aee))) (q (q (w 0x24a441187d71ed6 0x330c1c589610572 0x290c417869b04a6 0x178427981050cee) (w 0x1cfc18e807307e6 0x1c1af86d310ba 0x7b4781885f10d2 0x3faa003c073063a)) (q (w 0x3a32003c00703ae 0xd4454240318076 0x7540e6883b1092 0xbcc648886700e7) (w 0xc40a280030cda 0x2432018c10f10ae 0x3a643388d501d2 0x1c46286750061))))) (q (q (q (q (w 0x1694461403190be 0x14920f6c4bb1a22 0x3a215cc59503b2 0xae443080310a72) (w 0x217c08781ed10ba 0x1f7c2b086d88063 0x125403c85c11092 0x6c405980ab1e52)) (q (w 0xa8c157883b011a 0x7b610f83888157 0x3ca215cc53920a9 0x2340d880b3057a) (w 0x17046de84951076 0xae601682b886bf 0x29a055c0ab07a1 0x23441d82af00ba))) (q (q (w 0x2ac1c581b10112 0x1e0c37f82b9092e 0x43c1af87df0fae 0x1c42b853910be) (w 0xae625284448157 0x6bc04680b302b2 0x212441d8d7d1aae 0x50405581c10392)) (q (w 0x14144308857027e 0x1c42f850310ba 0xabc02e8c728157 0x1f7c3c186ff00e6) (w 0x20ec0e4849d1b7a 0x3a429c80ab020e 0x21742d4810f10ae 0xc428288610a06)))) (q (q (q (w 0x34b2003c00710be 0x32a45ae40319d32 0x2342039c5ef1afa 0xc740eb8ae30f86) (w 0x3a611387968157 0x39443f2895f1bb5 0x158c1ed410f9cfe 0xd7e35a8444863b)) (q (w 0xe2610089871c91 0x3a2a1edc61b0ca5 0xc6459844f38636 0x430c00445618222) (w 0x32c406a867796c6 0xaa43a3469b8216 0x39bc1e683d3071e 0x2347d346b59e5a))) (q (q (w 0x9f2369c1b1035a 0x141424146d98576 0x1bfe5a888408907 0x1cfe0d880911e49) (w 0x34c43a1d03f0889 0xeec2ce878b99ea 0x71c43087978cfa 0x1bfc0dc88490dfe)) (q (w 0x13bc423883e8dff 0x21240de883a89df 0x12c452847c380c2 0x21a41b9885f10ce) (w 0x50c06e88491236 0x6d46448b5b0f86 0x1f0e08483190dfe 0x1f9606c80c90011)))))) (q (q (q (q (q (w 0x20fe08483190286 0x57c5488a390709 0xf0400483730dca 0xe1603185050a0e) (w 0x28e40fb8f591975 0x20ea423c2cd137a 0x181c42481bd070a 0x1f0c41f87e51ae2)) (q (w 0xc640da82cd0212 0x32e451c8f58870b 0x382c43b47c3859a 0x2443a801b1eb2) (w 0x33343038ee50f86 0xe1406a83190212 0x21223f2c861070b 0x212241fc1c101aa))) (q (q (w 0x2f243bc7e50382 0x20ec3e183b70122 0xe14166850318da 0x6d40a381430392) (w 0xc6408487e5107e 0x366a05ec8770dfe 0x21dc05e883b0d36 0x6d43f281c9107e)) (q (w 0x2f608483850632 0x21021c2c0391f15 0x1ec7c5469b817a 0x3d6447d8cb91efa) (w 0x1bfe256808d14ee 0x1f0e42481b91081 0x1f0a21dc43b0b0d 0xaf413e40bd817a)))) (q (q (q (w 0x159430f90c48b0f 0x23ec1bb90be8fcb 0xe14004483f8da6 0x1ec6348a29217e) (w 0x2d847ba883f1efa 0xe1625682cd062a 0x30840d18f750325 0x28a403c82bd14ee)) (q (w 0x20fe25683b71eb2 0x1f1c03d8c6904ad 0x2341c28f7d14ee 0x42fc0048f610da6) (w 0x3df21c2c83f095a 0xaac0488c4f00f6 0x1b4e2568a290557 0x24c7b090352129))) (q (q (w 0x158c7ba8f7d16c2 0x3340c84877895a 0x21dc1c288c182aa 0xe1641d883f0da6) (w 0xe12369c08d0351 0x1a6c0e180bd036a 0x2f634d81c710c2 0x2f8a1c2c1df1a79)) (q (w 0x210234dc67b0216 0x169c691483f8156 0x146e240851a90ef 0x34b2462c67d214d) (w 0x78465843c5878a 0x44e0898ee49213 0x3b0a486cdaf1a59 0x4cc097492781c2))))) (q (q (q (q (w 0x2fe33d80be825f 0x79a056c5630159 0x141450141338956 0xeb61d68c6483cf) (w 0x34b2494cc3d1a59 0xc1c69649879dae 0x26f61be8c2a860f 0x412a4efc3191e29)) (q (w 0x19ec8214a0383ae 0x2a2e0f78a8a9523 0x265a553c1dd16f5 0x15f483549978696) (w 0x266e4cd8d2c959b 0xa02159c36d0565 0xd2c6754281850a 0x2b8e584891a850b))) (q (q (w 0xa42573ccad1a59 0x19e430242918762 0x181629c904c8763 0x34a581c6871ed1) (w 0x22fc53e4b0983c2 0x2cc677b8d2c917f 0x309a0d7c1cf035d 0xb0c3274b5784be)) (q (w 0x209c2588fde8c9f 0x2c766968687163a 0x428253cc1c714f1 0x16a44104b5b8696) (w 0x26a61d489a89043 0x2dee16683191989 0x392475780331231 0x17c1008a7b07ba)))) (q (q (q (w 0x9ee13d86528067 0x2cca48cc4bf15b5 0x124476a4adb83d2 0x2cce08e8d770776) (w 0xa4a56fcadf0dbd 0x3d22149c69306ea 0x209c7a54b8d8a72 0x2e963dc89570de6)) (q (w 0x13825f1c593218d 0x304625d840101c2 0x3f2a615c4bb18a1 0x2cf40424a1b9436) (w 0x3db2627c021042a 0x7ac0c281751c86 0x17d470c801f010a 0x17e200fc39f189e))) (q (q (w 0x18b42ec805b18b6 0x9cc32988490bea 0x11b400f82bb0106 0x2144208883b094e) (w 0x219428388410c2a 0x156c1ff8c2b10be 0x2d2411d401f8c32 0x19141f280e7062a)) (q (w 0x19cc70c82bf1632 0x45c28385f50cca 0x85458c408583e6 0x1ec03e839f010a) (w 0x7cc2548da108da 0x18544288619003e 0x156c1ff8c2b10be 0x7e43285071082)))))))) (q (q (q (q (q (q (q (w 0x10dc29a83ab0741 0x257c3ca835102de 0x1c3c433871b1116 0x4b44a0870b0e12) (w 0x10442d7844705d6 0x11cc1d0408580be 0x5bc43584370a6a 0x1c3c38d888b0f2a)) (q (w 0x1044096870b0e12 0x12bc433835102df 0x2146e084e10d62 0x13142d78447042a) (w 0x17c00f88570bc2 0x217c43285071082 0x2162ad83ff1856 0x37c421b84750741))) (q (q (w 0x5bc4af8795096e 0x4b41a887090e1e 0x2d4c2ec86b110ce 0x1f0c42480850bea) (w 0x11b4036807b00fa 0x13142d784471b42 0x217c43284110bc2 0x215c2ad83ff1856)) (q (w 0x141c420805f003e 0xff2042c4a9013e 0x2aa412482290026 0x10444cc89af1bca) (w 0x5be3c98a0f00be 0x22a042c6190109 0x1be448c8009005a 0x21243a280e30102)))) (q (q (q (w 0x219c6e182ad0696 0xcec193828b1282 0xabc0e189bf07a2 0x1b405180a908ee) (w 0x1bec253861908da 0x70c157816f0efa 0x131402f80851076 0x219428388410bc2)) (q (w 0x156c1ff8c2b10be 0x7e304801f10ae 0x1382042c0e11ec1 0x64033408b9b5a) (w 0x2a2408680c68033 0x44418d81e31932 0x31e47083288147 0x642086c2c705c1))) (q (q (w 0x5d619d834b10aa 0x3cc20c2c31b13b5 0x16a4599415b82b6 0x1da4509864e8493) (w 0x15a41ff84e284e7 0xab62d48bbe8517 0x257c4148dbb1711 0x2eca175c7510de6)) (q (w 0x2e24316865d17be 0x89c446895f1e5e 0xff62028a9c873f 0x11de18d8ca111a5) (w 0x12a627b8ea30361 0x2c322ecc9371c95 0xd4482d45f9880a 0x193e06c8b208c8b))))) (q (q (q (q (w 0x34b2360c9110d81 0x222e5c3930b96 0x6c40aa8157200a 0xd1470a46fb835a) (w 0x193632686ca8e37 0x21561c5816d1519 0xaa46178f391d61 0x238622a8be891a7)) (q (w 0x2d32488c6550d41 0xb9248cc3950c62 0x293c7744937a002 0xa1a20cc0f30832) (w 0x383427f428788fe 0x26b422e8d4288ff 0x1a4430e8da90d62 0x252c2b48bee8d63))) (q (q (w 0x1b2c31b823a93b7 0x444782866f075a 0xeb633d83a909e6 0x11fa240c48109fd) (w 0x1214359447f850e 0x293e4ef8de08d67 0x424a544c41d12b9 0x2ca46af4a8d8942)) (q (w 0x2d4a58cc67b0b2a 0x100e31382110806 0x1112590c1eb1c11 0x79e0f384831522) (w 0x128431e83db0c15 0x120e0f58e9e87b7 0x2af2594c5071a95 0x153c2224abd98ae)))) (q (q (q (w 0x2ca469485d10942 0x1112594c50703e2 0x2b5656a8ba115da 0x2e22599c50103be) (w 0x7cc7534bb3881e 0x2b562808ad483e7 0x197c25b8457197d 0xc742224bbf90d6)) (q (w 0xc760f88aed15de 0x2418a80e12111 0x25c33586730ce2 0x8cc150829f0136) (w 0x1a0453f84830c76 0x3244e74315874e 0x389479441038206 0x34dc64284f495df))) (q (q (w 0x19ec36686cf0cda 0x30ae6ab844497bf 0x14e447c83eb09a1 0x3e7c60a8fc4989f) (w 0x79481c8444982b 0x16542828a91151a 0x1d0e67a87429523 0x149a628c0930889)) (q (w 0x305262cc6970982 0x17fa60ac67b0b2a 0x13f262dc38b1cc6 0x2fa414244fd91f2) (w 0x35542224c658e36 0x368a639c1d5206e 0x293e2ca867b149e 0x23e44498a2b1d95)))))) (q (q (q (q (q (w 0x167c2224a2b8a72 0xbb22cfc9a50d62 0xa646fe46b1859e 0xe7a14cc2510772) (w 0x13e427b866d0816 0xee653380eb0cf6 0xec2631c1e118c5 0x47433788f30cea)) (q (w 0x42ac12b43b19876 0x20945648e8298f7 0xbca412c89311f2 0x1112564c0df166a) (w 0x2cd633686971576 0x28f23bac3770ee9 0x18961bd820f0c4a 0x25da527c505149d))) (q (q (w 0x2cfc0044c858216 0x2a8e03d89091546 0x6ba0d0c1a11c0d 0x403a648c5a302b2) (w 0x4442c74c998752 0x114e2298be88b1f 0x2fa2650d0751c05 0x32a635186a10a86)) (q (w 0x4152656c0790db1 0xb0c42d4cb1892e 0x1b3434b84449977 0x32fe2ca867b19ea) (w 0x2e346c687e708a5 0x114e1a588930a72 0x26b25c6cbe90d3d 0x19ec6a9859f0c7e)))) (q (q (q (w 0x1b7c0768ce08b3f 0x2fa44888bd89987 0x1bcc7af4911923e 0x2d40318008998b) (w 0x12ac806808d02aa 0x6c447d81ad0106 0x73c0848c731f66 0x31ce0848c72999b)) (q (w 0x30ae82080631855 0x154c70483db0889 0x1b520f4c2bd03d2 0x2fe45df45538696) (w 0xebc68246d580be 0x107e08d841e977f 0x3e7a073c17101cd 0x19ec63389a5172a))) (q (q (w 0x3a8c83c8428972b 0x33ae0708fd099c3 0x9361268c271d99 0x302019c10d0065) (w 0xec411d410d9c4a 0x23cc33780450532 0xeec08e80c11876 0x177c6cf8c7a808b)) (q (w 0x3a8c048894b088a 0x19ec27f81b10922 0x410419c42998976 0x2bbc14c43b1839e) (w 0x24692811b09fe 0x19ec6be81cf0762 0x46e2e38b630976 0x355a14cc94b17dd))))) (q (q (q (q (w 0x37468843b183c2 0x2ca248c4bb0a06 0x177e0e78d5718a2 0x1112479c1570b99) (w 0x6a42d381791d26 0xdf41db8091178a 0x270c0e7811d06d2 0x29dc2d38f0082f3)) (q (w 0x73c08e84a50126 0x2bbe35a8b2686fb 0x2b7261dc5810b66 0x314629b852b1e1a) (w 0x12642da86b50879 0x3d8c7104c7b8af6 0x344603d84ab18c6 0xb7a691c20116d5))) (q (q (w 0x3fc16380b902a2 0xfd426384150dc6 0x14ac02e8fe5086e 0x2e624e87070e32) (w 0xdf40bc8d110889 0x15b422240ff9386 0x3fe4e1837d01fe 0x123a0a8c28d0ee1)) (q (w 0x3a745f4417982ae 0xb1419e428d90b6 0x1e479486fa858b 0x1bcc1a342c780ea) (w 0x18bc36242df8f06 0x1ada19ec581092e 0x302c5ec44c78cde 0x1b163ef87fb106a)))) (q (q (q (w 0x23e4463887f1d49 0x3e7c63385a48e0f 0x306c27f47718cf6 0x1114611841d159e) (w 0x216e33f89c31736 0x20ec567849d1885 0x4194093878090ff 0x443bd4bd98382)) (q (w 0x32c21180089817 0x387c6f94c1b8976 0x12ec27288411887 0x34de53f80089a23) (w 0x1124ebcf5913ad 0x7e431140458b52 0x1f7c3fd88291222 0x25d46628391071a))) (q (q (w 0x218c3048865044e 0xd2c02288511c5a 0xc940e3805f0976 0x2e12311c3c10246) (w 0xaa485a47fb80be 0x2fdc1e98ee71e5a 0x21a43fd877d0fb2 0x34441a581c70c46)) (q (w 0x375a311c85d1092 0x3772488c2011a1a 0x14b43114b858b4e 0x14a429c85410a7a) (w 0x153424b842e8c47 0x10be31184c5038e 0x1ece30487b310c5 0x3ffa686c05f038e))))))) (q (q (q (q (q (q (w 0x73c03d8b4509ae 0x136c7c3802689af 0x1ec26b8b450326 0x343419d887f039e) (w 0x212425d81c71736 0x188c433857710ca 0x19fc7cf40278a52 0x35fc19d84d68327)) (q (w 0x308c22283391a1a 0x135e4e181c710fe 0x1534223845110b5 0x135c2bd85b10b02) (w 0x2194013819310d2 0x12ec26281c70a52 0x9e424862310ce 0x64e3c1871305f5))) (q (q (w 0xda43e4821b0b0d 0x12ac7ff8c69170a 0x73c19c807b0c3a 0x15dc43f85a71736) (w 0x188c43381c70a52 0x19ec7cf42fb9092 0xda631188670a52 0x177c249803b00cd)) (q (w 0xadc04d84a50c82 0x270c7ab82991fa2 0x39c4638eac8533 0x2ee40048709011a) (w 0x48c07080cf025a 0x80451a885081cf 0xfac1288863178a 0xa665f78f570532)))) (q (q (q (w 0x39c2a58499085d 0x48c294887f0532 0x17c4248867038e 0x9c17d836910d2) (w 0x11443b940278c46 0x15ec2d885810a9a 0xbec1b48869004e 0x13140e3862300be)) (q (w 0x17c7f3900a804f 0x21a4362900281cf 0x1c4438987710f02 0x21940e3805f025a) (w 0x14fc297834901ce 0x188c4338529004e 0x39e11e900a804f 0x9c42e829990ca))) (q (q (w 0x2b7461d8ef885f7 0x185c83d8f0d10d2 0x24fc46387811ace 0x1c2c384871110c6) (w 0x71c2948bdb047a 0x14ec42485370a56 0x9c42e862310ce 0x89c4c1402785f6)) (q (w 0x2e1428e88510586 0x70425d877110d2 0xd241f5891110c6 0x2194433884b1092) (w 0x3fa466d84db1836 0x139442e84bb1c3e 0x9c42086230a52 0x41c484800885f7))))) (q (q (q (q (w 0x219407382fa86d3 0x103c3c18aee885f 0x17432889a30fbe 0x1e4c05c4451893a) (w 0x1dec3be8b27127e 0x114461d85810ef2 0x139417b80ff1076 0x14ec42480271082)) (q (w 0x218c6b38869085e 0x219c29482fb047a 0xb147d640b98c46 0x21441c987f71c62) (w 0x10bc29b852b0172 0x8f44318d6710d2 0x188c433852905f6 0x1a3c49f8c508173))) (q (q (w 0x271c3fb89a70ebe 0x214416182270726 0x7242d9883b01fe 0x218c6b388690172) (w 0x188c4338529047a 0x14ec42480271082 0x332a013c42f05f6 0x2e66e98ad502fe)) (q (w 0x5fe6d2870d137d 0x13042d0810d1789 0x331441a410d839e 0xbee2188850858b) (w 0x2c642538b351625 0x28ba217c7e31a82 0x12842228abd0cc6 0x17dc2cb8bf5094e)))) (q (q (q (w 0x9c430885d0a02 0x165c66d8d7e88a3 0x12ec294845110ca 0x9c430885d0a02) (w 0x34c47b2844488a3 0x14762cb84d783a6 0x8f44318c950d26 0x14be83b83d08a57)) (q (w 0x9c43085290a55 0x10a44b1453788a2 0x2cb437f837d0476 0x18240e98597023a) (w 0x218c57b883b10a2 0x9c430823d02fe 0x219c1a584511082 0x11461e083250a6e))) (q (q (w 0x74c2cc8d310889 0x16542948c590a6f 0x9c430845110d2 0x3584331852688a3) (w 0x244c7db854b8982 0x165c4ae810b0b9e 0x2f8a2a6c1e50a0a 0x161e66f85d1094e)) (q (w 0x9c430854d08a1 0xbec42e44518a52 0x9c43085471c76 0x13f22ccc4511092) (w 0x219c3858863127e 0x21742a38bdb047a 0x1f0c01388610a02 0x13f622888491082)))))) (q (q (q (q (q (w 0x259c20987e10889 0x11443e185988827 0x166421788688b33 0x219c2a3885d0976) (w 0x165c42484fd0826 0x14a4013886108a2 0x13f62cb8412885f 0x10bc29485998a0a)) (q (w 0x21822e8c02710c2 0x20ea311c0270b2e 0x6d40de85cf095a 0x188c54988511c76) (w 0x218421785050a52 0x219c2a3885d004e 0x114622888490ba2 0x129c2228dc9017d))) (q (q (w 0x21a405fcd410fc6 0x2184217850508a2 0xa82013c529004e 0x192c222809b14c2) (w 0xad467f8dd50526 0xa4e4a788d10fa2 0x3aca15ac2272135 0xb8448f8dbf0ec2)) (q (w 0x36cc11382c30e36 0x2732217ccbb0d0e 0x3842228cfd512b2 0x17c57245d186aa) (w 0x148c42b46239bae 0x12041b1464b804e 0x10144a58ac1050e 0x356464a8e950d26)))) (q (q (q (w 0x12ec294891d0c2e 0x4b4385893f0d06 0x2f3c013885700be 0x14a432588490376) (w 0xfa2240c84110c2 0xfa6294837503a2 0x2ee4325c28709fd 0x1a4c202894b170a)) (q (w 0x356464a8e95119e 0x1c2c49f84bb0c2e 0x2f3c0dd805f025a 0xc841f488490376) (w 0x215c43085290902 0x21fa1f4c841004e 0x14a41494481838a 0xfa442e853b1092))) (q (q (w 0xfa6013885710c2 0x55453889f90359 0x3622347c1d1022a 0x2b4c7de889106aa) (w 0x3aca386c2c30ed6 0x1e7a3b5c49711ce 0x2b3c4dd470d8e1a 0x107c67047739076)) (q (w 0x1a0c06083a71a4a 0x174448f8f7910a2 0x1c2449f888d0e36 0x2402f812d0e16) (w 0x1a3c0e884bb19d6 0x220400580328fc3 0x1e4400487350de6 0x2fc440f803f0f32))))) (q (q (q (q (w 0x474411840b0362 0x21443fd80c1074e 0x80425d805f0e1a 0x74434787e110c6) (w 0x15dc2d885b30b02 0x14f401388570a52 0x212429c885d0a5a 0x19fc69240338a82)) (q (w 0x10be15a842e8b67 0x286a3f0cfcf0181 0x1f8e0e884ab00f6 0x12063f184811075) (w 0x21441d387e11736 0x12ec3048865085e 0x10be6758bb903a2 0x33c3478b8517dd))) (q (q (w 0x10be675842f0012 0x125c5c18c4b1345 0x982386c05f0e1a 0x8745f38ac513f2) (w 0x1c340e28a331076 0x12ec06388650cfe 0x2c14217886303a2 0x304422240c781c2)) (q (w 0x14840d881590916 0x21441d3811d0182 0x31e0e884bb018e 0xca442883a70fc1) (w 0x2ee400485b310ca 0x218c0e884bb018e 0x15044248033085e 0x14f4296853910ba)))) (q (q (q (w 0x31e294802710ae 0x85c0158e9300d1 0x10040ca8ac506e2 0x3860e880e10102) (w 0x2e6c07084810011 0x2124019842f018e 0x14b429c885d0a82 0x21041f488670a7a)) (q (w 0x14a4430802710ae 0x2e6c23282d88067 0x63c334866f0ce6 0x55416b80c50d1e) (w 0xcc067811514fe 0x9c42b852903a2 0x217425d85411092 0x21841f488670a72))) (q (q (w 0x1240998ace8067 0x15047798848818f 0x21a443083e910ce 0xce01388570066) (w 0x33e00b811710a1 0x3862c685932131 0x198c0d58ea309fd 0x456260852702b2)) (q (w 0x45e36b87951731 0x21242a38b3310b9 0x215c01980cf10ce 0x14841904195804e) (w 0x128422289fb02b2 0x6542948b211a32 0x165c019802710ae 0x338066))))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242866692),(3,77075957665336440587468852),(7,841883854916015371039973572633),(8,126032730542822310992363525),(10,71949901207719210303767036287300730885),(11,139103321989175),(12,83572884054150),(15,1031448024290336973),(18,8117540287062052216884),(19,118203741642805),(23,1013428127953821748),(24,1531277205459083332),(25,118207701295157),(26,1612345298024325127),(32,1148524020133584948),(33,9076694405056833142919),(34,1148536116573831351),(38,14647975850251951218706),(39,218254735982601),(41,153933305790469),(45,153933574250513),(52,10201727113),(53,1026939476591665204),(55,126035128835760960305340433),(57,77076695566629534834950196),(66,959367336481185941),(67,515044717463179285298995593348),(69,66498779274586697919266868),(71,71938096854073946101915783),(78,113260906021007),(81,7969961819877565243545),(85,12953264180),(86,8302034751047588880529),(88,16980410582),(91,1270064574820999191),(92,1139534415213011101),(93,69823915677937673894011027),(94,100609676443681),(95,1148541614803321047),(96,999917328870719671),(97,116010960257179),(99,923344037019328521),(100,84122639949876),(102,86321663205428),(103,16980385985),(104,117107988783156),(105,534838459797035636284502196369),(106,86321931657268),(108,84122639835188),(109,8449599696438547390597),(110,117108257234996),(111,86321663090740),(112,8449622218285445210325),(113,117108525670452),(114,117107988668468),(115,15502843957),(116,3800389605640955625480),(126,84023517550923424347643910),(127,9335020875832769061009),(128,139103523479639),(129,9076626847212118368308),(130,118207768879236),(131,828746454008995975),(134,69521315270119999340257425),(135,463926292661067829),(137,945856537599049875),(138,569520428339969024598348112022),(139,1052323391112170168208352215048),(141,631418639230039637474256494644),(143,968374537145409671),(146,1391629878721429512),(147,129661980063543103785771033),(151,7859002109165579575348),(153,923344037020311688),(154,247726020004995076),(167,1026874047126208537),(168,4095465449378181201964),(173,7748474770410060284051),(177,626454483118549452913366999048),(180,15237582622516415488022),(181,10367484533577982648346),(182,1148548762098712766),(183,127243242994126701935853593),(184,8191210138977971642510),(186,4462518872524992528125962727432245),(188,7637807833260030664854),(191,35738154639377),(192,16979255381),(194,869295344135151769),(196,31133049881308641494245398),(197,1040432681274671254),(201,1072094459814227520495294758918),(204,76473265962750964663812252),(207,8412688192243149996164),(208,5172633488774402086597522269307020),(215,77077212061951150754242612),(243,9408875429215654650009),(244,77077507516138489841426577),(246,19647332212727235012198422),(249,8301904129064732852369),(253,37782510824066177831075845),(258,76473081477279882985767057),(259,13134568224772871004165),(260,93091014645396300466864134),(262,95118829854772),(263,125905692565556),(265,125905155432500),(266,94569074032693),(269,125355399610421),(272,17114521772),(277,13209264929289064030255),(278,3800421137435886804999),(279,27204041017110589860069415),(282,1720444882952609847),(284,343040685466027991641699281211697637982344),(286,6778691637),(287,140204712583220),(292,9408807852129016610960),(294,940872212478506147679471886389),(295,4648863265240792809516),(307,15385156547615750807578),(308,74357719596926305678991495),(309,12819341489),(310,1477295583521316889),(311,119860794851527),(312,567044850418962585529831628948),(313,4426820438017356901738265069904900335329443844),(314,8449568153646620778548),(316,1135037413527748797),(317,9298230995219213844621),(320,14094924830806597050415),(322,1878069771338522677),(323,129756265242800),(325,8449581680390233628820),(326,6247291675880568595490194076352558),(328,609128765908023778923515134096),(329,139102986444957),(330,9076766458802043297844),(332,6845800501),(333,67103500263154165560295572),(335,9076838540038198648975),(339,15237582629110666403887),(341,557135888831655108978899394705),(342,140204712845495),(345,8154397735417671721012),(346,11400659851333719203865),(348,119860794851473),(354,1724947381122162741),(355,77077212075463599038013581),(358,12282388532),(359,12550823988),(360,12013690932),(365,572010484829167671),(366,8782498778084036313996099833708548),(367,1950094376336465952),(371,103916265316404),(372,101715899752500),(373,93394131715169874986106935),(374,846777896962129972),(375,846777896961998900),(376,828760198978109492),(377,846774597487591476),(378,846777896022474804),(380,314474552120465860267145093145),(381,123709488275510),(387,436900846740611104),(389,855785096552431766),(390,1139534415212847257),(392,373829007789203463),(393,74357129233564151250878647),(394,571996308123364846277945065629),(395,106115288719412),(396,101717107744820),(398,8302007728899263537305),(399,105565532897333),(400,101717040627765),(402,105565532651573),(405,8191340761509577040022),(408,130870721258093759498199066),(409,4612235510914549817373),(411,945824578020921707974638534718),(412,7933059331675972051077),(414,4685936918815461326880),(419,11807303351597028188192),(425,169328347815965),(429,38385719337267581029810204),(430,38387453493361539474243616),(431,69219305189674169868632270),(432,1139537709519003701),(433,9335115465172194959549),(434,103916399468596),(435,139100906020916),(436,55616380669045303128768657),(437,106115557072948),(438,106115556941876),(439,519972560624350931419116361971511870210092),(441,16980295892),(443,103915459944500),(444,139100905906228),(445,139100905775156),(446,968387731620339857),(447,35736544026641),(448,5111711971772292256281481385705525),(449,1135012671898484789),(450,1148541614803255489),(451,9298010295745312423989),(452,454896551270416392),(461,285877577249473686830997272436140987180210096821354521),(462,1783478785128718412),(463,1022615550695096493853028958263),(464,6652877967023145438139300912349200),(465,1148557009710751933),(466,1031430430359216180),(469,13209409044479287631951),(470,9408807857626910236806),(472,7563957790077264994440),(473,140200551833772),(474,76472749314289366476177553),(476,8377402766209709148557713091256373),(478,77077212075463598836686900),(479,628940642424331266672850813070),(482,4685909891720541683777),(491,162732083281937),(493,9408875429215117639853),(494,1333121018596024345),(497,129757339050160),(499,139101174431904),(508,1878069770868924493),(510,8449581681490282053765),(513,1130529414310109317),(521,9335065933273747882199),(524,463918595878100999),(527,9076798001593970188423),(529,8523368657784918974599),(531,117661570228367),(536,123709488275639),(541,12913153249393488019533),(542,224306412503116),(544,139102919524565),(549,37480131907821365780660252),(551,139103053660317),(552,9335043349846681903157),(553,8458074319959292453412463599534124),(555,169328347856901),(556,15385147562957692182545),(557,125358352932996),(559,1711436583985127484),(563,17114456236),(565,14093884498192760496175),(571,7969961819877565210759),(572,180326282944580),(575,609137833884810180351634047126),(577,8301904132362797957277),(578,139101174472756),(580,1130522268155822230),(583,932349587209011350),(584,968391031631585332),(593,292768063189942289),(596,69521425955105634350530710),(606,117112150016204),(611,1139540462862303411),(615,563005484463202333),(617,71637304380335269904613428),(619,1013431976714780829),(620,4787215711312250152694669764755508),(628,13023815693936053395461),(631,1008892088639037473),(633,7932969250889076621465),(635,999917878962077846),(637,609136020532996765652872249478),(638,1139534415548580055),(651,2555893126203498307696430466383880),(652,129661795582611912733114394),(653,14967087313),(654,1013430877068910749),(657,139102516682909),(658,67103352950413652806238343),(659,1126023616599310493),(661,76472860116368590656675893),(663,292768063861030937),(667,9408852909568586104989),(677,8302021240249377857686),(678,1013430876867109017),(680,138552692973661),(681,15975443353524182114357),(682,9076766459352336187455),(684,1139540462795194525),(688,9408807852128613900340),(696,1008927826794635420),(697,1135030266232430748),(707,9335065932173967810720),(708,237713202851774116047855476780),(709,25568739353),(711,9076766462650870865972),(712,11400650854581838192669),(716,1139534415548571801),(719,1148557008570081332),(722,140202699579596),(729,1040453574143393927),(732,1878051627853119541),(734,314474552489441279634735104029),(735,1585320401457242144),(739,140202431127709),(741,4685864854623414050869),(742,57430138351365318950174864),(744,169333179719725),(748,3800470670434718113845),(750,3689794720588882346055),(751,8043717261627418091656),(753,107603732989098573951705156),(755,195719848542213),(756,38388006895683748143300637),(758,3726679202636423790609),(759,936844940499099784),(760,972894631594598548),(761,49183971395325878987209909253798305810),(764,8449577176787116400692),(767,124825649622825273462874167),(768,18740379517029239962648584),(770,4612104899927413997584),(771,7785350241959946649652),(778,56630687752217),(785,3800484180133484429337),(786,76473007492139706985095220),(788,1139523418150256797),(789,454917442998034485),(801,2140070034721686568964),(802,38388006841624609830469661),(803,68010194893606654997430422),(805,609137834143087116481216250006),(806,1148555360443285681),(807,8449437545957214429236),(808,1585320401457127441),(816,1878068121400131634),(827,4361173675082391912446250271670324),(842,463901000605106201),(845,1148536116573946009),(850,106115624304785),(852,8191286718313780134033),(853,968380035106267314),(854,1040432131183337622),(855,4989943235330579381096770515484759),(856,846779546632224820),(857,1139548160517480500),(858,15090877873998522654752),(860,9076798001593970114692),(864,38387896273750158727315488),(866,15938558893469087686688),(868,314474552710829239463668260889),(871,140203706269886),(872,125355399684228),(873,7010483408622471749767),(874,56831150212757348933277869062998106137),(875,3481897),(876,8707732500884695056524),(877,62871780364736985262334088),(878,3449113),(879,222652312633348),(880,3318039),(881,224851335888900),(882,7748326147773932134452),(883,1878069770264739893),(884,563003285440004149),(885,213858904293420),(886,463922444504588310),(887,4612100396326377136164),(888,216057927548972),(889,3547445),(890,1860020734655873062),(891,3318029),(892,3318031),(893,67102393526067036201074820),(894,3481873),(895,557128635018352389886447853703),(896,124826092160020613624643610),(897,1992356458997280194564),(898,139104060145843),(899,126045754277442659874938942),(904,3514649),(905,3547417),(907,3318043),(908,3350811),(909,169333179768885),(910,436900847075721241),(912,3318049),(914,3252517),(916,732891332857755795227595030532),(917,3252519),(919,140204712886445),(922,3547433),(923,1771058585455820980232),(925,3547447),(926,126035017979635242799349786),(927,69521425837985653746483345),(928,217707194990636),(929,1148553160010858686),(930,222105241501740),(931,224854020571180),(932,140202833838225),(933,2361444477154332344336),(935,292768062317445137),(937,436896997912608790),(938,218254266122244),(941,238051045859381),(942,3800308532601191530504),(944,3137847),(947,1720480069539807342),(948,222657145061452),(949,38387896242242555669504032),(950,1337624619230134325),(951,7748194933777994114737284432904236),(952,1148557007966101717),(953,5313099194073950191641),(954,8449410521610939695156),(955,8523265057949247438998),(961,3547457),(962,846777896961212453),(963,5152286701149666038394332898271368),(964,3252551),(965,9408947486810162315421),(966,14942295089804420415504),(969,3449161),(970,3481929),(971,140202833535133),(973,3318111),(974,66498520984134821384265876),(975,217709342736460),(976,8486470664936548933766),(977,93089501958331363569483780),(978,292766964349378585),(979,100615582834820),(980,3542180230654153293840),(982,38388006882169101574660118),(984,8153915791976446951432),(985,8522666007170660900872),(987,3984951634066867372085),(989,186923621195844),(991,1531277205324840989),(993,85772108046369),(995,1112493574183149725),(996,9335115471767049961629),(997,140203236532407),(998,229254953082916),(999,77078282130749906077515828),(1000,139102986444974),(1005,3514721),(1006,124826276807624029391470596),(1008,549710364954001423876616274055),(1009,8117490736469223022727),(1010,1139534412393979956),(1011,1711436584052072507),(1012,80274080784516),(1013,38388006922706995980460085),(1014,2924897),(1016,3800484181233130405896),(1018,38387896273771049448300582),(1019,4685968447310246895669),(1020,1333122118241779737),(1023,66498890031595289398247476),(1027,423386195876323335),(1028,1148541614467588280),(1031,19647258416744840498020384),(1032,3394583760616229994504),(1033,1720480069539577939),(1034,846777896961876020),(1035,9335065929974743187604),(1036,1139516820946296884),(1037,1013416031312650393),(1039,2951794321361308139528),(1040,1148536116775272598),(1042,126038966321514534566322261),(1045,3137857),(1046,1867879),(1051,1265563178176503830),(1052,88520953921552),(1054,8449180796243803643959),(1055,12952436760),(1057,534854480019500388186961190964),(1058,8191061518541202309262),(1059,89467299877542889156673544),(1061,1139528917520195737),(1062,8449478081654073696308),(1063,631405037375556232685008658455),(1065,999887088273965119),(1066,631423777755140872549398274111),(1068,37780887443024900887027720),(1077,1540287703718486098),(1078,12618036870511105556559),(1079,123708011642932),(1080,2892057),(1081,14021056788617746849869),(1082,828757449729155124),(1083,118761685901447),(1084,1720444885033271358),(1085,1540282755446382614),(1086,140204712845364),(1088,3416421),(1089,3468379737510031597590),(1090,28412966809682178847457288),(1091,169328817659957),(1092,2535556245424212792762927943983112),(1093,3383639),(1094,3383607),(1095,12581143367518601535526),(1097,3416445),(1098,29319919527919614859411478),(1099,37783433354953239219109968),(1100,38388006945224996063715360),(1101,37783433323428041827393568),(1102,1148555360443424943),(1103,767561209891778574583108616198),(1104,1950106471098482713),(1105,140203706269907),(1106,3136320334185749331972),(1107,23018545174),(1108,423386195876323347),(1109,28412966863725374375903249),(1110,382851051860410373),(1111,38388006882169101775986713),(1112,9664208945),(1113,689126068594417713),(1114,1540282755446104086),(1115,1130524467246309524),(1116,9335115469570643828884),(1117,6288024878813484704637954325651478),(1118,33551012250551835888664620),(1119,5152252032179510928849073786224787),(1120,8117414157133615882292),(1121,9408839395470833500310),(1122,17114554551),(1123,3383679),(1124,6936696433976699617332),(1125,1387154319325175837),(1126,981885336094474395),(1127,139104798736604),(1128,12953575596),(1129,14906365363179621851174),(1130,140204712886460),(1131,1013430326977044532),(1132,463921344993206294),(1133,10805313600),(1134,38388006873149807222194205),(1135,3542202753600629358668),(1136,4021840619162602684460),(1137,3800434649884640452626),(1138,3137889),(1140,8302007694811517321352),(1141,209460992073781),(1142,1148555360443490497),(1143,360326455244300296),(1144,4685936901221664595997),(1145,57430876266165912873386128),(1146,11400650843037771669540),(1147,1148519072331612310),(1148,3416405),(1149,8191178622027387027601),(1150,29319919527919614859722784),(1151,2892097),(1152,4686036000755102965813),(1153,140203236270257),(1154,972894631259168916),(1155,3449173),(1156,6789108968389319204997),(1157,1148557005885464733),(1158,572010484829167648),(1159,14093884496543291547703),(1160,463926291520258101),(1162,7010469897823791005838),(1163,1387144423049437213),(1164,14093884498193162969135),(1165,84122639433780),(1166,139103590645948),(1167,3320765255823988736044),(1168,9408839381174766108724),(1169,1139511871331786804),(1170,9076626847213796114495),(1171,8043753310768690602117),(1172,12986944728738264948768),(1173,1148524020201029785),(1174,9298154414233064145051),(1175,990910129816936500),(1176,999920074092650643),(1177,15053106167432971141196),(1178,3394583752916427022344),(1179,2213847999418284032008),(1180,4685765761687045447728),(1181,7969700589106596290695),(1182,9408870902522121977908),(1183,3416373),(1184,139103322087612),(1185,139101979771037),(1186,689131017068421252),(1187,8302007724501015724182),(1188,15368380455),(1189,1031444175731146949),(1190,4685909891720541642807),(1191,139102986444973),(1192,1139511321576022068),(1193,3579051193653321211912),(1194,186923486994517),(1195,3514709),(1197,8301994186211859808392),(1198,123709488152729),(1199,3383655),(1200,1720444883154198590),(1202,9335052421375286984858),(1204,9408663727593414115380),(1205,1878047778421571637),(1206,1148541614534819993),(1207,1139548159778988084),(1208,115465033918152339079282710),(1209,7932928714642998607924),(1210,37781330218940160975093792),(1211,7969682573058819367045),(1212,37783433323425291303395373),(1213,1391681012522254396),(1214,14020097521897922011165),(1215,314474552304843223513463930918),(1216,11437553318590417354790),(1217,38385793119740276106379296),(1218,38388006873149807692054560),(1219,1878068120661958733),(1220,2629929),(1221,5152286703870634715870868393869454),(1222,628941247698974383220416757902),(1223,38388006895661207953637405),(1224,13023838211936069525533),(1225,4649079455616703496238),(1226,4095636601008770613294),(1227,55617155432282650738958397),(1228,3449175),(1229,4685864854624353656887),(1230,1724930340168548422),(1231,3579091739247529984008),(1232,3579082725450534092808),(1233,3579091732649788833800),(1234,140204712845519),(1235,38387896201690914952200230),(1236,77078097834450904772173977),(1237,1842126185061154841),(1238,139100905914420),(1239,3449129),(1240,7261734054629727131314445433454662),(1241,38388006895683748747452445),(1242,37783433305411993446514748),(1243,37783433305410893599178784),(1244,1387141674270367780),(1246,9334845229950213267601),(1248,187472101801992),(1249,139102919516317),(1250,11806488200064608370720),(1252,1540284404982276118),(1253,38387896215219308503482400),(1254,463926290983346229),(1255,9076626847211917049908),(1256,3121495),(1257,3514711),(1258,106115557081140),(1259,9076626847213527859350),(1260,1711437685778513980),(1261,567042432382932494873013756052),(1262,29319919527907518889558048),(1263,9076694401206528942132),(1264,4612235510912603635741),(1265,37781330218939061262123040),(1266,1013428677844246721),(1267,37783433305411993916112928),(1268,29319919527919614054105110),(1269,140204578291884),(1270,37783433354935644885319712),(1271,38388006945207401125904416),(1272,28412966863738020437475350),(1273,22884384793),(1274,2398355985746635202568),(1275,1108005919353659542),(1277,12953518237),(1278,1531279404817883218),(1279,37783433323425292444385340),(1280,1945623764675502140),(1281,1040437629412630681),(1282,8080633274370245238932),(1283,118210452439092),(1284,76170591772475986719899784),(1285,8191210155471317213334),(1286,1261023840260243473),(1287,1477237308465381401),(1288,563000536660975669),(1289,1787976884513071108),(1290,15385147574503101579341),(1291,1148557009710989502),(1292,846777897297674292),(1294,68725181423645),(1295,21104030009139818044563183467112267805),(1296,4685909894469455093782),(1297,1441205211435073553),(1298,15385147566807593812028),(1299,37782916814591228576940092),(1300,103915527053364),(1301,1878069770600489020),(1302,15385147558010427047996),(1304,29319771904422479869100076),(1307,3726656680786439381000),(1308,828760199582089268),(1309,9076667380160533831731),(1310,71333560125763489279221905),(1311,972895730703843460),(1312,463918596079779865),(1313,229254349103172),(1314,628940642424331268322118254734),(1315,3579082725447983898632),(1316,1720444882952634419),(1317,22884327446),(1318,154487088627780),(1319,9408852905717811847220),(1320,4686035991410395062301),(1321,12987070831177568067609),(1322,31133049903827740552118294),(1323,1148548761762848891),(1324,140203706269875),(1325,3394583760613008416790),(1326,1148553160883396798),(1327,1261038134381191175),(1329,454892702778261529),(1330,153933775577093),(1331,1396172513025105942),(1332,15237402456538739040278),(1333,153933775577110),(1334,38388006873149807557795872),(1335,454892702778204182),(1336,8117526762517664342163),(1337,62870636653085369849487502),(1338,37782510945680962305302560),(1339,7674624745370176069774),(1340,119989466688488443333550105),(1341,1333121018595950617),(1342,7748434238013413949587),(1343,117110270566547),(1344,1148553160883421371),(1345,194065949990920),(1346,436899745752383505),(1347,29319845686888028522807328),(1348,1040455223410811033),(1349,68010194880066166482673797),(1350,76170628670472686065541273),(1351,4095636594410358407207),(1352,631425590848695363870840299673),(1353,999917329071923353),(1354,1585320401457348685),(1355,139103590383803),(1356,7674552683927042113669),(1357,309514329740872973494287368224),(1358,972895731307806868),(1359,4611978778793593774105),(1360,572025877857476637),(1361,279063612273551649827625335398350118338705),(1362,47834460495901),(1363,68009087940328049276493959),(1364,162730942447641),(1365,15101321425),(1366,1612349146651058246),(1367,15237506057473788264470),(1368,186922815889437),(1369,869298094457880736),(1370,732916119748294632485666734116),(1371,1531292598487629853),(1372,66497856833787026402869393),(1373,8523409190731657134287),(1375,4612122919273859915805),(1376,118209782145156),(1377,423388948346871830),(1378,106115557081245),(1379,140204511600823),(1380,66497856856305024539598900),(1381,869298094525046944),(1382,436896997912608776),(1383,9663881225),(1384,31133455808773400576704534),(1385,1787959290313760772),(1386,123709488275616),(1387,74356280539203979342659716),(1388,38386863053417298511839264),(1389,8301827553025110147208),(1390,38387490413869084560539692),(1391,14943393974161281957892),(1392,959367336950964276),(1393,12544475102787488333876),(1395,31133418946813200335077414),(1396,188567922065416),(1397,106115490054304),(1398,1013428677844263072),(1400,9334881253798960111668),(1401,7121298999747529670801),(1402,106115490054289),(1404,1040432681274720431),(1405,38388006895683750760792096),(1406,549711270762787296477539614862),(1407,9408708773487305965734),(1408,9076811516241478590614),(1409,115464222261430136812830767),(1410,990898032773144724),(1411,139105000005820),(1412,65287787225962336526418065),(1413,1585320401456832529),(1414,968391031027605556),(1415,1148524020200898612),(1416,1022420481855488052),(1417,140204511650014),(1418,1013430876397731997),(1419,12654930343813439741990),(1421,126457864577158),(1422,4685909891720541544477),(1423,1135012671898640540),(1424,1013431975707943069),(1425,9408839377876499710124),(1426,38386973868998526354579500),(1428,1013431976244813977),(1429,1720444884026351671),(1431,1013427027301343385),(1432,391859900516638745),(1433,123709488275649),(1435,886403153092134329877170602060),(1436,1148524020133707828),(1437,8781650092566125265041),(1438,959372835784204340),(1439,6494006103054195196039),(1440,1148541614467752086),(1441,7859020123015071555636),(1442,64382863906313925882445969),(1443,139101174472878),(1444,1135011021691519029),(1445,7969952822022145908869),(1446,1720444885033402430),(1447,1148553159809417388),(1448,140200014716980),(1449,1130533264211607716),(1450,626468994951359377009343496244),(1451,4021840617514677665841),(1452,27917549593),(1453,695760084810712847836158271513),(1454,1148513574035103796),(1455,130868544510761265497579528),(1456,1013423728363749521),(1457,118208037281844),(1458,35738288857105),(1459,84628128138279866016727065),(1460,1139548157161881652),(1461,1878056576125411364),(1462,4685909893919564873760),(1463,12987079838376621506589),(1464,1396163717401862163),(1465,1396149973036507155),(1466,12987079838376621940768),(1467,38388006895682650913603616),(1468,140200686092304),(1469,959370087005102132),(1470,38386973864503724162400288),(1471,1013427027905290373),(1472,8043753310768959438996),(1474,1031446924644491461),(1475,108313439338637),(1476,1612345298024710199),(1477,1477236207812550661),(1478,7707625171273383367602563061235756),(1479,38387896201692564689485856),(1480,8117540287063797243956),(1481,9335025395928627650612),(1482,1148557008100319445),(1483,1148557007496265916),(1485,14967038156),(1486,14094708658021262041135),(1487,1477236208819634201),(1488,1013430327178862752),(1489,1148524020469465248),(1490,12581242458804897357860),(1491,106390084249001693230407705),(1492,2398355979149968146440),(1493,564567156693471044645457993780),(1494,1819489987679600669),(1495,972895730905170073),(1496,140200686092433),(1497,1612345298024783927),(1498,121510330744989),(1499,995415378712182941),(1500,14429642884),(1501,4685765758938131988509),(1502,1616826354777866278),(1503,140203706294465),(1504,1148524020469547165),(1505,1148536114761842854),(1506,8191322743263783526545),(1507,28789964825),(1508,42207532655818064223487422742362464392),(1509,140204712829111),(1510,1148539963723669556),(1512,19931594777),(1513,140204511576166),(1514,10367633169960086642720),(1515,1148539965200146604),(1516,38386973733881740769075225),(1517,18790744089),(1518,886396201584064473090490728452),(1519,9408875427566454497470),(1520,119696643221686665118744605),(1521,123710025162956),(1522,968378385771675814),(1524,4021840609816753848364),(1525,9408947485158680010804),(1526,140203236507838),(1527,990910129817288852),(1528,180325276237849),(1529,115465402853049207104331808),(1531,11806488233050628382752),(1532,1477234009930588168),(1533,1139527816062410804),(1534,1139541013154799748),(1535,1824027674583752780),(1536,1148555359436914878),(1537,1333121018260299781),(1538,4686022494356817584183),(1539,154484605239304),(1540,216192575470772232),(1541,97018510872071210799415301),(1542,9335020892328060756020),(1543,14093884496543492988990),(1545,623989487689483388551901184148),(1546,140204712927447),(1547,140204712624301),(1548,140204712501300),(1549,69823436044575705507471492),(1550,732934859205438427042565881864),(1551,1783495277937418316),(1552,932341890627543180),(1554,1148553159809441949),(1555,4021840617514677665836),(1556,4095636594410358423596),(1557,5172554243986944112202939708252212),(1558,8191286718314249896081),(1559,222105711362097),(1560,4685896367176019271718),(1561,19647332235245232545071112),(1562,869298094457880628),(1563,3394583733124747821061),(1564,29319919527907518755242016),(1566,12987070831177568526368),(1567,391858251249369095),(1568,21104029984379203537949636565013889032),(1569,66498779337622248556773400),(1570,12987070831177568362525),(1571,12953534641),(1572,14462706768234515324934),(1574,117107988676660),(1575,1878109354898235477),(1577,1715907196182986784),(1578,194067023839240),(1579,9076811514592278274183),(1580,1148541614736203933),(1581,1022615549772223291440935460919),(1582,38387896273767753061204000),(1583,1720444885033402462),(1584,1148536114828992564),(1585,66498484090637877402304657),(1586,8458527413569567915116554631888940),(1587,140204712829133),(1588,936844940499099788),(1589,140204713099439),(1590,7859141735599918260276),(1591,12987985061900917964832),(1592,1603350193599430733),(1593,77076548127799228436258961),(1594,11437445232199360462895),(1595,108210298300759652438523911),(1596,7859258839083149664308),(1597,792320012116512377211445583925),(1598,7674638256168252850309),(1599,119860794867909),(1600,1896240299089592345),(1601,14020088513050138124341),(1602,7969961797884983779461),(1603,1747456585514975276),(1604,1013423726082072711),(1605,1585320401456799761),(1606,7674768868804790558865),(1607,539799287857172058024212349070),(1608,9408825852231861542964),(1609,9335065929974743072916),(1610,139105000005852),(1611,9076770979995400216723),(1612,9408708772937080184977),(1613,4990042280206309504203040901742740),(1614,31133418946813199999303688),(1615,1013430876934512785),(1616,247607655226182272561078116356),(1617,940923894979775973805147693064),(1618,7969822190145161560199),(1619,309514329740872988338164072470),(1620,7707625171273383336068569576620076),(1621,990912328840544404),(1622,71333744647247421903184017),(1623,1148539963119689881),(1624,15385021457220860780550),(1625,9076770979996407218326),(1626,186923755470933),(1627,1540348727217864726),(1628,855785096552194183),(1629,1387177408398270509),(1630,1842020078028251140),(1631,1148541614467678398),(1632,62568921720526574835605640),(1633,1002816060207492161224199684100),(1635,77076142299432357417246854),(1636,226504764604424),(1638,77077212210585881980117137),(1639,1540353673946374166),(1640,8449437545957482864692),(1641,3579078225696647258134),(1642,114859759342597481028755488),(1643,186923352809557),(1644,93702081476068454808363030),(1645,990910679573217413),(1646,309513120667416354780671737885),(1648,8486502186286723874976),(1649,1585335794821341216),(1650,4612068869479248314397),(1651,17114579119),(1652,68009973514637530899406941),(1654,38388006841624610300231709),(1655,8301967182757513920662),(1656,140202162692249),(1657,8302034753247350743200),(1658,140202833731774),(1659,2398315440155648008200),(1660,454911396824932377),(1661,3579082718850914066440),(1662,8523395679932775022742),(1664,7969961819877632319636),(1665,8191286701821307068551),(1666,140203706294462),(1667,17114456254),(1668,9335178530960543547549),(1669,1876070),(1671,9076770979996205965462),(1672,990910129816969240),(1673,19647332235249081641074710),(1674,11806488217657465561105),(1675,14093884498192558989367),(1677,8449622214436684669076),(1678,1148541614534819985),(1679,932333093527847048),(1680,8191327264457945718919),(1681,1878056576125411381),(1682,9076838537839242788999),(1683,9076770979996205637767),(1684,1013428677710028960),(1685,8302034752697594519705),(1686,8322211925),(1687,115457101809195093984813111),(1688,123709957972125),(1689,7121289990348714901657),(1690,1387177408264028189),(1691,959367336481046660),(1692,8302034753247350726816),(1693,68010194789996373361197108),(1698,75864707303714712369528861),(1699,1148538315932745878),(1700,139102986289204),(1702,11437553318590417354774),(1703,71334740861516989099909253),(1704,2695489),(1705,140204712960188),(1706,9408771827179080302737),(1707,7563957791726800871560),(1708,139103590424753),(1709,1139536614906896436),(1710,11806353092076257116189),(1712,9076811514592278274198),(1713,68010047175511386971357332),(1714,7932955736241568268438),(1715,140204712960220),(1716,9408708772936409096342),(1717,463918594066366486),(1718,115465919361883271307444302),(1719,4612235508163019161645),(1720,8302007711856162185364),(1721,1441256895997812796),(1722,1387177408263913501),(1723,1148518522240155798),(1724,1932097572630437905),(1725,3468379729264097099801),(1726,1148515222295814196),(1727,1040453574210543748),(1728,8301958157414907936913),(1729,8412688192238989238404),(1730,2213847999418753818632),(1731,1837528577726980174),(1732,38386715538020300621275180),(1733,1148541612991152304),(1735,959351393092788276),(1736,15237433991081979469849),(1737,999917878961578119),(1738,1139548159443722414),(1739,549711270947254737214635131022),(1740,3394583743570578186262),(1742,8302034750497363517593),(1743,8449626711987856973876),(1746,153935990169617),(1747,8302034753246813757468),(1749,9335065929424986906676),(1752,37781182613461273455771652),(1753,4686022490505305563183),(1754,8117288054694178087052),(1755,1860047126156558374),(1756,4686036005155699957847),(1758,1585320401322909713),(1760,1130524467044843668),(1761,1441220604597608465),(1762,63473212934650551908290633843758972972),(1763,1013430876934627488),(1764,140203236532443),(1765,11843381705806361255968),(1766,1031424930250530868),(1767,7748194942240954539450896461865004),(1768,1013431976445812881),(1770,139101979811997),(1772,125357547421861),(1775,139103053717710),(1777,139102919041076),(1778,1540287703248216083),(1779,122113314134169622902423577),(1780,140202632208556),(1781,3468379745756368805910),(1782,4612077878327770497053),(1783,986407079945412756),(1786,423386197889835033),(1787,42207532655818064186526375102639046791),(1788,1148541614467260561),(1789,119998506430757941471871001),(1791,549711270910478341008260219022),(1792,89471284000410157895974916),(1797,1112490274037334068),(1799,14020088513049064382509),(1801,38386900045993434027507756),(1804,1022438075987951764),(1805,9335083942172886859828),(1806,871547570167862391244243435552),(1807,119311306506264),(1808,86321931657350),(1809,114859759342613973703311405),(1810,69520577224711166858862737),(1811,14906410399176231149600),(1812,1477234009930588228),(1813,999917878961954963),(1815,139104060407987),(1817,8744747577974843482260),(1818,7933050317332106633369),(1819,1531298096515555406),(1820,1648378493358686257),(1821,38388006751547119590703133),(1822,106690655276233193636855816),(1823,3320796782121629925382),(1824,8117526774614707970100),(1826,9076870067985173766183),(1827,1139532766214004893),(1828,1333121018596032520),(1829,1396172513494884405),(1830,27204041026120537960800260),(1831,1013430877068820637),(1833,463926293131092053),(1834,18790686742),(1835,162730942431257),(1836,8781663611061588770958),(1837,3726512549107098583048),(1838,140204511649982),(1839,116561924366485),(1840,125358017388681),(1842,5111724360241326109880549926764700),(1843,8302034749398522790045),(1844,1013430876934185105),(1846,62871263923462413162258574),(1848,15237582618667923464254),(1849,11843381709105365966910),(1850,8117414157133615939717),(1851,3800267998004917886980),(1852,563003285440045109),(1853,3578961118363514093593),(1854,37782252628212986168188974),(1856,11806353092076257017881),(1858,1396172514904227895),(1859,124833028320445410897748006),(1860,436895897662758937),(1863,1860043277261791270),(1864,1860043276791988246),(1866,11364333886019655467061),(1867,12987079838376689066064),(1869,4612235513112969232461),(1870,1387164214594281522),(1872,1724914395572043824),(1873,15436669071),(1874,186923755413586),(1877,15237506057473788207159),(1881,14093884496543895789647),(1882,180333262274585),(1883,1531292599561445461),(1884,1540300898462031959),(1885,886396201584064475838799822852),(1886,2398337965299872088068),(1887,1333121019401314312),(1888,1603336999258464261),(1890,9076622327119615262772),(1891,14943123725194264461318),(1892,180325276221465),(1895,1585320400853245984),(1896,1950163646374445088),(1897,1819524072808636460),(1900,1612356293946564646),(1901,180326417088529),(1902,1860043277261791287),(1903,14020088496555651866684),(1904,1040435979809603719),(1909,140204712927415),(1910,15436406927),(1911,4612235513111626752032),(1912,89471357796394751366332422),(1913,140202162528413),(1914,153935319080967),(1917,14093884496544365289527),(1918,77077323026175359179792536),(1919,1819484489450373164),(1922,9408708772937214402710),(1923,74356059178275094828253334),(1924,217707195015185),(1927,7708107968795214563182757754085408),(1928,1333125416642519048),(1929,6936818032816577216652),(1931,7305658333200229924999),(1932,9408695262138332397718),(1933,1783494178157273166),(1934,1216014784571498502),(1935,14020088496555383365692),(1936,140204712976577),(1939,1148557008100139191),(1940,17114325164),(1941,1639370194458026028),(1942,1441221704109383712),(1945,17114456257),(1946,2361444477154332286992),(1947,1639370194458083389),(1948,1819489987813892140),(1950,123709958094993),(1951,1139536612960993444),(1952,562200971077393060812306056756307226378284),(1953,1148557008100360244),(1954,4685936918815998222391),(1955,139102986289309),(1958,37782068115712061126942728),(1959,1031441426817859781),(1960,1603338098971279396),(1961,1148557006959206557),(1962,95669055627419),(1963,9335043388883103547537),(1964,12819292332),(1965,68916446482411162749247630),(1966,57430433499270498303000721),(1967,1387177409069375541),(1968,12282159236),(1969,936832844864520327),(1971,67102135280663800793243798),(1973,1585336894333091919),(1975,1108002618603675700),(1976,1540300897656692758),(1977,10268893316),(1978,123709890871453),(1979,123709554950301),(1980,1396185707164639279),(1981,841827035144207538489986695172),(1982,15101321420),(1983,1139534415145468057),(1985,17114456239),(1986,841827035328706507723679875078),(1988,17114587340),(1990,79171347030041),(1991,1148557008100360349),(1992,3210003715043231006745),(1993,6789185535630768283700),(1994,2576175537620538743601358491303982),(1996,67102983966009075858382998),(1997,4685909891720541642777),(1998,1139534415078359193),(1999,1148557009710989532),(2000,139103322153113),(2001,140202833862860),(2002,79169199546393),(2004,8302034753247350751377),(2005,314474552489432276285918773270),(2007,37782363340203724858834988),(2008,1148541612387131545),(2009,9408839379524223475862),(2010,123709689569484),(2012,123709823844512),(2013,1013428677374476448),(2015,8080633258976881049740),(2016,7674777876553801015432),(2018,139103322218702),(2019,1139537705760907317),(2020,139101174423705),(2021,7674638256168252833927),(2022,554661822953447996015993102484),(2025,8302025742199201210521),(2027,56631627276341),(2028,6288309586581752468477132283199494),(2029,4381456084685895995358424278106148),(2030,1387164214594297909),(2032,1072094462027890865181628301337),(2033,1950115267661455413),(2034,180326417072145),(2035,3726535066004113006600),(2036,8117526774611486359576),(2038,1261061223655587857),(2039,1769967985911013454),(2040,7674764365205163180177),(2041,14906410399175895416861),(2042,38386900045998382567800838),(2043,93091088409850747937857542),(2044,28412966764657727915630614),(2045,1585320400316006429),(2046,55531176370229),(2049,6490685539258284913163526734315549),(2051,515044718533180521813973803150),(2052,835684),(2053,1892452),(2054,12483698833),(2056,8117526774614708133940),(2057,140203236507841),(2058,1441187617906622493),(2059,2695441),(2060,1148541614467506348),(2061,4686035998006323953693),(2062,8707894651364685422644),(2063,139101174177846),(2064,83569796636727),(2065,14228693133),(2066,226504093499400),(2067,9334881261495541506100),(2068,9335083923479846879284),(2069,117108257235078),(2070,4612122917624860950560),(2071,1720444885033271343),(2072,1013431426824708302),(2073,123709890928846),(2077,229254953099349),(2078,1148541612387131542),(2079,140204243116222),(2082,1531274456545738758),(2084,1333090231263731720),(2087,195719848419333),(2088,38388006895679900658098201),(2089,4611978784842451255318),(2090,1878051627853266950),(2091,1477288986585784345),(2092,38388006841624609830600733),(2094,229254953140309),(2095,38388006895679900658098193),(2096,1724948480633724960),(2097,454896551270285337),(2098,96718751479049958212427805),(2099,1032469801378655070058145005574),(2100,4612140935321771155488),(2102,1585320400987480096),(2103,7708187255893969360899243682308125),(2104,114860939934234693262360653),(2105,1477234009796354073),(2106,1751935993403334700),(2110,1842040971433844782),(2111,229254952878133),(2112,37782068115730203068801032),(2113,9076838533990616522902),(2114,38388006895683748143276049),(2115,7674777874904533672081),(2118,1333162803259154440),(2119,37780887443024900887068680),(2120,11363757335096324431901),(2122,7674683292164526555269),(2123,3579082699059235004424),(2126,1130522268021588116),(2129,4612122919274396745760),(2130,17114456127),(2132,96725429056282854917644313),(2134,842263300809064500),(2135,1860043277530087479),(2136,19647332212729982784610326),(2137,8449599694789078458420),(2140,11364063645848260018229),(2141,1878069770600226845),(2142,37782510923150869070585881),(2143,66497856775238581174181940),(2144,8302034750498168823961),(2145,64986551926765506207555719),(2146,1139540462862049332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c4a581051a1d 0x14ec42e8e1f19b6 0x233c33686931092 0x247430b8c9506ea) (w 0x215c091852909ca 0x176c3158850832b 0x241f5886508ee 0x336c26d80cb1836)) (q (w 0x217425d8e1f1fd2 0xcc091852909ca 0x2122065c02710ae 0x218c065853b0526) (w 0xcc2948867032a 0x32e430802710ae 0x217442484bb1885 0x218406585390a82))) (q (q (w 0xcc091852909ca 0x151c56a885c8197 0xcc186886703e2 0x656065802710ae) (w 0x212410bc5050639 0x9c42b80cb032a 0x12cc47140278066 0x1544a94033896a)) (q (w 0x25ec443405587ea 0x20ec56790968197 0x9866108444832b 0xa4e4d28ddf0ee1) (w 0x35742dd8ffb1649 0x24fc3c087df2152 0x71c38587110e26 0x15dc5ca42d78692)))) (q (q (q (w 0x42ec3ef88670b76 0xb66013870b0e26 0x170218ec56b0ee1 0x1e043ef85bb1e1e) (w 0x1c2c38887131126 0xc8408e83b48653 0xb5c42b81db07ce 0xb6485d886910ce)) (q (w 0x1c7409685770e16 0x6ec013819500be 0x23b20cac84110c2 0x65442441db8cf6) (w 0x247c1ee8c26832b 0x174438d869f19c6 0x24fc44986d70fbe 0x1604385870f0e26))) (q (q (w 0x17c38e812d0af6 0xe9c19042d78d0e 0x22ea16ccaf50d4a 0x1f8a1dac8510642) (w 0x243f08b9b0ad2 0xdf408e83a70672 0xce60e884bb14fe 0xb0c07880ed1fb1)) (q (w 0xed64208851076a 0x9c065833910a1 0x32e77988690d0e 0xb8446881f71959) (w 0x214419082c307be 0x183419c82bf03a2 0x9c49f88930d3e 0xcec77988690d0e))))) (q (q (q (q (w 0x30a43b343dd8196 0xed47bc83df056a 0xce442088510642 0x1d7c3eb882f1ed6) (w 0xcec1a2835507ba 0x71441d82bf0196 0x744434868705ae 0x65429188671de6)) (q (w 0x215c013884110c2 0x125c63d88688197 0x219c2e0831d05af 0x1c4c19487810fbe) (w 0x17c38e812d0e22 0x210406581c7004e 0x31ea065c19510c2 0x279c41484970f06))) (q (q (w 0xd2c34389d9136e 0xc764ed8444832b 0x196c25a842d1d75 0x132c1a185c110ca) (w 0x257c3ef860906a6 0x218c49f88f90b72 0x15438587090e26 0x6ec5ed823d1d12)) (q (w 0x32c42e8861004e 0x1a7c43343399082 0x7dc0fc8f3f184e 0x197c32b849705c2) (w 0x132c66b833b0b82 0x23e444985b90fbe 0x1c4c1f583ed127e 0x2f6c38e89350e16)))) (q (q (q (w 0xb8611e886300be 0xd0e42b837505b1 0xd4e25983ed184d 0x132c268869f1ed6) (w 0x1c4c47c88930fbe 0x1a7a1dac6870e16 0x224c26584d106a6 0x1b6412b435391f2)) (q (w 0x19c0c6801b02ae 0x18647e58c690032 0xafc09984ab00f6 0xfa64fb844487bb) (w 0xfa2217c68306fa 0x1e47128c210cfe 0x10bc19083df11a2 0x3ac1ee8b9b09ee))) (q (q (w 0xd5419d83b51caa 0x21a41a188670dd2 0x71441d8ef3057e 0x8f443182e1036a) (w 0x217443080270a1e 0xce442488410196 0x160461342e190ae 0x30f42e08b750892)) (q (w 0x224c3ef84d10d3e 0x1a1c385871311f2 0x17046a982d68673 0x16e43c087df0676) (w 0x1c2c388871310c6 0x71c5ed823d0e3a 0xb840138e7910ce 0x218442080cb10ba)))))) (q (q (q (q (q (w 0xa1c1f184f48197 0x2c1c22786630cda 0xdd430b8d59123a 0xd5c092888685af) (w 0xb8632d8db6824b 0xd0e060860317c9 0x30433a8eed1ac9 0x165c18943b59d46)) (q (w 0x3bcc43443138d06 0xfa6599885687c7 0xad468544498196 0x27ec43488491a6a) (w 0x217411e88631012 0x214419082c30892 0x32c42b80cf10ce 0xd0c1da42b59082))) (q (q (w 0xcd428f88cd0186 0xb642e981ad0362 0x20ec2568597074e 0x2f6c02d80eb036a) (w 0xd5c2dc870b1caa 0x33c433802702ce 0x217415a80cb10ae 0xed216cc8410892)) (q (w 0xe9c08e81b10c12 0x8f443182b50b2e 0x21240f5844910ba 0xad6065885705b2) (w 0x217216cc5971789 0x38420943439422 0xbea224c5010aba 0x21243e180cb1c76)))) (q (q (q (w 0x3d7c42842fb856a 0x276441486f30862 0x14042af80bf10d2 0xad41a580cb004e) (w 0x1c2a1a1c8670686 0x120642e8bdb0b72 0x32c280855d09f9 0x32fc1dd8850892f)) (q (w 0x2fc075855b024a 0x219c17d88691682 0xd242408501092e 0x32c01388490f86) (w 0x496420805f056a 0x159405c852b10b9 0x4941a181250196 0x306a05cc2b5004e))) (q (q (w 0x6c2065cb8119b6 0x26442e04125876a 0x7646cb8124856b 0x38ac34181111ac2) (w 0xbee6ce8ea30a0a 0x6c443183d5160d 0x13e47518663139a 0x387c25d886509ee)) (q (w 0xf9c08584e50246 0x218a1a1c0b903ae 0x159c22884db07fe 0x5145838e6088a3) (w 0x40ac331833b153a 0x2e6c27c83431a06 0x387c25d810b03ae 0x111427280b90246))))) (q (q (q (q (w 0x214442b844108a2 0x217470f84bb10ca 0xd0e27280b90246 0x219c1ab88eb12f9) (w 0x214443088490686 0x17f420788a48687 0xfd41f6865b18ee 0x1d644ab84d10f7e)) (q (w 0x16e4443875f0fe6 0x4c427d44518586 0xf841f28003027e 0x1924128829d042a) (w 0x198c3368b530ca6 0x6642b8846108ba 0x356430b891d160e 0x4c41ab88668263))) (q (q (w 0x89c43184510676 0x1aec1a184c5021e 0x215c42480b9004e 0x4c6432885110c2) (w 0x4fe4348cf10171 0x354c43341998262 0x218c228833b06ae 0x66442e8fd7044e)) (q (w 0x9c432813110d2 0x4c642888611092 0x387c25d8ddf0195 0x2eba065c4e50246) (w 0x11040658199883a 0x48c272885d1c3e 0x21a210ac0e70172 0x8044c7829d99e2)))) (q (q (q (w 0x212405c860910c6 0xd0e43382c310c2 0xd0c1f0ca1d10b9 0x2144098821510ce) (w 0x9dc59f41319092 0x2d241c3883b0476 0x15dc43483df210a 0x4940228c4710ce)) (q (w 0x38d427982d31f92 0x21240eb83a70d56 0x11605c831b0222 0x292210acddf129d) (w 0x231c17182c1124a 0x25f4414881d0de6 0x1a0c18d886110d2 0x2e454985770222))) (q (q (w 0x85443383ad06ae 0x182468788630402 0x139425d8e1f08ee 0x1ddc34188490246) (w 0x44418d8861008a 0x80437742e38172 0x219c19d860910c6 0xb8c42e8fc91406)) (q (w 0x9c4308131008a 0x221a022c8570172 0x21241ab88510b22 0x1a1c0f88ad510ba) (w 0xc3443381e710d2 0x4c642b80b9008a 0x2e4282831b0625 0x27944fb8e6483cf))))))) (q (q (q (q (q (q (w 0xc3428285970216 0x79c098867f03e2 0x215c02281f115aa 0x7045dd40458172) (w 0x4c6424829310d2 0x70405c8e3b0539 0x79c098886683cf 0x89c22841319092)) (q (w 0xd24013813110ba 0x2bb2098c0451092 0x14142cc8fc503b2 0x22342ca83b883cf) (w 0x245c478875110d2 0x2e409888610a0a 0x4c643280451092 0xfac5c2891110c5))) (q (q (w 0x1141a48ddf09b6 0x48c70f84bb1092 0x323a171c4e50172 0xe2c41d8be503aa) (w 0x16f44d9849d13ee 0x349c02288490382 0x219c2bb8cb3007e 0x48c70f8d0f05c6)) (q (w 0x1a0c08884bb09ca 0x214405c87a11526 0x2e414e88650262 0x1dec63d403f90c2) (w 0x16e415a85bb1ed6 0xa760e083491322 0x2144156885d10d2 0x11443080270262)))) (q (q (q (w 0x219a156c849007e 0xfc42e82ad143a 0x2e40f3803f9092 0x32d4678885c855b) (w 0x255c3bd906510d2 0x218c7ee8759127e 0xd2405c80270c12 0x11401f88611092)) (q (w 0x27dc24380ca856b 0x21742818a931966 0x1140138869053a 0xfc33f88611092) (w 0x2e415a88510222 0xa4c073885c8197 0x65201fc03f0196 0x11442481c1004e))) (q (q (w 0x4fc01f886710c2 0x212401f886707c2 0xbea065c431007f 0x219c55088690b2a) (w 0x2144065885d055a 0x2e401f88490262 0x16645448fc48263 0x4fe09880b9007e)) (q (w 0x32c42e84cf2015 0x114424890110a2 0x4fc43381310bee 0x218c72d88508197) (w 0x1824860805d055e 0x16546fc88a31076 0x4c406588690c6e 0x2e40228349007e))))) (q (q (q (q (w 0x38dc710403f9092 0x3acc4728f6a808b 0x4c624e89b48197 0x1114331866d0c95) (w 0x356430b8b071736 0x4fe1ba8dd51386 0x1e3a0cac3530ebd 0xfb47f2881105c2)) (q (w 0x127402e86bd17fe 0x267c79588968527 0x1a1c02e849d0526 0x2e6c19584448527) (w 0x20ec15f83b11982 0x1d1437587fd0526 0x654725838b072e 0x1a1c6b780cb1b66))) (q (q (w 0x43c431813f10ce 0xc6c42882270586 0xfc0f180270282 0x2e4085850310ba) (w 0x279c2bb86fa853b 0x24241ef833b06e2 0xa4c41d81cb057e 0x1d14375871f0ffa)) (q (w 0x392c1c583970de2 0x43c6b78db3032a 0x59c09182270586 0xf9c43386870196) (w 0x4c2156c85703c6 0x2a8c1ef883b0676 0xb542bb8b9b188e 0x1aac279812505a6)))) (q (q (q (w 0x1a1c1568851074e 0x42c14e83e710ce 0x215c0f18865004e 0x2e4281885d007e) (w 0x9bc73686a88263 0x2ebc43b80651d46 0x15a42228b9b1696 0x340468881450aae)) (q (w 0x48c06b84bb0216 0x111c309429d83c6 0x12a42bb8b9b1132 0x1c7c3fe82930396) (w 0xe5c37887450dd6 0x32c0ca8e4b0716 0x219c3438d6f1b66 0x48c013810b027e))) (q (q (w 0x218c11381e302ce 0xb0c14e885d021e 0x4c4051885110ca 0x28e42b80b9007e) (w 0x43e64d84c31611 0xfc42b80a307c5 0x2e6c223876e8147 0x95c04881ab0aee)) (q (w 0x130c0ad8155137a 0x2415182a903ee 0x1840318247048a 0x25840a1883b0092) (w 0x1f6c41a80451b7a 0x18bc31888f90dae 0x1d7c3b187650e76 0xe4c18f89810fee)))))) (q (q (q (q (q (w 0x73417b82270586 0x21a41e0810b007e 0x4152022c0b9004e 0x26843eb8415081e) (w 0x17424e81c91b7a 0x11407f88508263 0x4c441d803f0172 0x28444334045804e)) (q (w 0x11642e804501ff 0x28c05c80270a06 0x1a0c64d413190ca 0x1fac42881cd0216) (w 0x212c06b84bb10ce 0x114432803f0172 0x219401388690262 0x18a422240458146))) (q (q (w 0x19ec4d289c318d6 0x33c47d9885d01fe 0x9c0e6810b0b52 0x114051803f0172) (w 0x185c2ac404590c2 0x15942c340a390c6 0xfc10b804481ff 0xdf445841318172)) (q (w 0x51c1c5831f0796 0x3484710810b0952 0x20a43c18f750b26 0x21a4013834b13b2) (w 0x215c2a6855f1522 0x79407f88670262 0xfc02280b90a0a 0x34446878bb6804f)))) (q (q (q (w 0x11633f89f70976 0x217411e900b004d 0x48c281804481ff 0xeec66640458216) (w 0x2e402280fe8263 0x492013c027007e 0xa04123403f823a 0x270426840458446)) (q (w 0x257c55684ca8173 0x10b4385870911f2 0x2fc207fc935025a 0x23e43ca84cb0066) (w 0x17c05c870b0e1e 0x38207fc0ff0067 0x1e92070c5932062 0x3fc09641258692))) (q (q (w 0x1b5c53d40ff80be 0xfdc12e870f1cee 0x3614604812d14c6 0x4fe02f82010c46) (w 0x23ea0cac7b92089 0x4362d0810d057a 0x85e2ec8655134d 0x111211ec3090e7d)) (q (w 0x3ea212ec35f003e 0x7c68d42819efa 0x20ec0e287728527 0x20c313846c853b) (w 0xe7402788888107 0x1c2432f8e90855b 0x9c441885e856b 0x3ccc633844485a7))))) (q (q (q (q (w 0x6ec169857f10d2 0x218428688490882 0x9c42f80cf0a46 0x3d52169c8571082) (w 0x3d84004848f011e 0x12940498a7718fa 0x15fc4538cb6811f 0x9c42f88651082)) (q (w 0x10fc2508b1485c3 0x423c15a812885c7 0x2104013885f00be 0x10dc24d8adc856b) (w 0x1e5438d85d11d72 0x1c3c49f888b155e 0x1044094870b0e12 0x7c30542fb80be))) (q (q (w 0x157c58a85d70613 0xbec41d430d9092 0x2194420802710be 0x12b418642fb90ce) (w 0x218446d82b505f6 0x1044169886705c2 0x21a4013885f10ca 0x9c810885e856b)) (q (w 0x1a8c557881c85c3 0x1b3c366862d0d0a 0xd5c33e89e90aee 0x217c20881bb0a82) (w 0xbee42083af004e 0x3ccc81984a70709 0x22143f18f8c861b 0x31c49385770012)))) (q (q (q (w 0x212453f8bb5184a 0xc34430850d05f6 0x214433e88c5088a 0x219c15a8f3305c2) (w 0x217c432841105a6 0x31e420802710ae 0xad67f688711915 0x42f4424832113f5)) (q (w 0xd84433884110a2 0xe6a169c02710be 0x1c6c838897108d6 0x222c46381690fbe) (w 0x1c24389893f1126 0x103402f81290e16 0xb862bf86870bee 0x210417088a709e1))) (q (q (w 0x21a42bf836110ce 0xb86063802710be 0x17c53788370251 0x18245f688630aee) (w 0x217c16983a705c2 0x31c420802710ae 0x423c4fd884885a7 0x2144161805f0642)) (q (w 0x217c1b088671082 0x80480542e1804e 0x217c1b088671aea 0xbee385893f004e) (w 0x2c1417180850521 0xc542af82bf188e 0x4a2042c681004e 0x17c042884905f6)))))))) (q (q (q (q (q (q (q (w 0xb4c43088db05c2 0x31e4208857018e 0x217c4208a4b12a9 0x33a443d42d3804e) (w 0x1c2447c888b0996 0x218446d8e550e16 0x31c42e84b105a6 0x31e420802710be)) (q (w 0xb4e0e88ac507bd 0xfac1b18ddf1d29 0x185c41d8a0f0d4a 0x125424e893f0f2a) (w 0x23bc385870f10c6 0x21240dd812d027e 0x3d442883a70a46 0x217c2088857018e))) (q (q (w 0x2194420805f004e 0x1e541ce86d4827f 0x1c3c3aa893f1116 0x7fc24c870b0e12) (w 0x6ec6c288ef025a 0xb8602f841106ae 0xdc4048898b11f5 0xafc352808f158a)) (q (w 0x15fc6dc829d0c5a 0x10442d783a710d2 0x23ba14ec1d110be 0x1f8c41d849d038a) (w 0x2ed449384450012 0xa74799867d207e 0xe9c170884914fe 0x217c20885af0a1a)))) (q (q (q (w 0x2194420805f004e 0x3cc075813f10ce 0x31c07a885101de 0x9c42b885f1082) (w 0xd5c0dd87b2827f 0x9c42f836110ce 0xa7a14ec84100be 0x8cc35682a10ce6)) (q (w 0xe9c1f28ac50c76 0xa4214fc1d10d02 0xafc6238157091e 0x23a148c1d1074e) (w 0xa4414f42a18c72 0x4fc340829d1092 0x31c07a885101d6 0x215c013885f1082))) (q (q (w 0x7e44af8bdc827f 0x3614384865d03fe 0x17c0db805b10b2 0xc247be429186ae) (w 0x2d848198f3d193e 0x210442482911076 0x219420880cf10ce 0x3e62148c02710be)) (q (w 0xc24694429d9642 0x157c171829d1efa 0x5ac02d42918522 0x20ec0a68529036e) (w 0x166c5b0848f0ba6 0x1eca0b5c8410942 0xd5c420883b036e 0x10e4206878c853f))))) (q (q (q (q (w 0x3bc41fb8b8b0e5a 0x1d5c36b87950e52 0x7c43182011aea 0x3cf464f8f7d088e) (w 0x5ac819829f013e 0x17dc042884906ae 0x33c433805f0522 0x3ac09f886111b6)) (q (w 0x21441d380ef01e6 0x217c42080c701ea 0x283a042c857004e 0x21ac43685791c7e) (w 0x1ebc3da888b0f2a 0x210407780f312aa 0x27e013885f0962 0x1fcc3798ff70bf9))) (q (q (w 0x33942dc87b90cba 0x12c41ab85471562 0x2aac2eb413f9a5a 0x4fc4248f75053a) (w 0x27c43088db128e 0x3cc07588650822 0x31c07a8851074e 0x217442b885f1082)) (q (w 0x39c01380850a16 0x21aa042c08510ba 0x1c2449f888b1196 0x3b4c738409f8e16) (w 0x2f843ef87d505be 0x27c0968ec7009e 0x3bc07981c70afe 0x2f2c434409f8312)))) (q (q (q (w 0x3d44288373013e 0x217c42080850312 0x338c1ce409f804e 0x4b43eb804f14a6) (w 0x27c4338b5b2176 0x9c42f818901de 0x13e4208085038e 0x27e6338f891f1d)) (q (w 0x11144db863d14ad 0xab4223853d0932 0x71c013885f0aee 0x39e442e85c70696) (w 0x13c4248841010a 0x39e225871c818f 0x39c75c81930f89 0x201c44289a301de))) (q (q (w 0x2b342088d2d0afe 0x2352073c1c700be 0x39c434813f9216 0x214402788490ad6) (w 0xd841b988650c2a 0x9c042885f10ce 0xca2027c8611082 0x71c535881f0b62)) (q (w 0x3bc06340e780be 0x1854428841101ce 0x71c83186c910d2 0x9c42f88610696) (w 0x31e4208085009e 0x31c4d184991111 0x9c42f88650822 0x13c420805f038e)))))) (q (q (q (q (q (w 0x218c304808510c2 0x13c1a581c720c6 0x13e420808510c2 0x42063c4052139) (w 0xe3c38b86df02a6 0x42a44348ed30b06 0x214449f87811dd6 0x3cc077870b0e22)) (q (w 0x62402d89f501ea 0x217c1b088650692 0x3cf441d81c3159e 0x9c1b9855d0aee) (w 0x460428841009e 0x444248e4709ad 0x13c01383730aba 0x13aa008c8670aee))) (q (q (w 0x1c2449f888b1196 0x391c222405b8e16 0x16c09640e79efa 0x9c42f88490f86) (w 0x218a02dc841010a 0x233c717801f0d5e 0xedc073861d1a52 0x3d1c2ae81d305c6)) (q (w 0xc9430a885100b6 0x2194208801100be 0x219c1b083730aba 0x9c04283c110be) (w 0x3372008c04f1082 0x16144ec8b032152 0x231c449834b0b06 0x1c6c38887810e12)))) (q (q (q (w 0x14da00fc70b127e 0x214202dc55f0b8e 0x2104013885f1f22 0x39e04280110696) (w 0xf4c6c3825f0e8d 0x5ae1db8cee82a7 0x54a0c4c12d1081 0x27643508bf71606)) (q (w 0x1c4444988c70f02 0x16140c4870b0e12 0xd2c013885f0d0e 0x1e2a0a9c0850022) (w 0x1d1a0c4c67d0776 0x1c6c6c382631606 0x1b9c14288c70f02 0x1c2c3848711127e))) (q (q (w 0x64e1a58129126e 0x74c68e8e670a15 0x7c096425f895a 0x21442f88490f86) (w 0x210402f8011004e 0x98e30a8900803f 0x740ac8d4f0889 0x640338e33031e)) (q (w 0x1e40498adb1eea 0x1bfc00ec2bd14e6 0x21440c980eb11f6 0x70c41d84ad04c6) (w 0x161400f81d302a6 0x44027802710be 0xc94420805f0aee 0x2d4a00fc0850782))))) (q (q (q (q (w 0x1e5430d886520ae 0x1c3c6f487cb158e 0x4b443181f710a2 0x1f0c7f38cf71f22) (w 0xd2c013885f1092 0x17c2bb80850022 0x13c00f88691082 0x97c7d280e682a7)) (q (w 0x21a40a980e78312 0x2144208027003e 0x238200fc577009e 0xa143c083470412) (w 0x1c2c388893f0dce 0xe541c7834b025a 0x39a0a9c807171e 0xe3c75e40e78b3a))) (q (q (w 0x201c5c7812503fe 0x21243e18cf71152 0x217c00f834b1082 0x440428687004e) (w 0x1a1c1a58152824b 0x40bc1008c6482a7 0x231c2e882e508aa 0x1c2449f86e7050a)) (q (w 0x720c4c34b0e16 0x8ea00ec4ad03a6 0x62c1858f7d191a 0x1bfc00e8f5911f6) (w 0x4a200ec4ad03a6 0x20ec00e80eb0312 0x214409281530386 0x2104013885f115e)))) (q (q (q (w 0xc9400f8011009e 0x40f200ec0850782 0x3e447fc885101d6 0x2104013885f0f86) (w 0xc9400f80110696 0x7443480850782 0x9c0734011809e 0x21a402780851082)) (q (w 0x210402f8011003a 0x762b5809e8023 0x24fc44588b51d39 0x35ac33c8864803f) (w 0x21441d782c3142e 0x9c42f85771e4e 0x26342458426809f 0x21e0498086810b))) (q (q (w 0x1fbc3ee904f09d9 0x3f743ad87510f8a 0x1bb4432860910c6 0x4480f802710be) (w 0x27e013885f0afe 0x39e161822714a9 0x49633e83a31351 0x1d944e9804f196d)) (q (w 0x2194092885114ce 0x219c04f88691e42 0x13e42b8011004e 0x40bc23d8a951329) (w 0x1f6c65b84f11ee2 0x209c44588c702d2 0x15fc2a0897d103a 0x27e013885f10d2))))))) (q (q (q (q (q (q (w 0x2142092c3d51571 0x3eac434415381ce 0x404c43441898a72 0x35120c5c5770afe) (w 0x19e443186cb0402 0x27c3048637075e 0x21441618d6b10ca 0x9c42f80110636)) (q (w 0x1a84838828c8327 0x70e40e87510faa 0x2654614853d1add 0x5a44e484f108f6) (w 0xe641cb81c31116 0x5a616186870f5a 0x1004231845b0ca5 0x171c5da84451b82))) (q (q (w 0x23d442e420981ae 0x218c1008e9d0412 0xebc48186790d96 0x21a479986090c6e) (w 0x62c0c9884902d2 0x21441618d6b10ca 0x9c42f80110636 0x104465781528327)) (q (w 0x15fc0c5886910ca 0x44013885f0aee 0x5a6376816882a7 0x35c0a1810910a2) (w 0x27c0c4884910ba 0x9c42f801110d2 0x15040df8ca684c7 0x27ec15f88491076)))) (q (q (q (w 0x440eb82631256 0x9c42f819302a6 0x98e15f8c98837f 0x1e541318edb1075) (w 0x32dc07387c110a2 0x9c42f80110822 0x10447478cc881cf 0xb4c1198865050b)) (q (w 0x20ec0ab849d188e 0xc2c1b4821d0b9a 0x214408483a714fe 0x212442e80d702d2) (w 0x44434809f0312 0x64c0a981bf0092 0x219204fc02710be 0x27c49580e71206))) (q (q (w 0x13c0c9801102a6 0x3f74804404f90ae 0x1f7c3ea86f31dba 0x2d1a04fc02710be) (w 0x39e15f86a51792 0xb0c2088227042d 0x8542528fc082a7 0xafc1b980e711a2)) (q (w 0x3b741f5902481cf 0x12fc43284df0822 0x4ec08080090c12 0x18403180490282) (w 0x27c585883b01ce 0xc6c42888690afe 0x16bc42f801103ae 0x219c1b985231092))))) (q (q (q (q (w 0x339c3e8409f804e 0x319c7998f891bbe 0x13c42b80eb013e 0x27e013886706e6) (w 0x1742088edd1991 0x20bc6b640e7893a 0x17743b486611016 0x35b209dc40d09ce)) (q (w 0x3f744058751118e 0xb0c206813b0ed2 0x49609288d08277 0x8d435086111e81) (w 0x231c15387951052 0x3f743a887570de6 0x214409d8d0b10c6 0x1a1c013885f0afe))) (q (q (w 0xe5c0e1413b90d2 0xb0c76e81531b66 0x4ea0b4c6870afe 0x21a40b4852d0a7a) (w 0x217c008831b10a2 0x8d444f4189804e 0x1cec37988c71372 0x64e3518829103a)) (q (w 0x21a42bf86870312 0xc6c42880f901ee 0x626013885f0022 0x3ccc30482091cb9) (w 0x2e8c562863f075e 0x5041d841bf83ae 0x182c073828b1076 0x339c2bb81bf10ca)))) (q (q (q (w 0x2c142228ba3158a 0x217442480d70b8e 0x214429485390a82 0x3ccc42f81d70636) (w 0x1a144bd8fdc837f 0x70e3048e5d10c6 0x219420882eb2171 0x6241d781bf0386)) (q (w 0x217c008831b10a2 0x27c42b804f004e 0x6264ce86be813f 0x14b40b482f70275) (w 0x21a41f388670a7a 0x44013885f03ae 0x21a42bf86870326 0xf9c43380f901ee))) (q (q (w 0x9c42f801103ae 0x6b42bb80e68277 0x240c41d833510ca 0xebc57582bf188e) (w 0x440eb813b1256 0x4ee013885f01d6 0x5a642b8fc910cd 0x21940c9c49d0509)) (q (w 0xda410e82331076 0x29fc582830b05a6 0x35c0a18049074e 0x150442e884903c6) (w 0x21a42bf85290a72 0x215c09d885102d2 0x4402780eb013e 0x1bc20dfc02710be)))))) (q (q (q (q (q (w 0x14644028259065e 0x26543198777096e 0xc2c10e8e8f10ca 0x3a5c7b5838b0932) (w 0x1f6c43c8c5f205e 0x1a8c40e8827118e 0x15fc0b48687037e 0x217c075801110d2)) (q (w 0x27c09d8851004e 0x64a0dfc857009e 0x20ec2bb886500ba 0x19bc10e86cd1cba) (w 0x35a433e83a904c6 0x4ec42881bf1e0a 0x215c008802710be 0x13e04f804f01d6))) (q (q (w 0xe2c304815310c9 0x9c42f86a50202 0x1d6c431409f90d2 0x2c2c43287df0c12) (w 0x212404f883b01ce 0x15fc027833b0a46 0xc6c42882db10ba 0x215c013885f10d2)) (q (w 0x3dcc37d409f8022 0x1e7422280810277 0xe2c6c4846f0b5a 0x115a0a9c19710d2) (w 0x3dc41a8db10de6 0x54c3d68879134e 0x15fc294852d0a7a 0x28141aa86870586)))) (q (q (q (w 0x441ab884901ae 0x16bc16d885d0676 0x54e013885f10d2 0x231c3c98bf91ad9) (w 0x127474b87d50fb2 0x64e2bf86ed00ba 0x1d4c0dfcc2918b9 0x203439081930396)) (q (w 0x1eb41cc87470e8a 0x21a4343857f0dda 0x3a5c4728d6c8327 0x70e2bf849d01ce) (w 0x1e40308df704ad 0x240e1883b024a 0x1d1440686df0016 0x35c0eb85af0e8e))) (q (q (w 0xc6c42882db10ba 0x3de2092c86910be 0x1bea0e5c46b0ec2 0x16b43ce820991a2) (w 0x6440ab812508de 0x28142d78a71032e 0xb6c42e81d701ae 0x21a442f831b10a2)) (q (w 0x4963a286df0016 0x24c0bd88d10351 0x20ec15f8c2100f2 0x4945da846f0386) (w 0x3e40e58747101a 0x54c0c980eb01ee 0xd5c1a283551092 0x75c04f88670d0e))))) (q (q (q (q (w 0xc6c42882db10ba 0xcec42b80110246 0x9c42f8869009e 0x1e7423781c2813f) (w 0x2c141b48d331076 0xf9c433868714e2 0xb6c42e80d703ae 0x308403c8d32824b)) (q (w 0x11bc0e1883b057e 0x3ac4068125176a 0x72c42481930e8e 0xd5c1a2835502a6) (w 0x75c1f388670d0e 0x4409182db10ba 0x21a4027833b10ae 0x49604f802710be))) (q (q (w 0xf7c15f88f3188d 0x78c1d381090616 0x21440b483571092 0x215c008809f024a) (w 0x2e5a04fc04f0676 0x9c43383731e66 0x27c027833b10ae 0x2f043e38c24824b)) (q (w 0x21920a9c577075e 0x2ec4481883b01ce 0x61442881531746 0x4941ab884903c6) (w 0x44013885f013e 0x13e027833b10ae 0x2e8c7998bb51609 0x21943048100813f)))) (q (q (q (w 0x13c42f8f4501cf 0x9c433837310d2 0x4041628d2e8203 0x9c42f8869009e) (w 0x15fc7398d5c8203 0x17424e8c9c824b 0x7fc617880e82d3 0x12e407d87030dc2)) (q (w 0x32dc43582290cbe 0x44091888b1d1e 0xe3c0e081010afe 0x9c42f8349024a) (w 0x10f207dc869009e 0x1ad47fd8b6f20da 0x6160e087790faa 0x64e32888ff1445))) (q (q (w 0x39a0d4c2371e2d 0x2174433818501f6 0x15fc0e08b1d0bd2 0x13c013885f10d2) (w 0x21440984ea81cf 0x3ee463888b0816 0x8120c2c0631289 0xa8422241c38ad6)) (q (w 0x28245da41cb9aae 0x72c15e838103af 0x70c43388790716 0x6a400480751f7e) (w 0x212406b8a7f030a 0x42407d88c71076 0x64c41c810110a2 0xf042bf801101ce))))))))) (q (q (q (q (q (q (q (w 0x217c2d78869009e 0x154450840fb804e 0x217c42e83731a5a 0x9820e5c04f004e) (w 0xe0415e81e39aae 0x85600880d71f7e 0x247ac80850351 0x14a410a807500f2)) (q (w 0x61440e886713b2 0x35c53f80fb0386 0x20e441d88490396 0x217c2bf85af0326) (w 0x42407383c1004e 0x2144008804f10d2 0xedc3c340858202 0x6a62b58f5681f7))) (q (q (w 0xf042d781d70429 0x55c48a41c3809e 0x247ac8257011a 0x6a40e1807500f2) (w 0x35c53f818501f6 0x219420883c510ba 0x20ec41c8109010a 0x21a42bf80110326)) (q (w 0x9c42f810110a2 0x39c424804f0b5e 0x19441578e3c810b 0x1b402e849d0392) (w 0x73410281971076 0x40442888690afe 0x35c2b5885f0676 0x2141a5886706e6)))) (q (q (q (w 0x39c4248027009e 0x7240b4406d8022 0x40341db8bc881f7 0x6440ab81a9030a) (w 0x15ac08481cd14e2 0x3ec41d837301ae 0xd2c433806d10ca 0x39c42480850676)) (q (w 0x15fc02785af0022 0x2144013885f10d2 0xcd44b2406d8202 0x199c6838257088a) (w 0x23547cf8d950e5e 0x2166738c670d22 0x36f46838ed10fbd 0x39e04285291bbe))) (q (q (w 0x305a080c07d0169 0x19a45a74169a00e 0x377c85289dc8353 0x319c7c480850a52) (w 0x24c15e81688397 0x377c0ea8467094a 0x319c07380851076 0x35bc518408590ba)) (q (w 0xe446008685136e 0x42c482988650716 0x9c42f806d1ad6 0x13c16183490382) (w 0x3fca073c8670a82 0xe743b48a131816 0x6140b08445088e 0x2340a6902b0286))))) (q (q (q (q (w 0x70435481b1035a 0x15e42bb804f0692 0x754013885f0afa 0x190a0b4c0eb0022) (w 0x25d412c868b03fe 0xe2c79489e113c6 0x20ec07380f702d2 0x2144338541150a)) (q (w 0x442bb85790afa 0xd240e0816700da 0x2144552885d0586 0xf0418f802710be) (w 0x7fc16e40e7809e 0x1a2c3ef80f70722 0x311465389dd1536 0x72c43385410666))) (q (q (w 0x2144552885d01ce 0x704013885f00da 0x592073c04f0692 0x146f48253118a) (w 0xeec08481d5035a 0x182410d827c800b 0x111411e807d0c42 0x23dc6bb8257201a)) (q (w 0x2416a815f02c2 0x6b4048808d000a 0x20ec0ea8d550362 0x219c1c18541150a) (w 0x7040b383c1010a 0x39c55281090776 0x13c008806d0692 0x93a002c02710be)))) (q (q (q (w 0x30e434582830552 0x219c2a0833313ba 0x217400285770396 0x1aec07382f7154a) (w 0x704013885f00da 0x23f2002c04f0692 0x1f60e08541157e 0x3d7a042c01d06e5)) (q (w 0x2172073c77b127e 0x9cc1ce41619cf2 0x203c29e81f903fe 0xd2c16182af150a) (w 0x389a0b4c57d0af2 0x4ea073c34b01ce 0x154c54c8a770716 0x11143ef84a50126))) (q (q (w 0x20ec3b4844719c6 0x15dc2bc857d02d2 0x219c07385c7039a 0x21440368849010a) (w 0x217c008804f000a 0x36d41b4413b804e 0x11145da80eb00f6 0x35c0e6846f0ea6)) (q (w 0x1da429e8a7482d3 0x64c851883b02d2 0x442e380e70276 0x214433831f0696) (w 0x1b442f80051092 0x13c1e08851004e 0x1b4042886702c2 0x13c01380051092)))))) (q (q (q (q (q (w 0x217473c8d2c810b 0x40346108bb481cf 0xb1c1b48fb31262 0x1d40e1413b81ae) (w 0x20ec0da801100c6 0x2124027801d0392 0x63a00ec06d000a 0x5547c4807b0ad2)) (q (w 0x747b980090276 0x1b400880d7020e 0x20ec0da80051092 0xf0418f80850392) (w 0x217c02780e7009e 0x15ac09f4085804e 0x1bf404480a681cf 0x288c2bb877f0362))) (q (q (w 0x17424e82af0326 0x61403d81c28113 0x29fc044883b18e6 0x440e683bb0212) (w 0x21407388670696 0x13c03680051092 0xaa41008452814f 0x30e454d87d70506)) (q (w 0xd2c29c892913ba 0x15dc09840e79a5a 0xd2c542883b01ce 0x29c42e8d2d0a72) (w 0x217c027806d0022 0x2140028849004e 0x3d8c00e8d36814f 0xeec63984ab00f6)))) (q (q (q (w 0x14424808500da 0x13c05381c91076 0x8045d2401d8022 0x8ec304886313fa) (w 0x5140c282d51aee 0x217428484b10a72 0x31a41a58e21003a 0x1ec25588671ec6)) (q (w 0xeec0848c731ea6 0x29c0da81c91076 0x440028849010a 0x217c027806d0b5e) (w 0x1a2c4f04005804e 0x763b4891f1e72 0x31fa027c9eb0c99 0x1b65d085d71b8e))) (q (q (w 0x20e6a780830df5 0x25b46948ba11f69 0x173a042c1d90a0e 0x8c7be8fbf1f6a) (w 0x157c0f2850716fe 0xa6a011c0d7165e 0x167429b80a782b2 0x5dc04c81aa81cf)) (q (w 0x4c65098f1a820f 0x2ca2074c41101d1 0x7c409dcd291efa 0x4400288610a0e) (w 0x21840ec8010827f 0x22cc49c4161800a 0x5840a481472056 0x4fc42b831f0692))))) (q (q (q (q (w 0x218428388511092 0x13720a4c011000a 0xc7c6948fd3097a 0x7942af80d7028e) (w 0x1443085070292 0x24fc84841498022 0x35347ce875f10ce 0x212409f885702c2)) (q (w 0xb0c00288610022 0x794283806c827f 0x3ac09f8b2f0abe 0x1443088510292) (w 0x214430406d8022 0x1b44348011000a 0x3df4053844480db 0xf9419d87a2814f))) (q (q (w 0x1bcc1808cbb0716 0x13b410f87c50e76 0x34b425882c313e2 0x21947f18834827f) (w 0x194c31686090d8e 0x1443084a70c32 0x255c75b80b68293 0x3a743a887590e02)) (q (w 0x1a1c1cb814910c6 0x15dc09f8a130e2a 0x7942e588571642 0x446968ded1092) (w 0x217c25888ad187e 0xb0c0028861004e 0x2194755873082d3 0xbf43168609048e)))) (q (q (q (w 0x217c30c81490ca6 0x1443084a7004e 0x52472d88628293 0x17434381691e12) (w 0x2c842bb813f1426 0x21240f285cb10ae 0x30fc0088d2d1bda 0x9c42f84b1115a)) (q (w 0x4fe161800510c2 0xcec0ba81a707c9 0x2c140538b21027e 0x37b442481e505c6) (w 0x172c42b8d2d0586 0x2184013885f0022 0xf64505413f800a 0x1edc4314149988e))) (q (q (w 0x18e4329860d0c12 0x5a6013885f0962 0x2c5c2648eb91c7d 0x5d620884b1111e) (w 0x5d41c58cef0905 0x21941138d6b01ee 0x1724237814902d2 0x30fc2948f750b86)) (q (w 0x27ec00881e50962 0x144308ded1092 0x9c42f8d2d0586 0x29c099883a82ef) (w 0x4f40bb82e3027e 0x37b442489fb0282 0x34b4161800510c2 0x217c00885cb10ae))))))) (q (q (q (q (q (q (w 0x3df45464133804e 0x7947dc85631eea 0x4fc09b8132827f 0x21a42e5885713f6) (w 0x37b442483730022 0x2144161800510c2 0x217c036885d1a5a 0x3ccc14e4133804e)) (q (w 0xa6209bc59d075e 0x217442882c31ad6 0x5de013885f00da 0x7940bb80eb026d) (w 0x21441618ded1092 0x217c036885d1a5a 0x440028861004e 0x3a443241378266))) (q (q (w 0x372424a805d055e 0x1d2429b85d31076 0x41c71041778b3a 0x18246918862820f) (w 0x35ac18088650ebe 0x9c42f88510586 0x1d74432418f8716 0x214472d88630c12)) (q (w 0x5a41ed41938716 0x50c02481930546 0xc7c7d98257020e 0x1724294859d19ce) (w 0x3dd467a8373027e 0x4dc42b834b02ee 0x37b4424801103ca 0x217469688510586)))) (q (q (q (w 0x2184013885f00da 0x63a083c133000a 0x3dd467a810701d6 0x4dc42b81770a52) (w 0x37b442481e50266 0xb0c036885d1a5a 0x44013885f10a2 0x2172036c00510c2)) (q (w 0x9c42f8507154a 0x41e00288610022 0x217c552885d0276 0x21844248161004e) (w 0xdba099c011000a 0x276478885350a92 0x224c83f89af1232 0x1de43bd877d118e))) (q (q (w 0xabc0de8dc313de 0xd5c343813310ae 0x2a9442e8f9d10ce 0x217c00288610022) (w 0x21a44328161004e 0x4ce41d805d1092 0x4de18d82bf03e5 0x144308e690021)) (q (w 0x4ee4248133020e 0x231c249862d1699 0x24c40e842b0716 0x2764644859b16c2) (w 0x42409d85292066 0x21747ce886706ae 0x584013885f154a 0x4cc256884910d2))))) (q (q (q (q (w 0x44002886100da 0x440f88fb88267 0x7a09dc00510c2 0x3f6c399873101d6) (w 0x80432982a3211a 0x1234304886304f2 0x34a481985770b8a 0x2b2c013885f1652)) (q (w 0x440f8806d0636 0x37b200fc00510c2 0x4ec00f885d1476 0x1a0408380110636) (w 0x3f1c433835700da 0x174013885f000a 0x41fc805401f9076 0x7c42b8dc30ef6))) (q (q (w 0x3f1c43383571076 0x7e013885f000a 0x307209dcaa71dc1 0x40ac0a289050092) (w 0x20bc361838b0276 0x218c100907f0e66 0xa042e786090aee 0xd5c08486870d02)) (q (w 0x1b4552885d095a 0x217c7e3886710d2 0x7c0f78107004e 0x1443088490266) (w 0xcc461441078022 0x2d3412c814d1606 0x3d640d58783118e 0x24c414881d0716)))) (q (q (q (w 0x2764237859b16c2 0x42408385292066 0x4dc42b8aa510ba 0xd5c343801f03de) (w 0x4cc2fb8fc710ce 0x44013885f10d2 0x2124036800510c2 0x4418d8fb0803f)) (q (w 0x41e002886100da 0x7fc11482230f45 0x26bc1eb824703f2 0xf4c3bd877d127e) (w 0x6f4157805d0692 0x212400f810710ae 0x4de2ae83728267 0xdca099c13310c9))) (q (q (w 0x3e8c6e8413b9796 0x4fe0f785071a52 0x3ac2ce83bb1361 0x16e446c865d0fe6) (w 0x4fc42e85471bda 0x219420881331076 0x14430801110be 0x212408388570692)) (q (w 0x1b400f813b10ce 0x218403687cb004e 0x29a00fc01f000a 0x4241ff8f7d19e6) (w 0x219c1a5838910c6 0x3e742af8b2f01ae 0xabc02e81e50a0e 0x218400f881b10ae)))))) (q (q (q (q (q (w 0x29e008806d000a 0x231c1268b031951 0x20943c18893130e 0x17ac3cc87910f1e) (w 0x50401583eb086a 0x24185807f0422 0x37fc04c8e210476 0xd2c343805d0822)) (q (w 0x94c498846f0886 0x5ac2cd8f6704b2 0x3ff443181e50212 0x218400f881b10ae) (w 0x34b4008806d000a 0x21a443280a710ba 0x320a06bc02710be 0x224c4c38eb9184e))) (q (q (w 0xf2c3bc877b1116 0x3d9c12c80d70716 0x794237859b02d6 0xd2c3438ffd055e) (w 0x215c013885f1a5a 0x14430801f1036 0x2194053885d0212 0x35e036801110d2)) (q (w 0xfac21a896b0f21 0x111425386190106 0xd2c20881e50656 0x215c013885f1a5a) (w 0x42400288611036 0x20e00f801100da 0x3ae448c8dc51905 0x231c7388893130e)))) (q (q (q (w 0x9643bc877b1116 0x1a1c1c58f590796 0x373a083cd2d0696 0x20cc1eb845f03f2) (w 0x1ef44e987351126 0x3df443584470f8a 0xd2c34384b10aee 0x217c053885d1a5a)) (q (w 0x7c40d8857004e 0x44036800510c2 0x20c06b86468267 0x424431805d03ca) (w 0x215c1578ffd020e 0x1b4008801f1036 0x9c42f800510c2 0x2194053885d0266))) (q (q (w 0x14a4508408390d2 0x29c42e8d2d0106 0x206c42b802710be 0x1b40028861003e) (w 0x6144ad40838022 0x7c036810914fe 0x35e00288610022 0x61403c82bd15b5)) (q (w 0x41e084893111f6 0x10cc35f84750c09 0x1e5441983eb0992 0x1f044e9846d11f2) (w 0x21ac03d86190f7a 0x218c08385771efa 0x35c42e84b11ffa 0x7947bf88670d0e))))) (q (q (q (q (w 0x44036801f10d2 0x2194013885f0822 0x2184041883b095a 0x29dc47d40d7800a) (w 0x3dd40848f7d0126 0x12b406b81338ac6 0x7c0f280831076 0x44036800510c2)) (q (w 0x39241f9876c8107 0xd2c053885d2016 0x20ec157805d0106 0x9c0f28f7f10ce) (w 0x218400f881b10ae 0x20e0368011000a 0x36041c081a514ed 0x3df403d8f631c42))) (q (q (w 0x3dfc036881b020e 0x9c008801f03ca 0x144308083095a 0x79404184ad0266) (w 0x1b40028861003e 0x1e5c03640118022 0x14430801f0022 0x460678856800b)) (q (w 0x12644d0401f90ce 0x5bc3be40278a7a 0x20e2c0876a80db 0x1112053c8ff1b79) (w 0x105c0c440d78956 0x428a083c5850c5e 0x360c00441338af2 0x4fe4e1851c8277)))) (q (q (w 0x536280855d0825 0xfa0b0c4a71f69 0x16fc3b441698b2e 0x5be7fd8b6f17fe) (w 0x3c7c21941898382 0x2f920c7c4990a7a 0x169c61641939eb2 0x69e29e8932834b)) (w 0x33f202dc59d00b5 0x4fa0e1c5030976 0x3d3c40b413f8aca 0x1cb9926)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,216055242866692),(2,53),(3,77075957665336440587468852),(7,841883854916015371039973572633),(8,16980385856),(10,71949901207719210303767036287300730885),(11,139103321989175),(12,83572884054150),(14,20771155050723648655201906370292318237),(15,15100510272),(17,1013427024684064901),(18,8117540287062052216884),(19,4612122909927138394120),(23,1013428127953821748),(24,1531277205459083332),(25,10367534090769626955801),(26,1612345298024325127),(31,8486502191233922162848),(32,1148524020133584948),(33,9076694405056833142919),(34,115465624975089177826025480),(38,14647975850251951218706),(39,9408947467565688799404),(41,153933305790469),(42,436895895045480453),(45,140202833780893),(52,10201727113),(53,1026939476591665204),(54,97020097503760972568199193),(55,126035128835760960305340433),(57,77076695566629534834950196),(62,37782510954693659789369373),(65,4686022490508124348448),(66,140202833780889),(67,515045625780875495203341926532),(68,470465577495689196643530571793),(69,66498779274586697919266868),(71,4827726050276090441080623422652561),(78,113260906021007),(79,77076880182706103070728340),(81,1139531114865729636),(83,1445708812874424337),(85,12953264180),(86,8302034751047588880529),(88,16980410582),(91,1270064574820999191),(92,414377900331532296),(93,69823915677937673894011027),(94,100609676443681),(95,1148541614803321047),(96,999917328870719671),(97,116010960257179),(99,9261296968078413955205),(100,84122639949876),(101,4686022490508124454991),(102,86321663205428),(103,16980385985),(104,117107988783156),(105,534838459797035636284502196369),(106,86321931657268),(107,119860794867857),(108,84122639835188),(109,8449599696438547390597),(110,117108257234996),(111,86321663090740),(112,8449622218285310992597),(113,117108525670452),(114,117107988668468),(115,77077323026144019138920596),(116,3800421136335905357832),(125,3800466180030908080145),(126,84023517550923424347643910),(127,4058747617560959909913),(128,62871706577759590912499848),(129,9076626847212118368308),(130,118207768879236),(131,4686022490507453284431),(134,69521315270119998065131665),(135,40878426359450085613743392897239253137),(137,945856537599049875),(138,569520428339969024598348112022),(139,1052323391112170168208352215048),(141,631418639230039637474256494644),(143,968374537145409671),(146,314467903397401865731149627421),(147,129661980063543103785771033),(151,7859002109165579575348),(152,309513120556767426531526107140),(153,4612122917624860868640),(154,247726020004995076),(155,139103322218710),(157,8412688192238989131908),(159,139103322169501),(164,67102504265087619664421014),(166,1139534415682789589),(167,1026874047126208537),(168,4095465449378181201964),(169,1148524020469309535),(173,7748474770410060284051),(176,15101280465),(177,626454483118549452913366999048),(180,8486515702032804274336),(181,8301967178909223223446),(182,1148548762098712766),(183,14943448036599069409309),(184,8191210138977971642510),(186,172880558072479581026598910402003596361734),(187,631417430230185317779714351159),(188,7637807833260030664854),(191,35738154639377),(192,16979255381),(194,84122438606985),(196,14943448036599069679645),(197,1040437623305003095),(199,114860054490505409966161980),(201,968374537145385126),(202,1945605622263824390),(204,1040450275608486041),(207,8412688192243149996164),(208,5172633488774402086597522269307020),(210,7933032301282316173457),(211,1837537373954220110),(212,1148539963522310316),(215,77077212061951150754242612),(223,172883715191818427759699143814965610512416),(225,8523395679382884524182),(229,76473007712839731984842900),(237,140204511518913),(241,65892951143573497557647496),(243,139103322169497),(244,77077507516138489841426577),(246,19647332212727235012198422),(253,37782510824066177831075845),(259,13134568224772871004165),(260,67102504206531478458384516),(262,95118829854772),(263,125905692565556),(265,125905155432500),(272,17114521772),(277,13209264929289064030255),(278,3800421137435886804999),(279,27204041017110589860069415),(282,1720444882952609847),(284,343040685466027991641699281211697637982344),(286,569519520464859552930008924305),(287,140204712583220),(292,9408807852129016610960),(295,4648863265240792809516),(302,8449622215536196337870),(303,77077323035182554743505041),(307,15385156547615750807578),(308,74357719596926305678991495),(309,12819341489),(310,1477295583521316889),(311,119860794851527),(312,567044850418962585529831628948),(314,8449568153646620778548),(317,9298230995219213844621),(320,8302025743848535851153),(323,129756265242800),(325,8449581680390233628820),(329,1031448024021835924),(330,9076766458802043297844),(341,557135888831655108978899394705),(345,8154397735417671721012),(346,436900842579345425),(348,119860794851473),(355,77077212075463599038013581),(358,12282388532),(359,12550823988),(360,12013690932),(363,9335083944373386748061),(364,8302003207706040836241),(369,123709823770781),(371,103916265316404),(372,101715899752500),(374,846777896962129972),(375,846777896961998900),(376,828760198978109492),(377,846774597487591476),(378,846777896022474804),(380,314474552120465860267145093145),(387,436900846740611104),(389,855785096552431766),(392,373829007789203463),(395,106115288719412),(396,101717107744820),(398,69219046921744689315160212),(409,4612235510914549817373),(411,945824578020921707974638534718),(412,5699671573178719524390652703244320),(414,4685936918815461326880),(425,1032479776197326070958686584876),(429,38385719337267581029810204),(430,38387453493361539474243616),(434,103916399468596),(435,139100906020916),(436,55616380669045303128768657),(437,106115557072948),(438,106115556941876),(441,16980295892),(443,103915459944500),(444,139100905906228),(445,139100905775156),(446,968387731620339857),(447,35736544026641),(463,1022615550695096493853028958263),(464,6652877967023145438139300912349200),(466,1031430430359216180),(469,13209409044479287631951),(472,7563957790077264994440),(473,140200551833772),(474,69521425950588290357969039),(478,77077212075463598836686900),(479,628940642424331266672850813070),(491,162732083281937),(494,567038502562249392802302722193),(497,118210453282942),(500,123709488275520),(508,1878069770868924493),(510,8449581681490282053765),(513,1130529414310109317),(524,463918595878100999),(527,9076798001593970188423),(529,8523368657784918974599),(535,65289927277976610376171665),(536,123709488275639),(541,12913153249393488019533),(542,224306412503116),(548,1139536614907371733),(551,139103053660317),(556,15385147562957692182545),(557,125358352932996),(559,1711436583985127484),(563,17114456236),(572,180326282944580),(575,609137833884810180351634047126),(578,139101174472756),(580,1130522268155822230),(583,932349587209011350),(584,968391031631585332),(593,292768063189942289),(596,69521425955105634350530710),(606,117112150016204),(611,1139540462862303411),(617,71637304380335269904613428),(620,4787215711312250152694669764755508),(628,13023815693936053395461),(631,1008892088639037473),(635,999917878962077846),(651,2555893126203498307696430466383880),(653,14967087313),(657,139102516682909),(658,67103352950413652806238343),(659,1126023616599310493),(663,292768063861030937),(677,8302021240249377857686),(680,138552692973661),(682,9076766459352336187455),(688,9408807852128613900340),(697,1135030266232430748),(708,237713202851774116047855476780),(709,25568739353),(711,9076766462650870865972),(719,1148557008570081332),(722,140202699579596),(729,1040453574143393927),(739,140202431127709),(751,8043717261627418091656),(753,107603732989098573951705156),(755,195719848542213),(758,3726679202636423790609),(759,936844940499099784),(760,972894631594598548),(761,49183971395325878987209909253798305810),(764,8449577176787116400692),(767,124825649622825273462874167),(768,18740379517029239962648584),(771,7785350241959946649652),(778,56630687752217),(786,76473007492139706985095220),(801,2140070034721686568964),(802,38388006841624609830469661),(806,1148555360443285681),(807,8449437545957214429236),(827,4361173675082391912446250271670324),(842,463901000605106201),(845,1148536116573946009),(850,106115624304785),(854,1040432131183337622),(856,846779546632224820),(857,1139548160517480500),(860,9076798001593970114692),(864,38387896273750158727315488),(866,15938558893469087686688),(872,125355399684228),(873,7010483408622471749767),(875,3481897),(876,8707732500884695056524),(877,62871780364736985262334088),(878,3449113),(879,222652312633348),(880,3318039),(881,224851335888900),(882,7748326147773932134452),(885,213858904293420),(890,1860020734655873062),(891,3318029),(892,3318031),(893,67102393526067036201074820),(898,139104060145843),(899,126045754277442659874938942),(904,3514649),(905,3547417),(908,3350811),(910,436900847075721241),(914,3252517),(917,3252519),(922,3547433),(923,1771058585455820980232),(925,3547447),(926,126035017979635242799349786),(928,217707194990636),(929,1148553160010858686),(930,222105241501740),(933,2361444477154332344336),(935,292768062317445137),(938,218254266122244),(948,222657145061452),(953,5313099194073950191641),(954,8449410521610939695156),(961,3547457),(962,846777896961212453),(964,3252551),(969,3449161),(970,3481929),(971,140202833535133),(973,3318111),(974,66498520984134821384265876),(975,217709342736460),(978,292766964349378585),(979,100615582834820),(980,3542180230654153293840),(982,38388006882169101574660118),(984,8153915791976446951432),(989,186923621195844),(993,85772108046369),(996,9335115471767049961629),(997,140203236532407),(998,229254953082916),(999,77078282130749906077515828),(1005,3514721),(1010,1139534412393979956),(1011,1711436584052072507),(1012,80274080784516),(1014,2924897),(1016,3800484181233130405896),(1018,38387896273771049448300582),(1020,1333122118241779737),(1023,66498890031595289398247476),(1027,423386195876323335),(1032,3394583760616229994504),(1034,846777896961876020),(1035,9335065929974743187604),(1036,1139516820946296884),(1039,2951794321361308139528),(1040,1148536116775272598),(1045,3137857),(1046,1867879),(1054,8449180796243803643959),(1055,12952436760),(1057,534854480019500388186961190964),(1058,8191061518541202309262),(1059,89467299877542889156673544),(1061,1139528917520195737),(1062,8449478081654073696308),(1063,631405037375556232685008658455),(1065,999887088273965119),(1066,631423777755140872549398274111),(1079,123708011642932),(1081,14021056788617746849869),(1082,828757449729155124),(1083,118761685901447),(1084,1720444885033271358),(1086,140204712845364),(1088,3416421),(1090,28412966809682178847457288),(1093,3383639),(1094,3383607),(1095,12581143367518601535526),(1097,3416445),(1098,29319919527919614859411478),(1101,37783433323428041827393568),(1102,1148555360443424943),(1104,1950106471098482713),(1105,140203706269907),(1106,3136320334185749331972),(1108,423386195876323347),(1109,28412966863725374375903249),(1111,38388006882169101775986713),(1113,689126068594417713),(1115,1130524467246309524),(1116,9335115469570643828884),(1118,33551012250551835888664620),(1119,5152252032179510928849073786224787),(1120,8117414157133615882292),(1121,9408839395470833500310),(1123,3383679),(1124,6936696433976699617332),(1128,12953575596),(1129,14906365363179621851174),(1131,1013430326977044532),(1133,10805313600),(1134,38388006873149807222194205),(1135,3542202753600629358668),(1140,8302007694811517321352),(1143,360326455244300296),(1147,1148519072331612310),(1148,3416405),(1149,8191178622027387027601),(1155,3449173),(1156,6789108968389319204997),(1158,572010484829167648),(1159,14093884496543291547703),(1164,14093884498193162969135),(1165,84122639433780),(1166,139103590645948),(1167,3320765255823988736044),(1168,9408839381174766108724),(1169,1139511871331786804),(1171,8043753310768690602117),(1174,9298154414233064145051),(1175,990910129816936500),(1176,999920074092650643),(1178,3394583752916427022344),(1181,7969700589106596290695),(1182,9408870902522121977908),(1184,139103322087612),(1185,139101979771037),(1188,15368380455),(1189,1031444175731146949),(1190,4685909891720541642807),(1192,1139511321576022068),(1195,3514709),(1197,8301994186211859808392),(1198,123709488152729),(1199,3383655),(1200,1720444883154198590),(1204,9408663727593414115380),(1207,1139548159778988084),(1209,7932928714642998607924),(1211,7969682573058819367045),(1212,37783433323425291303395373),(1215,314474552304843223513463930918),(1216,11437553318590417354790),(1217,38385793119740276106379296),(1218,38388006873149807692054560),(1220,2629929),(1225,4649079455616703496238),(1226,4095636601008770613294),(1227,55617155432282650738958397),(1228,3449175),(1229,4685864854624353656887),(1232,3579082725450534092808),(1235,38387896201690914952200230),(1237,1842126185061154841),(1238,139100905914420),(1239,3449129),(1243,37783433305410893599178784),(1249,139102919516317),(1250,11806488200064608370720),(1253,38387896215219308503482400),(1255,9076626847211917049908),(1256,3121495),(1258,106115557081140),(1259,9076626847213527859350),(1260,1711437685778513980),(1262,29319919527907518889558048),(1263,9076694401206528942132),(1264,4612235510912603635741),(1267,37783433305411993916112928),(1268,29319919527919614054105110),(1270,37783433354935644885319712),(1273,22884384793),(1274,2398355985746635202568),(1278,1531279404817883218),(1279,37783433323425292444385340),(1280,1945623764675502140),(1282,8080633274370245238932),(1283,118210452439092),(1286,1261023840260243473),(1287,1477237308465381401),(1289,1787976884513071108),(1290,15385147574503101579341),(1292,846777897297674292),(1295,21104030009139818044563183467112267805),(1296,4685909894469455093782),(1297,1441205211435073553),(1298,15385147566807593812028),(1299,37782916814591228576940092),(1300,103915527053364),(1301,1878069770600489020),(1302,15385147558010427047996),(1307,3726656680786439381000),(1308,828760199582089268),(1310,71333560125763489279221905),(1311,972895730703843460),(1312,463918596079779865),(1313,229254349103172),(1314,628940642424331268322118254734),(1315,3579082725447983898632),(1318,154487088627780),(1319,9408852905717811847220),(1320,4686035991410395062301),(1324,140203706269875),(1325,3394583760613008416790),(1326,1148553160883396798),(1327,1261038134381191175),(1330,153933775577093),(1332,15237402456538739040278),(1333,153933775577110),(1334,38388006873149807557795872),(1339,7674624745370176069774),(1340,119989466688488443333550105),(1342,7748434238013413949587),(1343,117110270566547),(1344,1148553160883421371),(1345,194065949990920),(1346,436899745752383505),(1347,29319845686888028522807328),(1349,68010194880066166482673797),(1351,4095636594410358407207),(1352,631425590848695363870840299673),(1355,139103590383803),(1359,4611978778793593774105),(1364,162730942447641),(1368,186922815889437),(1369,869298094457880736),(1370,732916119748294632485666734116),(1371,1531292598487629853),(1373,8523409190731657134287),(1376,118209782145156),(1377,423388948346871830),(1379,140204511600823),(1380,66497856856305024539598900),(1382,436896997912608776),(1384,31133455808773400576704534),(1385,1787959290313760772),(1386,123709488275616),(1387,74356280539203979342659716),(1388,38386863053417298511839264),(1390,38387490413869084560539692),(1391,14943393974161281957892),(1392,959367336950964276),(1393,12544475102787488333876),(1395,31133418946813200335077414),(1396,188567922065416),(1400,9334881253798960111668),(1401,7121298999747529670801),(1404,1040432681274720431),(1405,38388006895683750760792096),(1406,549711270762787296477539614862),(1407,9408708773487305965734),(1408,9076811516241478590614),(1411,139105000005820),(1414,968391031027605556),(1415,1148524020200898612),(1416,1022420481855488052),(1417,140204511650014),(1419,12654930343813439741990),(1421,126457864577158),(1423,1135012671898640540),(1425,9408839377876499710124),(1429,1720444884026351671),(1431,1013427027301343385),(1432,391859900516638745),(1433,123709488275649),(1435,886403153092134329877170602060),(1436,1148524020133707828),(1437,8781650092566125265041),(1438,959372835784204340),(1440,1148541614467752086),(1441,7859020123015071555636),(1442,64382863906313925882445969),(1445,7969952822022145908869),(1446,1720444885033402430),(1448,140200014716980),(1449,1130533264211607716),(1450,626468994951359377009343496244),(1451,4021840617514677665841),(1452,27917549593),(1454,1148513574035103796),(1455,130868544510761265497579528),(1457,118208037281844),(1458,35738288857105),(1459,84628128138279866016727065),(1460,1139548157161881652),(1461,1878056576125411364),(1462,4685909893919564873760),(1463,12987079838376621506589),(1464,1396163717401862163),(1465,1396149973036507155),(1466,12987079838376621940768),(1467,38388006895682650913603616),(1468,140200686092304),(1469,959370087005102132),(1470,38386973864503724162400288),(1472,8043753310768959438996),(1474,1031446924644491461),(1475,108313439338637),(1476,1612345298024710199),(1478,7707625171273383367602563061235756),(1479,38387896201692564689485856),(1480,8117540287063797243956),(1481,9335025395928627650612),(1485,14967038156),(1486,14094708658021262041135),(1487,1477236208819634201),(1491,106390084249001693230407705),(1492,2398355979149968146440),(1493,564567156693471044645457993780),(1494,1819489987679600669),(1497,1612345298024783927),(1498,121510330744989),(1500,14429642884),(1502,1616826354777866278),(1503,140203706294465),(1505,1148536114761842854),(1506,8191322743263783526545),(1507,28789964825),(1509,140204712829111),(1510,1148539963723669556),(1512,19931594777),(1513,140204511576166),(1514,10367633169960086642720),(1515,1148539965200146604),(1516,38386973733881740769075225),(1517,18790744089),(1519,9408875427566454497470),(1520,119696643221686665118744605),(1521,123710025162956),(1522,968378385771675814),(1524,4021840609816753848364),(1525,9408947485158680010804),(1527,990910129817288852),(1529,115465402853049207104331808),(1532,1477234009930588168),(1533,1139527816062410804),(1534,1139541013154799748),(1535,1824027674583752780),(1536,1148555359436914878),(1537,1333121018260299781),(1538,4686022494356817584183),(1539,154484605239304),(1542,9335020892328060756020),(1543,14093884496543492988990),(1545,623989487689483388551901184148),(1546,140204712927447),(1548,140204712501300),(1551,1783495277937418316),(1552,932341890627543180),(1555,4021840617514677665836),(1556,4095636594410358423596),(1557,5172554243986944112202939708252212),(1559,222105711362097),(1560,4685896367176019271718),(1561,19647332235245232545071112),(1562,869298094457880628),(1563,3394583733124747821061),(1568,21104029984379203537949636565013889032),(1571,12953534641),(1572,14462706768234515324934),(1574,117107988676660),(1575,1878109354898235477),(1577,1715907196182986784),(1578,194067023839240),(1579,9076811514592278274183),(1580,1148541614736203933),(1581,1022615549772223291440935460919),(1582,38387896273767753061204000),(1584,1148536114828992564),(1585,66498484090637877402304657),(1587,140204712829133),(1588,936844940499099788),(1590,7859141735599918260276),(1591,12987985061900917964832),(1592,1603350193599430733),(1594,11437445232199360462895),(1596,7859258839083149664308),(1598,7674638256168252850309),(1600,1896240299089592345),(1602,7969961797884983779461),(1603,1747456585514975276),(1604,1013423726082072711),(1608,9408825852231861542964),(1609,9335065929974743072916),(1610,139105000005852),(1611,9076770979995400216723),(1616,247607655226182272561078116356),(1617,940923894979775973805147693064),(1618,7969822190145161560199),(1619,309514329740872988338164072470),(1621,990912328840544404),(1624,15385021457220860780550),(1626,186923755470933),(1628,855785096552194183),(1630,1842020078028251140),(1631,1148541614467678398),(1633,1002816060207492161224199684100),(1635,77076142299432357417246854),(1639,1540353673946374166),(1640,8449437545957482864692),(1641,3579078225696647258134),(1642,114859759342597481028755488),(1644,93702081476068454808363030),(1645,990910679573217413),(1648,8486502186286723874976),(1649,1585335794821341216),(1651,17114579119),(1654,38388006841624610300231709),(1655,8301967182757513920662),(1656,140202162692249),(1658,140202833731774),(1660,454911396824932377),(1661,3579082718850914066440),(1666,140203706294462),(1667,17114456254),(1668,9335178530960543547549),(1669,1876070),(1671,9076770979996205965462),(1673,19647332235249081641074710),(1674,11806488217657465561105),(1675,14093884498192558989367),(1677,8449622214436684669076),(1679,932333093527847048),(1682,9076838537839242788999),(1685,8302034752697594519705),(1686,8322211925),(1688,123709957972125),(1692,8302034753247350726816),(1693,68010194789996373361197108),(1699,1148538315932745878),(1700,139102986289204),(1702,11437553318590417354774),(1704,2695489),(1705,140204712960188),(1706,9408771827179080302737),(1707,7563957791726800871560),(1708,139103590424753),(1709,1139536614906896436),(1710,11806353092076257116189),(1712,9076811514592278274198),(1713,68010047175511386971357332),(1715,140204712960220),(1717,463918594066366486),(1718,115465919361883271307444302),(1720,8302007711856162185364),(1721,1441256895997812796),(1723,1148518522240155798),(1724,1932097572630437905),(1725,3468379729264097099801),(1726,1148515222295814196),(1727,1040453574210543748),(1731,1837528577726980174),(1732,38386715538020300621275180),(1733,1148541612991152304),(1735,959351393092788276),(1736,15237433991081979469849),(1737,999917878961578119),(1740,3394583743570578186262),(1743,8449626711987856973876),(1746,153935990169617),(1747,8302034753246813757468),(1749,9335065929424986906676),(1756,4686036005155699957847),(1758,1585320401322909713),(1760,1130524467044843668),(1761,1441220604597608465),(1764,140203236532443),(1765,11843381705806361255968),(1766,1031424930250530868),(1772,125357547421861),(1775,139103053717710),(1777,139102919041076),(1778,1540287703248216083),(1779,122113314134169622902423577),(1780,140202632208556),(1781,3468379745756368805910),(1783,986407079945412756),(1786,423386197889835033),(1788,1148541614467260561),(1789,119998506430757941471871001),(1792,89471284000410157895974916),(1797,1112490274037334068),(1799,14020088513049064382509),(1801,38386900045993434027507756),(1804,1022438075987951764),(1805,9335083942172886859828),(1806,871547570167862391244243435552),(1807,119311306506264),(1809,114859759342613973703311405),(1812,1477234009930588228),(1820,1648378493358686257),(1823,3320796782121629925382),(1824,8117526774614707970100),(1826,9076870067985173766183),(1830,27204041026120537960800260),(1831,1013430877068820637),(1833,463926293131092053),(1835,162730942431257),(1836,8781663611061588770958),(1838,140204511649982),(1839,116561924366485),(1850,8117414157133615939717),(1853,3578961118363514093593),(1854,37782252628212986168188974),(1856,11806353092076257017881),(1858,1396172514904227895),(1859,124833028320445410897748006),(1860,436895897662758937),(1863,1860043277261791270),(1864,1860043276791988246),(1869,4612235513112969232461),(1872,1724914395572043824),(1873,15436669071),(1874,186923755413586),(1882,180333262274585),(1883,1531292599561445461),(1884,1540300898462031959),(1887,1333121019401314312),(1888,1603336999258464261),(1890,9076622327119615262772),(1891,14943123725194264461318),(1892,180325276221465),(1895,1585320400853245984),(1897,1819524072808636460),(1900,1612356293946564646),(1903,14020088496555651866684),(1904,1040435979809603719),(1911,4612235513111626752032),(1912,89471357796394751366332422),(1913,140202162528413),(1914,153935319080967),(1917,14093884496544365289527),(1918,77077323026175359179792536),(1919,1819484489450373164),(1923,74356059178275094828253334),(1929,6936818032816577216652),(1932,9408695262138332397718),(1934,1216014784571498502),(1940,17114325164),(1942,1441221704109383712),(1945,17114456257),(1946,2361444477154332286992),(1947,1639370194458083389),(1948,1819489987813892140),(1950,123709958094993),(1953,1148557008100360244),(1954,4685936918815998222391),(1958,37782068115712061126942728),(1960,1603338098971279396),(1963,9335043388883103547537),(1964,12819292332),(1965,68916446482411162749247630),(1966,57430433499270498303000721),(1968,12282159236),(1969,936832844864520327),(1973,1585336894333091919),(1975,1108002618603675700),(1977,10268893316),(1978,123709890871453),(1979,123709554950301),(1981,841827035144207538489986695172),(1982,15101321420),(1985,17114456239),(1986,841827035328706507723679875078),(1988,17114587340),(1993,6789185535630768283700),(1994,2576175537620538743601358491303982),(1997,4685909891720541642777),(2000,139103322153113),(2007,37782363340203724858834988),(2013,1013428677374476448),(2015,8080633258976881049740),(2018,139103322218702),(2021,7674638256168252833927),(2022,554661822953447996015993102484),(2032,1072094462027890865181628301337),(2034,180326417072145),(2038,1261061223655587857),(2039,1769967985911013454),(2040,7674764365205163180177),(2041,14906410399175895416861),(2042,38386900045998382567800838),(2045,1585320400316006429),(2049,6490685539258284913163526734315549),(2054,12483698833),(2056,8117526774614708133940),(2058,1441187617906622493),(2059,2695441),(2060,1148541614467506348),(2061,4686035998006323953693),(2062,8707894651364685422644),(2065,14228693133),(2067,9334881261495541506100),(2068,9335083923479846879284),(2070,4612122917624860950560),(2071,1720444885033271343),(2073,123709890928846),(2077,229254953099349),(2079,140204243116222),(2082,1531274456545738758),(2084,1333090231263731720),(2088,38388006895679900658098201),(2089,4611978784842451255318),(2090,1878051627853266950),(2092,38388006841624609830600733),(2094,229254953140309),(2095,38388006895679900658098193),(2096,1724948480633724960),(2098,96718751479049958212427805),(2099,1032469801378655070058145005574),(2100,4612140935321771155488),(2103,7708187255893969360899243682308125),(2104,114860939934234693262360653),(2105,1477234009796354073),(2106,1751935993403334700),(2110,1842040971433844782),(2112,37782068115730203068801032),(2113,9076838533990616522902),(2115,7674777874904533672081),(2122,7674683292164526555269),(2134,842263300809064500),(2135,1860043277530087479),(2137,8449599694789078458420),(2143,66497856775238581174181940),(2145,64986551926765506207555719),(2146,1139540462862049332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29dc7ac817904ad 0x11120bcc093094a 0x220ebca05168a 0x1e403a8f590da6) (w 0x1e653f81591f7e 0x252c47d8e1904e1 0x1e603c8bb50b5a 0x7be0c48bad2005)) (q (w 0x220f8cff1077d 0x19fc211841d192e 0x7e60888ec483e7 0x1419d85f105e5) (w 0x1974857877883ff 0x102c0ff898320ca 0x89c25d81c1147e 0x343c334885710ca))) (q (q (w 0x2124434810510a2 0x124405580dd0b3e 0x24bc6ef81f31096 0x1428184bb0bf2) (w 0x1a0c0028dab10c2 0x17e46ef81051a1e 0x219c28184bb125e 0xdec68441ff800a)) (q (w 0xdec2694201800a 0x3cb2102c0050402 0xcfc3ef8c290f06 0xd742dd846f069a) (w 0x7042948ddf13ba 0x1cc402488468423 0x8740ea8e8f0286 0xc64092838b0616)))) (q (q (q (w 0x3ec41d8dcd0f4e 0x142bf860910ca 0x2dec424833b024b 0x37441e885112a2) (w 0x3e0c6ef4215800a 0x21a46a98d67135a 0x85642f8005042a 0x36c3ff82051911)) (q (w 0x72c6498817116e 0x85443085070aba 0x7fc42b800501ba 0x36e00280ab10ce) (w 0x18241be810d0639 0x19d4179410d823a 0x14071837b1726 0x2e1c05781f48397))) (q (q (w 0x19c11d8b63051e 0xed40218b1b0012 0x10145c280c1007e 0x3d6408e86830976) (w 0x30600282cd0326 0x246ef84d510ed 0x7fe00280d101ca 0x2182102c0e507f9)) (q (w 0x36c42042158892 0xbd40fb8694842f 0x1e1210dc005038e 0x86c0ff8695098e) (w 0x2f620ffc005038e 0x2fec42481ff0676 0x215c06d82f70646 0x167c4348617042e))))) (q (q (q (q (w 0x14433860910ca 0x30343ba80c083ff 0x18242d780db01c6 0x7fc42882cd10ce) (w 0x3fec0f741ff800a 0x1f7c362804516de 0x257c46386d70f02 0x1c2438787110e26)) (q (w 0x86e42481ef825a 0x1824434886503fe 0x71c02f88670b3e 0x854002821710ae) (w 0x146c35c41ff90ce 0x83c12b86410ca6 0x19ac143901d09b2 0x1acc3828ddf0cc6))) (q (q (w 0x185c6ac891d152e 0x85600284850976 0x219a10bc67f2105 0x22e20ffc1ff042a) (w 0x2f8210ac00501c6 0x17c2bf8a791506 0x18546854223838e 0x21a45e588510453)) (q (w 0x185c10a88490446 0x36c42085af0a1a 0x215c43381ff10be 0x219403683d2846f) (w 0x190432986090546 0x1a4c5aa894b0942 0x35243e1833b0cda 0x185c6ad891d192a)))) (q (q (q (w 0x36c42084c50bc2 0x157442b81ff10be 0x14433823710c2 0x15fc0dd871c846f) (w 0x85429488691092 0x121430b891d1aa6 0x143400280cf10c2 0x219c42f8237019e)) (q (w 0x36e0ff80db1082 0x7fe0028367152d 0x20ea11bc00510dd 0x51406281c9030a) (w 0xcec0c1817d14da 0x2ed4687866905e6 0x140c421892f01ba 0x29b2062c0050976))) (q (q (w 0x3120c1c3510382 0x4140c188490be2 0x140c42185f901ba 0x217c00280db0976) (w 0x7cc4a540c590ae 0x12ec21180090176 0x142fc8b0d0a06 0x6f40f8883a8177)) (q (w 0x3a8c1a88a6d036a 0x235c27b884904de 0x21845f18105005e 0x12442fc85290176) (w 0x1aec17b8503125e 0x31442f800501b6 0x145a140bb90ae 0x7c61d882b8818b)))))) (q (q (q (q (q (w 0xefc52281590bde 0x215a0f9c1d5108a 0x7dc179424d907a 0x7647dd42618582) (w 0x346c46b84450942 0x934430850701ba 0x2ee42080bb000a 0x936002836d03ad)) (q (w 0x2ee002883f0175 0x2403081f100e5 0x35f46158f73018a 0x142e381cd01ba) (w 0x29a4722830483e3 0x169408288c284c7 0x387c25d84910bf2 0x3a2137c00510be))) (q (q (w 0x3a624e805d055e 0x1de4138c88d1d0d 0x26da139c2271aba 0x18d432a88051fde) (w 0x40b44af85ff1712 0x63c48f42798822 0x1de440e878f202a 0x9cc1c8838d04f2)) (q (w 0x150403e902d0afa 0x7c442483510382 0x21a420880e91076 0x1f600280ab10ae) (w 0x21443080db1a16 0x2ee05d886904de 0xc14180821f1dfd 0x2ee05d8840831f)))) (q (q (q (w 0x9be16880d105e1 0x39f2102c0050409 0x24644b083cd19c6 0x1c4c46387810fbe) (w 0x1a1c04187090e22 0x9be002826e84fb 0x382141c44d184d 0x3862808b011ac2)) (q (w 0x71c02f827d0259 0x218406d8d0b0726 0x9f600280bb005e 0x3ac3cc8eb509fd) (w 0xabc39b8e7b16be 0x16a408d883b093a 0x71c25d805f044e 0x19ec05d802f10c2))) (q (q (w 0x342c002827d10d2 0x36242bd8e1c8237 0x338c17f825b072e 0x1f7c1608045048e) (w 0x22344af88c70dae 0x1c24387871305e6 0x20c34a812d03ee 0x14343822700be)) (q (w 0x69453b88d084fb 0x20ec1268093094a 0x38c075827d038a 0xbc43081d106da) (w 0x1fe20d2c0051092 0x223436b830304c2 0x1411387090e1e 0x31f45dc820884c3))))) (q (q (q (q (w 0x2e6c04984a514ee 0x20ec15f8b45049a 0x7440d282611fda 0xdb4017886101c6) (w 0x21241f180051092 0x36c08d88571a16 0x3fca08dc0bb1092 0x3b43bc87091d8e)) (q (w 0x3440b241a581e2 0xe7c34c86970f9e 0x9cc1c581b3034a 0x3ac410840b1d46) (w 0xf042fb81bb02ce 0x321a0b2c0050b52 0x1f7c83a86a719c6 0x1c2c3898bd51126))) (q (q (w 0x21a40b2812b0c02 0xf041a881830646 0x6ec02f812305ee 0x2f6a0b2c2270a82) (w 0x1d3415841838376 0x17040b7825b093a 0x1f7c02287f9048e 0x1c4c4af88c70dae)) (q (w 0x6ec02f87090e1e 0x1162a08183044e 0x11144a5866b1b3d 0x3ccc0ed8221207e) (w 0x21a4002867b075e 0x17840b28857008a 0x342c05d811b01b6 0x2d5c4f6404590be)))) (q (q (q (w 0x2ea423e85490a26 0xe4c6028a6d15b2 0x1a1c11383510372 0x2d020b2c05f07d2) (w 0x17840b288691772 0x81408d80bb01b6 0x217c02288610a02 0x137462b8c4c8237)) (q (w 0x19fc55d903304ba 0x2184280811b10ca 0x1442f84bb008a 0xafc25285de808b) (w 0x15fc42b82b51076 0x11208dc0f520a2 0x63a022c0bb0452 0x7e205dc7690b12))) (q (q (w 0x596002868301ba 0x140407082051581 0x46478c40e18d06 0x5be00282cd0462) (w 0x10940eb8069008d 0x95c0b58231012e 0x157c071819102ae 0x11e002811903a6)) (q (w 0x1a6002831710dd 0x212441d80c506d1 0x21942bf812501f6 0xc646e687a70c12) (w 0x217c5bd833b10d2 0x215c06e893d02ca 0x1402288510156 0x21842838d70812f))))))) (q (q (q (q (q (q (w 0x214406e8319012e 0x25e0028841008a 0x47c41d8c791509 0x95c19d810d0182) (w 0x12ec09190ad05e6 0x38443083c1012e 0x214416687750c12 0x3ee00280e3008a)) (q (w 0xf5c2948d790e71 0x434060883b17de 0x38c3ba80fb03ee 0xf0409182cd1092) (w 0x214407088610c12 0x7bc0028097008a 0x25c304886500be 0x217c0708861017a))) (q (q (w 0x3ee002804510a2 0x10c63c849d1341 0x2084060883b0816 0x1dd41d9811d021a) (w 0x17c09182cd01c6 0x25c34184bb0c12 0x38443080bd0782 0x436002804510a2)) (q (w 0x15cc12880c117dd 0x10c2148c4d0476 0x4741dd8bc31042 0xb3430480db0d3a) (w 0x38434180970246 0x434002804510a2 0xf0442f80fb10d2 0x3c1c13a8ac08087)))) (q (q (q (w 0x10c42b8317109a 0x2144166885f0d06 0x23a021c005008a 0x1e47ac8179056e) (w 0x73c0718775018a 0x1dcc316884901d6 0x15fc6dc8223110a 0x2f427282cd0d76)) (q (w 0x219420880db0b5e 0x10c02288510c12 0x1e6002809700be 0x5bc44e80c70011) (w 0x37bc53f8b5d088a 0xb3407187750516 0x11442883bb0cfa 0x309c353408f800a))) (q (q (w 0x26ac3858bd51126 0x23c42483510a82 0x14342f0807910d2 0x10f409184e50b5e) (w 0x2b342088027205a 0x17c304886501b6 0x214405e8043012e 0x2203cc005008a)) (q (w 0x157c16680471592 0x11e00281d314fe 0x33bc37d84bd2165 0x38c14981d30abe) (w 0x12bc748408f800a 0x4ac2028e410e12 0x28a404780eb1ec2 0xa4c7ac8f7d008e))))) (q (q (q (q (w 0xb3407187750abe 0x17c091860910ca 0x2f404b804309ca 0x1e4430804510a2) (w 0x1b46e14047800a 0x152476f406d855e 0x16142c187a91126 0x4ac442881f0e16)) (q (w 0xe841f88a0e811f 0x1e5436f8eb90756 0xe3c617888b12be 0x1e9447787090e1e) (w 0x3bc079812d13ea 0x21241a8806d011e 0x36c26285e1008e 0x10c208809700be))) (q (q (w 0x214405e860910ca 0x11e0028079008a 0xeec5a983ff0e85 0x37a4107861b158e) (w 0x11c434867d0b3a 0x1e4430804510a2 0x15fc38e4047800a 0x2182036c1bb0a82)) (q (w 0x25c06d806d00d2 0x215c59e88490086 0x140228851008e 0x21a47b08b388087) (w 0x215c18b82750086 0x11442882cd008e 0x102c5c44043800a 0x142af8b90808b)))) (q (q (q (w 0x197432f8ad0808f 0x1b620882271ad6 0x41f45c781fb1da5 0x18c43b4843d197a) (w 0x20c8168027110a 0x17c0e3857f1b72 0x10d2013c6870822 0x1cc402b82450026)) (q (w 0x313c3af40138f1e 0xb0433989810bea 0x1a7c19d860d05e6 0x14343853913b2) (w 0xb2c01a8f8480f3 0xc144b0865d0cbe 0x257c46389071302 0x20a440e88230e76))) (q (q (w 0x1a1c1a940358726 0x260407e83048107 0x2401680830ebe 0x1e43a282130dc2) (w 0x18c401a87e71c1e 0x178411380cb180a 0x219c34383930a72 0x2d8c06a8d0b000a)) (q (w 0x1a1c1c989e11092 0x219c42e885110d2 0x3fca01ac0050086 0x17ba03cc1c10312) (w 0x7547ab8c630572 0x20e002837b01aa 0x3541bd870505e5 0x1c12047c0050c2e)))))) (q (q (q (q (q (w 0x1f6c03c40978c2e 0xfb452140c18f06 0x3fcc03c87690fae 0xe4c0e08b6d0a76) (w 0x31c82a877a818f 0x3640648009005a 0xbca016c0050a76 0x419a04bc005012e)) (q (w 0x1dec32f82cb082a 0xcec832898304e6 0x2db419e802d012e 0x23c424853b0382) (w 0x89c021885d0726 0x43c0a080b2811f 0xadc04a8663094a 0x318c3e486b7088a))) (q (q (w 0x724251409583c2 0x15b45cd81f2812f 0x2404a8185011a 0x185c2f080a316c6) (w 0x41417382e9041e 0x25c41d808f0426 0xe4c3048865044e 0x141e0885110d2)) (q (w 0x90c0c488d2812b 0x1e0444689af0fb6 0xcf406387790efa 0x7dc04a88490382) (w 0x18244328227011e 0x217442888690726 0x36f201ac043006a 0x25602e82af18aa)))) (q (q (q (w 0x3244163818503c5 0x40342d4810b16c6 0x1406a90ad03c2 0x1de432c86f4812f) (w 0x7041a889e1079a 0x30c19a82f28147 0x12a434d813d0cea 0xe2c6aa81ad19c2)) (q (w 0x16a408581d50146 0x30e00280971092 0x355c22284a50db5 0x57480682570282) (w 0x1b940ad81e1021e 0x3382064c0050986 0x16a40ea869b1aaa 0x32442480a30716))) (q (q (w 0x41400380090986 0x83c10982e905ce 0x89c04a883b0186 0x219c304853910ca) (w 0x19ec2cf885d10a2 0x1e0028043006a 0xda441d80a71a29 0x212406a8b630216)) (q (w 0x141c9868713c2 0x7841098676806b 0xd443480d5012e 0x217429c80951076) (w 0x2204bc0050086 0x23433a84c30c9e 0x355467081b10d36 0xe2c2d4810b03aa))))) (q (q (q (q (w 0x20ec04b88490146 0x18244328227012a 0x219c29c803510d2 0x10c003885d10a2) (w 0x7848614035800a 0x219411380951076 0x131c00485290c12 0xdec81389230426)) (q (w 0x1430b80d515e2 0x7544d78ab4812f 0xb441d81050efa 0x2540fb8213018e) (w 0xe4c113808f067a 0x217429d859f10d2 0x25c42481c10086 0x214401a8d0b000a))) (q (q (w 0x1e420885f000e 0xb642080ab10ad 0x3d72003c005000e 0x5543ba8b5d1e52) (w 0x30ac0048f7305a2 0x3546be8c911276 0x342a01ac005039a 0xc2047c85101d2)) (q (w 0x15f471f82790f5e 0x1b457380f901ee 0x219469681330a72 0xd4405183910c12) (w 0x20ec01a88490382 0x16bc4a48509011e 0x25344348d2d1082 0x1394021885d10a2)))) (q (q (q (w 0x1e002802d000e 0x2cac1138bf31c71 0xf3461788d3065a 0x202c0e38393138a) (w 0x17042bd8282805b 0x2d9a01acbf30b76 0x73c039408f96ea 0x185c8624073800a)) (q (w 0x2174294853910ce 0x1a7a04bc0050086 0x20a441a8035806a 0x29b41a78fe10fbe) (w 0x379a053c1c70d0e 0x330c3f38cd51e72 0x1e0c389889314be 0x71c3ef87d709d2))) (q (q (w 0xdc1638fca8187 0x68c49040c7839e 0x6bc63e8cd110ea 0xef406380190012) (w 0x20ec6be8073039e 0x16ec24a85771b7a 0x29c43480c3174e 0x71c021885d0bc2)) (q (w 0x48c1e08323012e 0x66002800710a2 0x223446387810059 0x23c5ff87090e22) (w 0x71c2dd8f6b1d9e 0x8d48398c1e805b 0x297c6618c2f0eaa 0x231c3c989c516e6)))))))) (q (q (q (q (q (q (q (w 0x13a43c1873b0e26 0xb43ef87d50fb2 0x217c2cf88690726 0x25c00c8d2d10ce) (w 0x2144021885d038e 0x219a00cc005000e 0x21742948539123a 0x3cdc351402d8086)) (q (w 0x1c2c44980978d3e 0x30e07a8a20814f 0x2ffc0478801014d 0x3dac34385bb19c6) (w 0x89c82487f8811f 0x231c43c8d6d1b12 0x25c414881d0e6a 0x1a1c3b488011016))) (q (q (w 0x42fc03340a780be 0x14442ef856f1b26 0x16dc24a8499014e 0x48c2d780430bc2) (w 0x2e2053c0051ed6 0x10c42e83ed00be 0x41140788128818f 0x20a44118713120e)) (q (w 0x31c5ff8801012e 0xf745cd80a70b6a 0x23c0e2883b057e 0x217c287805f1ed6) (w 0x178434381d10186 0xdb401681230b5e 0x10c42e886710ae 0x54c2dd408f800a)))) (q (q (q (w 0x31e0e28b78814f 0xb40478869014e 0x23e002885706da 0x182450a8e8510c9) (w 0xd6c4b08c0f184e 0x1a1c34f86a304ca 0xdb401681670bc2 0x10c42e886710ae)) (q (w 0x1f5c44987df0e76 0x6404787d5118e 0x23e002800710a2 0x3d425881531129) (w 0xdb4063885110be 0x23c4348ef3000a 0xb4003804310ba 0x1400c885706da))) (q (q (w 0xdcc28782d6805b 0x6442b802d0086 0x6600381230b5e 0x1d045698d991a99) (w 0xd3419f89c5173a 0x2f643c087651066 0x217429d8055024e 0x217a016c1bb0086)) (q (w 0x217469688670b3e 0x2d6202ac0050086 0x21a402a83511456 0x6ec021885d005a) (w 0xce41ac8a2a805b 0x23e0dd853b0e16 0x18240fb869510c9 0x29e00280431c36))))) (q (q (q (q (w 0x29c433808f17b5 0xb442b81bb0bc2 0x64424804310ba 0x4112016c00710a2) (w 0x11cc47c8ab70622 0x17c38e8a470e16 0xb4434805517b6 0x10c42e81bb0a76)) (q (w 0x1c42880191092 0x6630d8a3c800f 0xb600283650d61 0x1c4c4838ef52089) (w 0x23e3518a011046 0x4b45238cb10e15 0x31e021885c814f 0x832064c00506ed))) (q (q (w 0x1417640cb800a 0x38600282f081b7 0xbba07dc00510e9 0x1418b40fd800a) (w 0x436002836a820b 0x2322087c00505e5 0x140714119800a 0x34600280d081c7)) (q (w 0x39206cc00501b1 0x1416840e5800a 0x49e00282cc824b 0x82a099c005059d) (w 0x14107413d800a 0x556002821282a7 0xdea0adc0050909 0x141bc415d800a)))) (q (q (q (w 0x5be002891a82d7 0x273a0bcc0051431 0x145144183800a 0x63e00289d48313) (w 0x2d420d1c0051671 0x1451c41a5800a 0x6e600289ac835f 0x2c420ebc00515c5)) (q (w 0x1450341db800a 0x7be0028b6283c7 0x21f20fcc0051831 0x1461a41fb800a) (w 0x8260028baa840b 0x1aa105c00516d1 0x145e6406b800a 0x83e0028bea841b))) (q (q (w 0x31b20a7c005029d 0x145874213800a 0x8d600288148463 0x34ea122c00518c1) (w 0x144b7425d800a 0x9960028cd084c3 0x35f2139c0051b1d 0x146ad4275800a)) (q (w 0x9f60028de284f3 0x3732141c005107d 0x147004285800a 0xa2e0028968850f) (w 0x2d72146c0051e85 0x147c9428f800a 0x8fe002823e8523 0x3522149c0051279)))))) (q (q (q (q (q (w 0x140174299800a 0xa6e0029010805f 0x10214ec00518f1 0x141d24041800a) (w 0xa860028f6e853f 0x25ca153c0052051 0x144ef42ad800a 0xb0e0028ae08563)) (q (w 0x4ba162c0050c0d 0x1440c412f800a 0xb2e0028b3c858f 0x332166c00511ad) (w 0x1442640cd800a 0xb460028318859f 0x37206ac00501a9 0x1401240dd800a))) (q (q (w 0xb4e002836c804b 0x37a16ac0050779 0x1415940df800a 0xb5e00290be8567) (w 0x382a16dc005204d 0x1405542dd800a 0xb7e00287e48157 0x2f2170c0051181)) (q (w 0x142b040bd800a 0xa56002829485cb 0x40a173c00516f5 0x140454103800a) (w 0xba6002859e8117 0x1dd2175c0050c49 0x1456442ed800a 0xbc60028ca085df)))) (q (q (q (w 0x1242179c0051921 0x1452742f5800a 0x16002858e85f7 0x34b442f81e710c1) (w 0x21044338007018e 0xc0e003886085fb 0x2572069c0d501a5 0xb044c04045808a)) (q (w 0x24b4398810f111a 0x55415785cf048e 0x19441d8b1b04a2 0x14941df81ab0092) (w 0x7bc751814501a6 0x3544ae810b0b2e 0x215c282869d03ca 0x112184c6bb0156))) (q (q (w 0x276432e881d12be 0x21242a3835112fe 0x215c11385f70612 0xd4461940458156) (w 0xe2c15781bd00ba 0x2a445ef883b1092 0x1144348df90b2a 0x17dc021850510ae)) (q (w 0x11605582270d3a 0x8b407b8ff50999 0x1b458b888f09d6 0xe4c25882270822) (w 0x18f452c422d90be 0x39c1478f7505da 0x1b4075859d19ce 0x9c2073c0d510d2))))) (q (q (q (q (w 0x223c5584271844e 0x43a184c411044e 0x95c0d481f7066a 0x3ce461782590486) (w 0x1ebc00981d70dbe 0xe3462d81ad0e62 0x167467383090716 0x3ac07c80f703b2)) (q (w 0x21a4424841100da 0x12c4113822d01ce 0xbf4181804510be 0x21040558857018e) (w 0x5d40098130808b 0x1a1c083839304e2 0x3e420884b1044e 0x43a036c06d01ee))) (q (q (w 0x29f400440e783ee 0x19a433380d51ee6 0x2642108e5881ef 0x342a07cc59b0c72) (w 0x14c446f4045808a 0x234c1e541318a86 0xcdc41a87830e76 0x18bc3b4843d20fa)) (q (w 0x14c41c982270c62 0x388c5c641758a86 0x1b5c4498a150efe 0x224c71141ad8e66) (w 0x2fa43cd843a83af 0x8b6711869f0e8a 0xbf642487c30c89 0x3b642fe847b1325)))) (q (q (q (w 0x66c65f43098caa 0x14cc2a28adc8337 0xb2482282a90bf6 0x260420782470cba) (w 0x257c13886d701e2 0x1c3c30088f9111a 0x2f6c02f870b0e12 0x219c13c88490f86)) (q (w 0x48c021822710ba 0x37c00442798726 0x9e613c8d0a81bf 0x15613c805510d1) (w 0xaa40788fe10329 0x17c1c98ba90c02 0x6b41e38aa8832b 0x260432f82c9011e))) (q (q (w 0x345a0d6c6870726 0x1de441a87e7045a 0x1d7c446873b1126 0x18bc0ba8195035a) (w 0x17841138c050c62 0x1a1c1c984e5000e 0xc0c02a804310ba 0x75c7f04175808a)) (q (w 0xcdc41a882f0f06 0x14c42a186870726 0x5d60ba8d0a832b 0x3ec20381db0be9) (w 0x83c69881530c36 0x165433d80430442 0xcc2168270835b 0x1c241fa869505e2))))))) (q (q (q (q (q (q (w 0x151c8408bdb1a16 0x6b412c88490f86 0x2174434805f0442 0x1784191805502ea) (w 0xf0418181230086 0x18e459d4033808a 0x12b405682811eea 0x102c432883b0aee)) (q (w 0x3d430a874f115e 0x217c28582fd05f2 0x1561c9812310ba 0x3bf2056cce7051d) (w 0x5d61c58cf51eea 0x114019822910bd 0x1a941598f3c8067 0x61c17641ad895a))) (q (q (w 0xb8c0a9861b0db2 0x4541f2844511a2 0xbfc07582c10292 0x34c41698237060a) (w 0x107c22241878b2e 0x2433286710a4e 0x408c03f85f516a6 0xf94468861b0db2)) (q (w 0x1fe412381f70546 0xb4c113805f0086 0x75e2cb8d3103de 0xf940a480eb0251) (w 0x223438881870716 0xb4c0eb87310e72 0x165c11385f700be 0x8ac79a4187846e)))) (q (q (q (w 0x2f6c3fc8247036e 0x1ebc389873512be 0x197c1648ab70f72 0x75e113805f05fe) (w 0xfd456f8727050d 0x1b5c38884d11dea 0x1d7c3b1876511f2 0x30dc14341db80be)) (q (w 0x1bac3a58723036e 0x17c3fc824704b6 0x2ecc822420f844e 0x1c4455b8ef50cb6) (w 0x1cc439c88f912be 0xe5c1cc820f0e66 0x21242a381db03ae 0x178411388db030e))) (q (q (w 0x215c00b8867000e 0x10c42e80450066 0x362a003cd0b0606 0x16545eb82bb021a) (w 0xc0c42b800710d2 0x185442f40078066 0x21240f58f76821b 0x48c42f850b1662)) (q (w 0x1c42b804310ba 0x1e02283030066 0x200c21e8531012d 0x1e00388508067) (w 0x1b8c65e8ae91bc9 0xcc4e88eb8808b 0xfd41f68045087a 0x1a1c08384191482))))) (q (q (q (q (w 0x3532019c05f0962 0xd041338719016e 0x11648f843d0592 0x1fd432c8bbd1db1) (w 0x2de0768128812f 0x219a083c1250011 0x364642412586e6 0x54c4eb41879afe)) (q (w 0x1e9c14a81b902f2 0x1c341828505a2 0x2b5c244820a83b7 0x1e9c0818505052a) (w 0x1a0c093828505a2 0x8f2107c1ff000e 0x301c6d2422983ba 0x31a43e4405980b2))) (q (q (w 0xbac255856d00f6 0x47430b842f039e 0x17c10d422b800e 0x8ac41d421b9082) (w 0x14ba115c2a3055e 0x2aa2116c007017a 0xe2c5f2821d17a2 0x143c10d822b045a)) (q (w 0x219405e81270086 0x210443080070c12 0x21a20edc86703b6 0x76e0ed886705d2) (w 0x11fa0b4cf5902d1 0x2c1c7e2866d0942 0x185c0038683123a 0x8ae72f8b528437)))) (q (q (q (w 0x20ec0b581dd02d1 0x182415182af0436 0x8aa0b4c007023a 0x5ac153820b1282) (w 0x8740fb819304a2 0x1b5c0b48aa91cae 0x7fc4208bdb0e1e 0x10c4338617041e)) (q (w 0x76c00380bd024e 0x5ae676884882d3 0x140c1838b01aa 0x2f414282d10f4e) (w 0x1c0b480c70d06 0x2f140a980188327 0x1c15182af1076 0x2e9c4398adc8033))) (q (q (w 0x1e0447c88930fb6 0x641e886c10ef6 0x15dc19d834f0682 0x272c5b689851092) (w 0x210434380bd13c2 0x31c0b485390326 0x2184003860910ca 0x26dc24c8bfe83b7)) (q (w 0x2f41e18c2f13ce 0x14e40ed838f0d0e 0x1c43080c702d2 0x231c3ed803483ff) (w 0x1ccc39887391126 0x3409e40358d0e 0x1c9401a8243048e 0x383a006c5e10e82)))))) (q (q (q (q (q (w 0x7fc006834f18a6 0xe541c78be5043a 0x218429c81db0716 0x1a1c06380bd024e) (w 0x62006c00702d2 0x21242cb82d90192 0x5a406380070a8e 0xd6157883b001a)) (q (w 0xd4442485970031 0x2f401a89850676 0x660068169000e 0x41f45f487d30875) (w 0x261470787e70d3e 0x231c44988790262 0x1de43bd86310c5e 0x178400c83d10d82))) (q (q (w 0x1a1c06384e5017a 0x1c304886502d2 0x8a200cc00d0b5e 0x16201ac0070c12) (w 0x87401a883b055e 0x4742cb8be5061e 0x49c00680190716 0x64c42080070d06)) (q (w 0x2bc25280d6801b 0xf3c515877a8033 0x9dc00c883b055e 0x21240bc835104d6) (w 0x54c6a3803d0072 0x2b5c145800901aa 0x14081829305ca 0x49c14282d10f4e)))) (q (q (q (w 0x31c0038683017a 0x5a4430800d10d2 0x2f1c3c083cc8033 0xd600380bd06a2) (w 0xeec5e185a90479 0xabc41d81cf048a 0x21a40038609024e 0x11cc0074039801a)) (q (w 0x1b743ed8ba70b76 0x1dec3be878111f2 0xd442480391d02 0x1c05e80191082) (w 0x31c0b488610a72 0x93c2c587e6801f 0xbdc05e82a50552 0x5a44308539001a))) (q (q (w 0x3c1c580051082 0x6606380070d06 0xa3c01e817105d9 0x1c30481270476) (w 0x5540b9810e806b 0xa5c00481710366 0x7d40f78035023e 0x47434180050492)) (q (w 0x16a400381271786 0x73c54f8848806b 0x2f0c2d48035047a 0x144208019048a) (w 0x1824093800f0716 0x1c34180bd0782 0x3e006886902d2 0x2124316854701fd))))) (q (q (q (q (w 0x20ec25681e90ca6 0x5a405e82a3055e 0x31c80c861b0b2a 0x21a400782fb1082) (w 0x1c3048865001a 0x210405e852f0033 0x21a4003800f05f6 0x2b0478c4035801a)) (q (w 0x1b345548403043a 0x1c3c1c586d7197e 0x210400c8bdb006a 0x3c17d85952032) (w 0x1c34180bd024e 0x3642f800d10d2 0x354007ca511091 0x2c7c07b81828033))) (q (q (w 0x3d6465c830b0476 0x6407e81af0286 0x243443087a703b2 0x2f41e08609024e) (w 0xa1425881811a5a 0x21a201ac00705a2 0x31c4208035034a 0xca01ac00d000e)) (q (w 0x18244328d2d0bc2 0xce01a80c7001a 0x14e402f8419014d 0x34b401a80bd10c2) (w 0x182443280c70962 0x2ac201cc00d000e 0xe43cb884913e6 0xd4063803310d2)))) (q (q (q (w 0x360068007017a 0xce42080ab10ad 0x78c42f4035801a 0x1c17b88570073) (w 0x3442b4059801a 0x20ec1698af2814f 0x6d40dd81c51092 0xd411b8861121a)) (q (w 0x29c082829f00b2 0x2be021885d000e 0x151c56185771645 0x213c7b082651092) (w 0x494057886911ee 0x29c08282cf10ba 0x10c01a805909ca 0x1e0068007024e))) (q (q (w 0x345441d8977033d 0x219420582710ef2 0x42c5cd81c309ee 0x12ec70f80dd05ea) (w 0x214442e88410726 0x53c42b885f000e 0x15ac104400d800e 0x17ca01ac00702ba)) (q (w 0x344304043878e 0x16611a8218801b 0x29e06880e50011 0x594057c14f1081) (w 0x217c003800d10ba 0x17bc1df400d90c2 0x31e25285a70126 0x23e475b83f9066d))))))))) (q (q (q (q (q (q (q (q (w 0x2940258f1c81a3 0x164016404b8152 0x2bea016c0070266 0x20a02cc8670aa2) (w 0x7bc0c289c3089e 0x34546a88fe48107 0x23e40288f7a814b 0x243bd8ba90016)) (q (w 0x41f404683d1043e 0x10f41a081f3185e 0x29b42bb85810ed2 0x219c02c855120d2) (w 0x7bc0c280c70106 0x42c1c98b6d098a 0xfcc052883b03aa 0x1aec420885110c6))) (q (q (w 0x14ec82e400b800e 0x1dec3eb807880a3 0x2c424805100b3 0x2e003886310a2) (w 0x197c25a8643134d 0x2dac26487e70406 0x345c41788f91126 0x14634383f30726)) (q (w 0x63411c81572019 0x2340c4800900ea 0x1442bb81f30122 0x219c343853912f2) (w 0x61406980c70106 0x21240f780d50216 0x20ec00581b50382 0x1aec42884c5014a)))) (q (q (q (w 0x1c43183f31082 0x21840a78861001a 0x2bf2005c857000e 0xf412981390982) (w 0x2410c84f709fe 0x6e406c82b102f2 0xa5415681030306 0xf6003868305a2)) (q (w 0xb1486188bf0011 0xb4406a81e11212 0x1a0c14a80050222 0x20ec29c85ec80f3) (w 0xa4403c886703ee 0xb44431812705b6 0x1c3418841052a 0xf42bb8b7c80f3))) (q (q (w 0x141c5811110ce 0x212429d901b0d06 0x2104002838b00f2 0x1aec42b80bd0d06) (w 0x1a0c0938554800b 0x21840a78004807b 0x217c003800d0016 0x2e06680de800b)) (q (w 0x361fd87bb1d81 0x1e663887ed19c5 0x1405580af10c1 0xd444ff4005800e) (w 0x29646380d08107 0x2403a8f132129 0x287a03ac1cf0016 0x29b404b8ad90c1e))))) (q (q (q (q (w 0xe4c343835113da 0x1c4314097844e 0x2be7cd885c8153 0x72c271861f1bb1) (w 0x31e003856b042a 0x80408782ef17f9 0x15ac01a866d0cea 0x39a01ac00702ba)) (q (w 0x183414d85e50cea 0x19542f186b707d6 0x73401a40cd8d0a 0x14fc6e58e4c806b) (w 0xcec4ee83cd1a26 0x195434680cd0bce 0x7041c9857f0cb2 0x20ca02cc0591102))) (q (q (w 0x16448788350182 0x3d1401a88490422 0x5bc431857f0726 0xd600380051a5a) (w 0x219202cc0071059 0xb9c0dc805915f2 0xd4428812705a2 0xd643388571082)) (q (w 0x2124071850d018d 0x48c27288670446 0x217401a8857000a 0x5201ac0051a5a) (w 0x284c37b805707ee 0x11200ac7410e8a 0xf2c28a824117f2 0x30c4164873d0fce)))) (q (q (q (w 0x1cec82f80150682 0x1e0c71188310f26 0x345c4178893106a 0x561c986870afe) (w 0x269c12182c101cd 0x9fc152821f0312 0x224c3ed9071002a 0x20bc41987ad0e6a)) (q (w 0x5bc68b8393106a 0xccc42484c51082 0x1c343857f10c6 0xa7433382a0802b) (w 0x8645bb80030052 0xb4416181af132e 0x544288127017a 0x1314002884102de))) (q (q (w 0x5601a8857000e 0x6fa014d061205d 0x2b341a0907d034e 0xa402f80271882) (w 0x15fc0e388631dde 0x215c00380050d0e 0x3f3200ac035002a 0x214442482d1039a)) (q (w 0x12c44a680190666 0x15fc272885d1082 0x215c0578687000a 0x560028035002a) (w 0x812013c1af0431 0x414433815b058e 0xe2c6c8403590a2 0x29ac41d87090d4a)))))) (q (q (q (q (q (w 0x148c42481bb056a 0x3d42bf886702b6 0x5401a80ab1082 0xd6445e4035800a) (w 0x2bec62e89e9064e 0x15046698ca71136 0x116343857f0376 0x5202cc675033d)) (q (w 0x5ec24740af8506 0x1d47ad803709c6 0x24c610811b094a 0x20ec15f824d168a) (w 0x2814286806b056a 0x21240e882d301c6 0x1eb4431838b008a 0x15fc27280af01ea))) (q (q (w 0xd400280150156 0xd640a84037800e 0x2ddc62e8afb064e 0xb2c42481bb0a82) (w 0x1a1c01b828310a2 0x541e0857f006a 0x34b442e4035800a 0x30a01bc035000a)) (q (w 0xc1a022c85d0a72 0xb203ac8490376 0x7445598c470576 0x2174082807505a6) (w 0xdc141804510a2 0x54002857f006a 0x15247ca400590c2 0x140f38866802b)))) (q (q (q (w 0x3dd469c8444805b 0xabc3f888650332 0x51406980491076 0x141406a854b03de) (w 0x102c08581d90b2e 0x2d2c0cf403592ba 0x21740b784bb028a 0x219201bc0070a0a)) (q (w 0x20ec40e8271030e 0x41642a382af13b2 0xd44248351006e 0x764085895d0816) (w 0xb400285050b2e 0x358a01ac3930152 0xf442e816b01aa 0x2f40b2811105a2))) (q (q (w 0xd4002850510a2 0xcc42f8841005a 0x9f44a18e4e805b 0x2e0201ac56502ba) (w 0x2aec0538cdb0a9e 0x12ec2cb85b31afe 0x86406d40378a02 0x9843378323046a)) (q (w 0x5c17b815d05be 0xabc3d4403d800e 0x10d45cf83c908e2 0x1e0419d85330a8a) (w 0x1c440b189350f2a 0x2f6c02f83f30e1e 0x11609188490f86 0xf42cb814d10ba))))) (q (q (q (q (w 0xb409180a90726 0x215c00285af10ce 0x5e0028867002e 0x10d4432840f123d) (w 0x1f343ca86ad03fa 0x15141ca838f0372 0x58c385870f0a66 0xfcc0968935008a)) (q (w 0x217402f8127023a 0x16bc42888490f86 0x53409180a9000a 0x144338597027e) (w 0x219c01680170022 0x1342008c85f000a 0x3bbc0ca8fe10f72 0x5e34380050b5e))) (q (q (w 0x10d45cf84711149 0x22043c9800d1d4a 0xcdc417883111f2 0x142d785310a86) (w 0x23a006c3f300be 0x1e44021805108f2 0x3452189790e66 0xe4c34380f101da)) (q (w 0x3362006c3f3002e 0x1cec38988931c46 0x5e41a882f0f06 0x35340298ebf0269) (w 0x1d7c3858733060a 0x2174006801701a2 0xe4c34380050b5e 0x25c432400d80be)))) (q (q (q (w 0xbc01b88490f86 0x48c00285af001a 0x36054802d0022 0x14a43ca826d1b4d) (w 0x17c5ed89350e1e 0x212200bc16707e6 0xfcc02f80171e9a 0x2ee46928114802f)) (q (w 0x97473a86630016 0x111426081590a4e 0x34c416981df05c6 0x89c624400b8b2e) (w 0x660182470002 0x405090871075 0x3ac0a483e511a2 0x4a405b8ef5086a))) (q (q (w 0x1ed438987350f2a 0x17c26880b90f72 0x128423782d307e6 0x77c00585291eea) (w 0x2ccc42e8017046e 0x111c24f40018b2e 0x1e2426087ab0aea 0x11c433f841b09fe)) (q (w 0x10d443280eb0816 0xe2c0eb81291dea 0x3cf439d87130f2a 0x20ec3dc87b5035a) (w 0x151c0db8cb50172 0xfcc00b80011092 0x17c2cb8b3310ba 0x142d7800d10ae))))))) (q (q (q (q (q (q (w 0x4434e802d0152 0x2e2a38a368003 0x2f6c38587070e11 0x2124005885c801b) (w 0x3605e800c8017 0x11e43c880a50f1d 0x142d7800d11be 0x362a1853107e6)) (q (w 0x11bc0c482d70139 0x3b8448f82330012 0xe3c5f281b1007e 0x150c006838b072a) (w 0x49c2cb85290a62 0x7bc218885d023a 0x2f43438eef03a6 0x17c1f98935000a))) (q (q (w 0x2f4002843110ba 0x3642881e310ae 0xd442a3858b13b1 0x217405e800d1092) (w 0x21440f1843110ae 0x440168001000a 0x20a000c85f0152 0x46424800d8a8e)) (q (w 0x29b44f68015171d 0x21243e1835120a6 0x2a434383930002 0x2d341648a8e802b) (w 0x22344638d4d060a 0x4bc09d40178726 0x7640a58ca5028e 0xb6003850701ba)))) (q (q (q (w 0x23a2017c6750411 0xb201bc50701ba 0x1b44087402d85a2 0x1c071819705de) (w 0x147d08372807b 0xcec750403f89ca 0x15dc01e88b310f2 0x242e7867512b6)) (q (w 0x2cbc0238f7308b6 0x2ac42b80230abe 0x14283806b03b2 0x2a2c7b94023800e) (w 0x27640c28529006e 0x20bc0de88931076 0x1a1c0028879171e 0x2ac42b835101ba))) (q (q (w 0x20ec0498c7c806f 0x322415182af0276 0x173c294903311ba 0x21240b080370aee) (w 0xb340ec806b0046 0x219c002850701ba 0x215c1c98001007e 0x8e00388410156)) (q (w 0x1fc3ce80f90011 0x6440cb815704ae 0x62406a81d91262 0x91c02b8a12806f) (w 0x1ee43d78735002e 0x87c01b852913fa 0x265413f824b054a 0x3bec2bb85830f3e))))) (q (q (q (q (w 0x21241c980050d86 0x12c43438e9b1336 0x215c03688650152 0x2144011885d0156) (w 0x4420803f10ce 0x5c81d882e802f 0x2144011885d0152 0x2174258800d0002)) (q (w 0x2a434388510046 0x215c000803f10ce 0x12006c8410156 0x8bc21a4017805a) (w 0xa243be85830f26 0x2ea41e886c10d86 0x19400d82dc8047 0xb60938cb9061e))) (q (q (w 0xe2c1e8882b0045 0xbdc41d82af005a 0x42011c049017a 0x3a6c01181850226) (w 0x64162814307e6 0x217425881d90212 0x1a1c00682d1002e 0x2ac42b803f10ce)) (q (w 0x405480051082 0x4600380b0801b 0x1f0c00a82a503d9 0xbc10940158726) (w 0x22a00bc0070312 0x425403d84090432 0x94412a809118d2 0x1d3c41d84ad002e)))) (q (q (q (w 0x1c0e9855f01c6 0x44433801500aa 0x141e083930646 0x214407a812309ca) (w 0xf2008c001001a 0x157c00ac2090cea 0x5e00381eb05a6 0x340008df510a1)) (q (w 0x197430882068033 0x2dc418080bb0dc6 0x220422c888d087a 0x18043858709044a) (w 0x17c07a81b7141a 0x308431c827a8047 0x12b415f8f3d2066 0x16142c180231076))) (q (q (w 0x2a42d780190aee 0x5c42480cf10ce 0x215c0ef810d10ca 0x3442880050022) (w 0x66003800109ca 0x103422c806f1b11 0x2214385865b096e 0x3d40db8a0d1156)) (q (w 0x8e02f80a90002 0x63c31d827b18d1 0x77c25682bf0d4a 0x328c48f402d800e) (w 0x160c44984590dae 0x8c385870f0b0a 0xe5c016883b141a 0x219400c838b0732)))))) (q (q (q (q (q (w 0x5c086884900be 0x3442880f509ca 0x33c43386870002 0x1400888570152) (w 0x214467c80a88023 0x34000801110ba 0x1c01380e08023 0x1df46408d86802f)) (q (w 0x27b44c283cd0b0a 0xd443438001171e 0x19c770860a8033 0xadc04885ef18fa) (w 0xedc09384ad03ba 0x80c1bf4023800e 0x9e1c787410eaa 0xb675f89892029))) (q (q (w 0x44548807004d 0x405c02540278152 0x126c1f780711d92 0x1be401385851c26) (w 0x2d941c7802d1da6 0x2124011883b055e 0x4dc14c803504fe 0x2f4091800109ca)) (q (w 0x44002806910ae 0x8e006805f0152 0x5fc41d84ad0555 0xf419d8189076e) (w 0x49c42481d30abe 0x3bc2013c06910ae 0xfdc44086d71ea2 0x1d54385870f0406)))) (q (q (q (w 0x17c4548807009a 0x3bc026402f8e56 0xfbc512870b0256 0x1d040178e130c1e) (w 0xd4400c8395071e 0x219c3438eef004e 0x4054805f0046 0x215c05e82f7001a)) (q (w 0x66008800500d2 0x1c4c4cc8dfb0e81 0x2e3c41a88310682 0x34b4343802910f2) (w 0xfec5268a648047 0x12c407980ef0dbe 0x16147d78a5a804f 0xe3c76980271bd6))) (q (q (w 0x1a1c77784b1072a 0x9e05480011a5a 0x3a6c2e787a90f61 0x160c28584ad00be) (w 0x8c41d85770b0a 0x3bbc0e9802716ca 0x34b42588687001e 0x215c05e801910ba)) (q (w 0x34091801100d2 0x139405480050b5e 0x168c14640018002 0x7e42338ddf088a) (w 0x694420400598ce 0x3e0008868801b 0x19641138c750611 0x87c05140118002))))) (q (q (q (q (w 0x74404f40198722 0x53a011c2d301c6 0x6741184027800e 0x215c08281a3041a) (w 0x1cc6ab82b88053 0x22017c1cf04ea 0x504031806104de 0x1840838016806b)) (q (w 0x9a201bc14100c6 0x1c09d819f0076 0x2cc6e0864c8077 0x3747b1808d08ca) (w 0x2d201ec4ab0cf2 0x57c270900d08ca 0xf400484bf04e6 0xf625580dd1ee6))) (q (q (w 0x24806815f04e5 0xf42348f63016a 0x19e452e84450956 0x40201ecf730c6e) (w 0x6aa01fc2bd0956 0x32ac28f82730fd2 0xfc20484450b46 0x3dcc06e803d1e52)) (q (w 0x1294043403d800e 0xea01ec03d087e 0x19e406e803d006a 0x1dc01540358c6e) (w 0x1a5c589402b8802 0x425201fc4450b46 0x12942d580931502 0xd4031802b007e)))) (q (q (q (w 0xae31b867901ba 0x37401e80370075 0x2d201ac6370cf2 0xfc25585ef009e) (w 0x32c68f8f290cf2 0xac01a801b0042 0x32479480888037 0x52010c1c90676)) (q (w 0x2644294015800e 0x15a45da8a871f12 0x2401080150a52 0x7340718f73018a) (w 0x260e482af093a 0x6240108dc10341 0x111400a84010102 0x862e380e3176a))) (q (q (w 0x2684543821d10a9 0xabc24e805d012a 0x45a015c6790392 0x288c794877f02da) (w 0x14a400a833b0192 0x2401085ab0056 0x3a443286790c6e 0x217c02e849d055e)) (q (w 0x33c441d886110a2 0x2642081f1039a 0x219441d81d50035 0x15041a8807d150a) (w 0x2184428884910be 0x4002886719e2 0x3400780091082 0x16400b4009801e)))))))) (q (q (q (q (w 0x5f40d94015800e 0x6a414780fd0136 0x3ec09085ab1e52 0x540018025124e) (w 0x1c03580e31bde 0x53c272850d0646 0x218400381230782 0x338a001c00f0012)) (q (w 0x29ac00e87130fbe 0xb400c8cd3159a 0x2144433884901ea 0x1c0a7805f10c6) (w 0xc277800510c2 0xe0048123001e 0x257c3aa821d0025 0x3cc59b879f1aee))) (q (q (w 0x1e481680eb01de 0x21942ed84110a2e 0x17c4318acd024e 0x249a000c0070002) (w 0x38c2e3813b1a0e 0x1c1dd81271dc2 0x30042bb871c800b 0x212460985410cda)) (q (w 0x3b840028a5d014e 0x143443380010c6e 0x2f433e81270246 0x53c27283bb047e) (w 0x240018861000e 0xe0198001801e 0x6ec4428e451af5 0x62c72e88490cd6)))) (q (w 0xebc01186790c6e 0x43442b80f510ca 0x17c01384e510a2 0x4007800310c2) (w 0x217400780010052 0x3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835092),(3,229),(5,64078824386731824545734664),(6,17114259480),(7,254),(8,886458764417715372966105587767),(15,15100510272),(23,1148537762284183688),(24,1531277205459083332),(28,12952715318),(32,140200686051463),(45,140202833780893),(52,15101075639),(66,140202833780889),(84,100),(85,1581209),(86,140202632118429),(94,12281454625),(95,1148541614803321047),(100,12684992669),(106,10537345173),(115,103366039601189),(125,101166680875141),(130,12953526455),(134,117654656835609),(140,846764701413171340),(146,14363033724),(147,1499315),(167,125350835830809),(176,15101280465),(186,77077322999152658212913215),(187,631417430230185317779714351159),(194,84122438606985),(196,12685000861),(205,9408852905719221198999),(209,140200686051478),(210,17114259609),(214,1013431974902612113),(247,14429692051),(253,17114833111),(262,140202632290487),(267,1040449725517127830),(272,17114521772),(303,77077323035182554743505041),(305,68627683438511852894578252223651176470),(361,12953559197),(362,9408839364680615092369),(368,990895282853224595),(377,1148538312040022161),(381,1148541614467506329),(491,162732083281937),(559,1711436583985127484),(778,56630687752217),(905,3547417),(922,3547433),(935,292768062317445137),(948,222657145061452),(961,3547457),(970,3481929),(971,140202833535133),(993,85772108046369),(997,140203236532407),(1032,3394583760616229994504),(1093,3383639),(1094,3383607),(1097,3416445),(1104,1950106471098482713),(1105,140203706269907),(1148,3416405),(1195,3514709),(1199,3383655),(1278,1531279404817883218),(1279,37783433323425292444385340),(1298,15385147566807593812028),(1299,37782916814591228576940092),(1302,15385147558010427047996),(1368,186922815889437),(1386,123709488275616),(1407,9408708773487305965734),(1417,140204511650014),(1440,1148541614467752086),(1468,140200686092304),(1500,14429642884),(1503,140203706294465),(1513,140204511576166),(1517,18790744089),(1546,140204712927447),(1580,1148541614736203933),(1588,936844940499099788),(1591,12987985061900917964832),(1635,77076142299432357417246854),(1639,1540353673946374166),(1660,454911396824932377),(1661,3579082718850914066440),(1666,140203706294462),(1685,8302034752697594519705),(1686,8322211925),(1688,123709957972125),(1721,1441256895997812796),(1761,1441220604597608465),(1764,140203236532443),(1788,1148541614467260561),(1812,1477234009930588228),(1833,463926293131092053),(1860,436895897662758937),(1913,140202162528413),(1988,17114587340),(2034,180326417072145),(2041,14906410399175895416861),(2100,4612140935321771155488),(2103,7708187255893969360899243682308125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x2fc56a855b0335 0x217404288408007 0xa002c001001e 0x217c001cb410a02) (w 0xe2c44682628013 0x4ac682866b0e12 0x1f0c33c86371626 0x167407a812310ca)) (q (w 0x214402f861500b6 0x3c002885d0012 0x1c30540098002 0x24000800f0f96) (w 0x214408688648013 0x18dc5df88568027 0x3c42e80030026 0xe00480050002))) (q (q (w 0x24001806910ad 0x53c43040018002 0x13140004003800e 0x46423482e0800b) (w 0x4e02e8cfa8013 0x3541798185005d 0x20ec0e48012802b 0x7bc4338539002a)) (q (w 0x218c1f9885703f6 0x1c000800f1082 0x1a2425989fe8027 0x1f5c7f98c6f0ed2) (w 0x41a4516877b0f22 0x7040fd886706a2 0x215c00988490a76 0x3c43183f310a2)))) (q (q (q (w 0xc42f80070002 0x31a40c4401390c2 0x3e24255807b0012 0x260ea801505aa) (w 0x56000906f1a59 0x2442081c71141 0x3f9441d80151092 0x1e543eb88271c52)) (q (w 0x1ed447c89570f06 0xfcc00980310f72 0x2184431885710a2 0x4e0038001001e) (w 0x3c00980030019 0x6945ed8840801b 0x3401887b90e26 0xfcc42b8013017a))) (q (q (w 0x4007886110c6 0x5842ea400d800e 0x4e28281e51a56 0x2ee445182170c15) (w 0x34c422280fb0c7a 0x4c1918c590442 0x1c007800d0b2a 0x5660a88668027)) (q (w 0x183c342801117a5 0x224c512845f0d46 0x1de43bd888d12be 0x46003800110c6) (w 0x21043e1805f0015 0x446e1883b1bf2 0x4c42483510a8e 0x218c1f9885710a2))))) (q (q (q (q (w 0x3c00680150b2a 0x460038001000a 0x210402f87970015 0x5400880bd05f6) (w 0x3c006886310ae 0xf5a008c007000a 0x2c4c39a866f01ce 0x394c4fe88650f72)) (q (w 0x5dc064883b0a52 0x3542ce80ad0012 0x12c4431885703ca 0x3c428801110be) (w 0x260038001001a 0x1d3c2ce825f1075 0x24420817501ea 0x4442f800d10ae))) (q (q (w 0x1e5c002800f10a2 0x1b2a004c00f001a 0x18dc0b086531ae6 0x21943bd86791b92) (w 0x394c51686850c1a 0xd442a389ff144e 0x49425880091092 0x215c1f9801110be)) (q (w 0x4006800f10c6 0xf04003c007000a 0x3605580068013 0x461d781ad1075) (w 0x2de2006c00d1081 0x14e440882d3093a 0x3a2469684b11092 0x218400183f300be)))) (q (q (q (w 0x1c007800d0152 0x3bcc00740038002 0x6dc0084013800e 0x165400988490016) (w 0x3402f8003003e 0x1400380a9001e 0x33e442f40038012 0x400680a90006)) (q (w 0xea40208cc68007 0x2144082812715fe 0xb4c0018007001e 0xe40034005800e) (w 0x333c10640098006 0x2455887af1116 0x212442881a301d6 0x1c000800f000a))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h15 h20 h28 h36 h44 h58 h59 h64 h79 h116 h120 h122 h124 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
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
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2755541 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3816,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u20 Z898 20),Z1756,(R u116 Z2626 116)⟩,⟨Z291,(R u21 Z1130 21),(R u101 Z1986 101),(R u121 Z3040 121)⟩,⟨(R u79 Z539 79),(R (R Z1364 u28 28) u59 59),Z2250,Z3401⟩,⟨Z710,Z1548,Z2390,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z942 20),Z1810,(R u120 Z2795 120)⟩,⟨Z373,Z1180,(R u120 Z2045 120),(R (R Z3180 u58 58) u64 64)⟩,⟨Z562,(R (R Z1444 u84 84) u124 124),(R u101 Z2316 101),Z3473⟩,⟨(R u79 Z763 79),(R u79 Z1582 79),(R u79 Z2421 79),Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3937 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u20 Z995 20),(R u101 Z1891 101),(R u120 Z2842 120)⟩,⟨(R u65 Z446 65),Z1235,(R u121 Z2102 121),(R (R Z3233 u59 59) u64 64)⟩,⟨Z611,Z1504,Z2345,Z3521⟩,⟨Z793,Z1606,(R (R Z2461 u44 44) u64 64),Z3721⟩⟩,⟨⟨⟨Z172,(R (R Z4138 u60 60) u124 124),Z172,Z172⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z503,(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2168 u122 122),Z3326⟩,⟨(R u79 Z657 79),Z1529,Z2369,Z3575⟩,⟨Z814,(R Z1654 u128 128),Z2541,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3823,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z903,(R (R Z1761 u97 97) u100 100),(R u120 (R u116 Z2674 116) 120)⟩,⟨Z300,(R u21 Z1142 21),(R u101 Z1996 101),(R u57 Z3111 57)⟩,⟨(R u79 Z544 79),Z1375,(R (R Z2270 u100 100) u124 124),Z3432⟩,⟨Z716,Z1552,(R Z2406 u15 15),Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z946 20),(R (R Z1814 u97 97) u100 100),Z2799⟩,⟨Z379,(R u20 Z1193 20),Z2052,Z3192⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u21 Z1452 21),Z2329,Z3500⟩,⟨(R u79 Z771 79),Z1586,(R u79 Z2427 79),Z3689⟩⟩,⟨⟨⟨Z141,(R (R Z3958 u60 60) u124 124),Z141,Z141⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1906 37),(R Z2858 u117 117)⟩,⟨Z488,(R u57 Z1248 57),(R (R Z2138 u44 44) u58 58),(R Z3258 u128 128)⟩,⟨Z616,Z1512,Z2349,Z3528⟩,⟨Z797,(R Z1627 u28 28),Z2472,Z3742⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4166 u60 60) u124 124),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u121 Z2938 121)⟩,⟨Z507,Z1328,Z2188,Z3333⟩,⟨(R Z692 u10 10),Z1536,Z2373,Z3589⟩,⟨Z818,(R Z1658 u128 128),(R (R Z2567 u52 52) u58 58),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,Z928,(R u36 Z1773 36),Z2771⟩,⟨(R u79 Z334 79),(R u85 Z1157 85),(R u101 Z2000 101),(R u121 Z3132 121)⟩,⟨Z548,Z1391,Z2276,Z3437⟩,⟨Z720,Z1558,(R u79 Z2412 79),Z3653⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,Z979,(R u36 Z1825 36),Z2824⟩,⟨Z403,(R Z1206 u56 56),(R u57 Z2067 57),(R (R Z3205 u122 122) u128 128)⟩,⟨Z597,Z1470,Z2335,Z3508⟩,⟨(R u79 Z775 79),(R u79 Z1591 79),Z2437,Z3708⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),(R (R Z4062 u60 60) u124 124),(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u120 (R u116 Z2898 116) 120)⟩,⟨Z495,(R u121 Z1271 121),(R (R (R Z2143 u10 10) u44 44) u58 58),(R Z3262 u128 128)⟩,⟨(R (R Z642 u5 5) u15 15),Z1516,Z2358,Z3563⟩,⟨(R u79 Z806 79),(R (R Z1631 u28 28) u64 64),(R Z2484 u128 128),Z3756⟩⟩,⟨⟨Z262,(R u85 Z1107 85),(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨Z520,(R Z1338 u122 122),(R (R Z2195 u44 44) u59 59),Z3338⟩,⟨Z698,Z1540,Z2377,Z3608⟩,⟨Z822,(R u36 Z1725 36),(R u116 Z2583 116),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z932 u81 81) u84 84),Z1785,(R u120 Z2791 120)⟩,⟨(R u79 Z344 79),(R u85 Z1168 85),(R u36 Z2022 36),(R u121 Z3144 121)⟩,⟨(R u79 Z555 79),Z1423,Z2299,Z3449⟩,⟨(R u79 Z754 79),Z1571,Z2416,Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z983 u81 81) u84 84),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2838 120)⟩,⟨(R Z429 u10 10),Z1222,(R u57 Z2080 57),(R (R Z3210 u122 122) u128 128)⟩,⟨Z604,Z1496,Z2341,Z3514⟩,⟨Z789,Z1597,(R Z2457 u44 44),Z3715⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4078,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1076,Z1931,(R u57 Z2925 57)⟩,⟨Z499,(R Z1282 u81 81),Z2161,Z3319⟩,⟨(R u79 Z648 79),Z1520,Z2365,Z3569⟩,⟨(R u79 Z810 79),Z1637,Z2488,Z3760⟩⟩,⟨⟨Z287,(R u85 Z1111 85),(R u37 Z1969 37),(R u121 Z3036 121)⟩,⟨Z532,Z1352,Z2219,Z3388⟩,⟨Z705,Z1544,Z2383,Z3614⟩,⟨(R u20 Z894 20),Z1729,(R (R Z2615 u52 52) u59 59),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z899 20),Z1757,(R u116 Z2630 116)⟩,⟨Z293,(R u21 Z1131 21),(R u101 Z1987 101),(R u121 Z3041 121)⟩,⟨Z541,(R (R Z1365 u28 28) u59 59),Z2253,Z3424⟩,⟨Z713,Z1549,Z2394,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z943 20),Z1811,Z2796⟩,⟨Z374,Z1182,Z2046,(R (R Z3181 u58 58) u64 64)⟩,⟨Z565,(R (R Z1445 u84 84) u124 124),(R u101 Z2317 101),Z3488⟩,⟨(R u79 Z764 79),Z1583,(R u79 Z2424 79),Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1895 101),Z2850⟩,⟨(R u65 Z450 65),(R u57 Z1239 57),(R u121 Z2106 121),(R (R Z3234 u59 59) u64 64)⟩,⟨Z612,Z1506,Z2346,Z3522⟩,⟨Z794,Z1608,Z2462,Z3722⟩⟩,⟨⟨⟨Z178,(R (R Z4145 u60 60) u124 124),Z178,Z178⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨Z504,(R (R Z1313 u10 10) u58 58),(R Z2169 u122 122),Z3327⟩,⟨(R u79 Z660 79),Z1530,Z2370,Z3577⟩,⟨Z815,(R Z1655 u128 128),(R (R Z2562 u52 52) u58 58),Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,(R Z908 u17 17),Z1765,(R (R u116 (R (R Z2697 u84 84) u100 100) 116) u124 124)⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1143 21),(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨(R u79 Z545 79),Z1388,(R (R Z2273 u100 100) u124 124),Z3433⟩,⟨Z717,Z1553,(R Z2408 u15 15),Z3644⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,Z954,(R (R Z1815 u97 97) u100 100),(R Z2804 u117 117)⟩,⟨Z400,(R u20 Z1194 20),(R u120 Z2053 120),Z3193⟩,⟨(R (R Z590 u28 28) u44 44),(R u21 Z1455 21),Z2330,Z3501⟩,⟨(R u79 Z772 79),(R u79 Z1587 79),(R u79 Z2428 79),Z3691⟩⟩,⟨⟨⟨Z146,Z4039,Z146,Z146⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u120 (R u116 Z2886 116) 120)⟩,⟨Z489,(R u57 Z1251 57),(R (R (R Z2140 u10 10) u44 44) u58 58),(R Z3259 u128 128)⟩,⟨Z617,Z1513,Z2353,Z3545⟩,⟨(R Z798 u15 15),(R (R Z1628 u28 28) u64 64),Z2474,Z3746⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨Z512,Z1331,(R (R Z2191 u44 44) u59 59),Z3334⟩,⟨(R Z694 u10 10),Z1537,Z2374,Z3591⟩,⟨Z819,Z1712,(R u116 Z2570 116),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,Z929,(R u36 Z1774 36),(R (R Z2776 u53 53) u56 56)⟩,⟨(R u79 Z335 79),(R u85 Z1159 85),Z2009,(R u121 Z3137 121)⟩,⟨(R u79 Z550 79),Z1392,(R u37 Z2278 37),Z3439⟩,⟨Z721,Z1560,Z2413,Z3654⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,Z980,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z2829 u53 53) u56 56)⟩,⟨Z404,Z1216,(R u57 Z2070 57),(R (R Z3206 u122 122) u128 128)⟩,⟨Z599,(R u85 Z1475 85),Z2336,Z3509⟩,⟨(R u79 Z776 79),Z1592,Z2439,Z3710⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4064,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 Z1062 85),(R u37 Z1911 37),(R (R u120 Z2909 120) u128 128)⟩,⟨Z496,(R u121 Z1274 121),Z2152,Z3263⟩,⟨(R (R Z644 u5 5) u15 15),Z1517,Z2359,Z3564⟩,⟨(R u79 Z807 79),(R (R Z1632 u28 28) u64 64),(R Z2485 u128 128),Z3757⟩⟩,⟨⟨(R Z271 u5 5),(R u85 Z1108 85),(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨Z521,(R Z1339 u122 122),Z2202,Z3339⟩,⟨Z700,Z1541,Z2379,Z3610⟩,⟨Z823,(R u36 Z1726 36),Z2586,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z933 u81 81) u84 84),(R Z1791 u33 33),(R u120 Z2792 120)⟩,⟨(R u79 Z346 79),(R u85 Z1169 85),(R u36 Z2024 36),(R Z3155 u117 117)⟩,⟨(R u79 Z556 79),Z1426,(R u101 Z2304 101),Z3452⟩,⟨(R u79 Z756 79),(R Z1574 u15 15),(R u79 Z2417 79),Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3915 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z985 u81 81) u84 84),(R u37 Z1875 37),(R u120 Z2839 120)⟩,⟨(R u65 Z434 65),(R u120 Z1223 120),(R u121 Z2093 121),Z3211⟩,⟨Z605,Z1500,Z2342,Z3515⟩,⟨Z790,(R u79 Z1598 79),(R (R Z2458 u44 44) u64 64),Z3716⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4114,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨Z500,Z1288,(R Z2164 u122 122),Z3321⟩,⟨Z650,Z1521,Z2366,Z3570⟩,⟨(R u79 Z811 79),Z1643,(R u57 Z2490 57),Z3762⟩⟩,⟨⟨Z288,(R u85 Z1112 85),(R u37 Z1970 37),(R u121 Z3037 121)⟩,⟨(R Z533 u15 15),Z1353,Z2220,Z3394⟩,⟨Z706,Z1545,Z2385,Z3615⟩,⟨(R u20 Z895 20),Z1732,(R (R Z2616 u52 52) u59 59),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,Z1758,Z2639⟩,⟨(R Z294 u69 69),(R u21 Z1133 21),(R u101 Z1988 101),Z3105⟩,⟨Z542,(R (R Z1366 u28 28) u59 59),Z2256,Z3428⟩,⟨Z714,Z1550,Z2399,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z944 20),(R (R Z1812 u97 97) u100 100),Z2797⟩,⟨Z377,(R u20 Z1187 20),(R u120 Z2047 120),(R Z3183 u58 58)⟩,⟨(R (R Z586 u10 10) u28 28),(R (R Z1446 u84 84) u124 124),(R u101 Z2320 101),Z3491⟩,⟨(R u79 Z765 79),Z1584,Z2425,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2851⟩,⟨Z455,(R u57 Z1242 57),Z2117,(R (R Z3236 u59 59) u64 64)⟩,⟨Z613,Z1507,Z2347,Z3524⟩,⟨Z795,Z1609,Z2463,Z3724⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4151 u60 60) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨Z505,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2170,Z3328⟩,⟨(R Z669 u69 69),Z1532,Z2371,Z3578⟩,⟨Z816,(R Z1656 u128 128),(R (R Z2563 u52 52) u58 58),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,(R u36 Z1770 36),Z2753⟩,⟨(R u79 Z331 79),(R u21 Z1144 21),(R u101 Z1998 101),(R u57 Z3117 57)⟩,⟨Z546,Z1389,(R (R Z2274 u100 100) u124 124),Z3434⟩,⟨Z718,Z1554,Z2409,Z3645⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,Z956,(R u36 Z1819 36),Z2806⟩,⟨Z401,Z1196,(R u120 Z2057 120),Z3194⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R u21 Z1456 21),Z2332,Z3505⟩,⟨(R u79 Z773 79),Z1588,Z2429,Z3694⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4047 u60 60) u124 124),(R u20 Z149 20),(R u20 Z149 20)⟩,(R u21 Z1046 21),(R u37 Z1908 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨Z491,(R u121 Z1265 121),(R (R (R Z2141 u10 10) u44 44) u58 58),(R Z3260 u128 128)⟩,⟨Z618,Z1514,Z2354,Z3550⟩,⟨(R u79 Z804 79),(R (R Z1629 u28 28) u64 64),(R Z2482 u128 128),Z3752⟩⟩,⟨⟨Z247,(R u85 Z1105 85),Z1957,(R u121 Z2940 121)⟩,⟨Z515,(R Z1336 u122 122),(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨Z695,Z1538,Z2375,Z3596⟩,⟨Z820,(R u36 Z1723 36),(R u116 Z2571 116),Z3782⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3854,(R Z61 u10 10),(R Z61 u10 10)⟩,(R (R Z930 u81 81) u84 84),(R u36 Z1775 36),(R (R Z2777 u53 53) u56 56)⟩,⟨Z336,(R u85 Z1166 85),Z2011,(R u121 Z3138 121)⟩,⟨(R u79 Z551 79),Z1393,(R u37 Z2285 37),Z3445⟩,⟨Z722,Z1562,Z2414,Z3656⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,Z981,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2830 u53 53) u56 56)⟩,⟨Z405,(R u120 Z1217 120),(R u57 Z2074 57),(R (R Z3207 u122 122) u128 128)⟩,⟨Z600,(R u85 Z1481 85),Z2339,Z3510⟩,⟨Z777,(R u79 Z1595 79),Z2444,Z3712⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4070,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1066 85),(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨Z497,(R u121 Z1277 121),Z2156,Z3317⟩,⟨(R u79 Z645 79),Z1518,Z2361,Z3566⟩,⟨(R u79 Z808 79),Z1633,(R Z2486 u128 128),Z3758⟩⟩,⟨⟨Z284,(R u85 Z1109 85),(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨Z522,(R Z1340 u122 122),Z2217,Z3341⟩,⟨Z702,Z1542,Z2380,Z3612⟩,⟨Z829,(R u36 Z1727 36),(R Z2592 u122 122),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,Z936,Z1808,(R u120 Z2793 120)⟩,⟨(R Z349 u69 69),(R u85 Z1170 85),(R u36 Z2029 36),Z3158⟩,⟨(R u79 Z557 79),Z1432,(R u101 Z2310 101),Z3458⟩,⟨(R u79 Z757 79),(R Z1579 u15 15),(R u79 Z2418 79),Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3918,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z990 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2840 120)⟩,⟨(R u65 Z437 65),(R u120 Z1224 120),(R u121 Z2096 121),Z3231⟩,⟨Z607,Z1501,Z2343,Z3517⟩,⟨Z791,(R u79 Z1599 79),(R Z2459 u64 64),Z3718⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R (R Z4121 u60 60) u124 124),(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u21 Z1078 21),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨Z501,(R (R Z1310 u28 28) u58 58),(R Z2166 u122 122),Z3322⟩,⟨Z651,Z1525,Z2367,Z3572⟩,⟨(R u79 Z812 79),Z1644,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3763⟩⟩,⟨⟨Z289,Z1128,(R u37 Z1972 37),(R u121 Z3038 121)⟩,⟨(R Z534 u15 15),Z1358,Z2221,Z3395⟩,⟨Z707,Z1546,Z2387,Z3616⟩,⟨(R u20 Z896 20),(R Z1737 u33 33),(R (R Z2618 u52 52) u59 59),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,Z902,(R (R Z1760 u97 97) u100 100),Z2646⟩,⟨(R Z298 u69 69),(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z3106 57)⟩,⟨(R u79 Z543 79),(R Z1367 u59 59),Z2262,Z3430⟩,⟨Z715,Z1551,(R Z2404 u15 15),Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z945 20),(R (R Z1813 u97 97) u100 100),Z2798⟩,⟨Z378,(R u20 Z1188 20),(R u120 Z2051 120),(R (R Z3184 u58 58) u64 64)⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),(R u21 Z1449 21),Z2325,Z3495⟩,⟨(R u79 Z766 79),(R u79 Z1585 79),(R u79 Z2426 79),Z3672⟩⟩,⟨⟨⟨Z139,Z3952,Z139,Z139⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),Z1905,Z2852⟩,⟨Z486,(R u57 Z1245 57),Z2122,(R Z3237 u59 59)⟩,⟨Z614,Z1511,Z2348,Z3525⟩,⟨Z796,Z1620,Z2465,Z3739⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4165 u60 60) u124 124),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1102,(R u101 Z1939 101),(R u121 Z2937 121)⟩,⟨Z506,Z1325,Z2185,Z3331⟩,⟨Z671,Z1533,Z2372,Z3579⟩,⟨Z817,(R Z1657 u128 128),(R (R Z2565 u52 52) u58 58),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,(R u36 Z1771 36),Z2770⟩,⟨Z332,(R u85 Z1156 85),(R u101 Z1999 101),(R u57 Z3118 57)⟩,⟨Z547,Z1390,(R (R Z2275 u100 100) u124 124),Z3436⟩,⟨Z719,Z1557,Z2411,Z3652⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z962 u17 17),(R u36 Z1822 36),Z2823⟩,⟨Z402,(R u20 Z1199 20),Z2064,Z3204⟩,⟨Z596,(R u21 Z1461 21),Z2333,Z3506⟩,⟨(R u79 Z774 79),(R u79 Z1589 79),Z2435,Z3707⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4050,(R u36 Z150 36),(R u36 Z150 36)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1909 37),(R u120 (R u116 Z2897 116) 120)⟩,⟨Z492,(R u121 Z1268 121),(R (R Z2142 u10 10) u58 58),(R Z3261 u128 128)⟩,⟨(R (R Z640 u5 5) u15 15),Z1515,Z2356,Z3551⟩,⟨(R u79 Z805 79),(R Z1630 u64 64),Z2483,Z3755⟩⟩,⟨⟨Z261,(R u85 Z1106 85),Z1958,(R u121 Z2941 121)⟩,⟨Z516,(R Z1337 u122 122),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨(R Z697 u10 10),Z1539,Z2376,Z3598⟩,⟨Z821,(R u36 Z1724 36),(R u116 Z2580 116),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z931 u81 81) u84 84),Z1782,(R u120 Z2790 120)⟩,⟨(R u79 Z343 79),(R u85 Z1167 85),(R u36 Z2016 36),(R u121 Z3143 121)⟩,⟨Z554,Z1421,(R u37 Z2287 37),Z3447⟩,⟨Z723,Z1566,(R u79 Z2415 79),Z3658⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,Z982,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 Z2837 120)⟩,⟨(R u1 Z417 1),(R u120 Z1218 120),(R u57 Z2076 57),(R Z3209 u122 122)⟩,⟨Z601,(R u85 Z1487 85),Z2340,Z3512⟩,⟨Z788,(R u79 Z1596 79),(R (R Z2456 u44 44) u64 64),Z3713⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),(R (R Z4076 u60 60) u124 124),(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1915 37),(R u57 Z2924 57)⟩,⟨Z498,(R u121 Z1280 121),Z2158,Z3318⟩,⟨(R u79 Z647 79),Z1519,Z2362,Z3568⟩,⟨(R u79 Z809 79),Z1634,(R Z2487 u128 128),Z3759⟩⟩,⟨⟨Z286,(R u85 Z1110 85),(R u37 Z1962 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z528,Z1341,Z2218,Z3378⟩,⟨Z704,Z1543,Z2382,Z3613⟩,⟨Z883,(R u36 Z1728 36),Z2594,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z941 20),Z1809,(R u120 Z2794 120)⟩,⟨Z353,(R u85 Z1171 85),(R Z2035 u56 56),(R (R Z3179 u58 58) u64 64)⟩,⟨Z558,(R (R Z1442 u84 84) u124 124),(R u101 Z2311 101),Z3470⟩,⟨(R u79 Z761 79),Z1580,Z2420,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u20 Z992 20),(R u101 Z1889 101),(R u120 Z2841 120)⟩,⟨(R u65 Z440 65),(R u120 Z1228 120),(R u121 Z2100 121),(R (R Z3232 u59 59) u64 64)⟩,⟨Z610,Z1503,Z2344,Z3519⟩,⟨Z792,Z1601,(R (R Z2460 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R (R Z4130 u60 60) u124 124),(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨Z502,(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2167 u122 122),Z3325⟩,⟨(R u79 Z656 79),Z1527,Z2368,Z3574⟩,⟨(R u79 Z813 79),Z1653,(R u121 Z2516 121),Z3764⟩⟩,⟨⟨Z290,Z1129,(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨(R Z537 u15 15),(R (R Z1363 u28 28) u59 59),Z2222,Z3399⟩,⟨Z709,Z1547,Z2388,Z3617⟩,⟨(R u20 Z897 20),Z1755,(R (R Z2619 u52 52) u59 59),Z3811⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
