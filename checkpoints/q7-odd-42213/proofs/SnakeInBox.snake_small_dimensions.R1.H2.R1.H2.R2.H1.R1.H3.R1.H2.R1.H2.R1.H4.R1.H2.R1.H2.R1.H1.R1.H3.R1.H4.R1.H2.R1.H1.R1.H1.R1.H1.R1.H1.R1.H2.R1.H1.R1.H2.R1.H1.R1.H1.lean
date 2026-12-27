import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2678442 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 4362575917) (lf 16443547829) (lf 141838207991812)) (node (lf 12147925125) (lf 113812943986823) (lf 3424585) (lf 12147925125)) (node (lf 12953329809) (lf 1531270608053633044) (lf 123155906297886) (lf 12953329809)) (node (lf 7449600047) (lf 1585320401457250336) (lf 7449600047) (lf 7449600047))) (node (node (lf 4764803079) (lf 4228309039) (lf 3187075) (lf 4764803079)) (node (lf 14429708439) (lf 1044949476249747652) (lf 3539287) (lf 14429708439)) (node (lf 1026915284316102788) (lf 118211594469526) (lf 117661971955796) (lf 1026915284316102788)) (node (lf 1466419) (lf 9003074085041039229092) (lf 1466419) (lf 1466419))) (node (node (lf 13490004103) (lf 141300197744801) (lf 3522847) (lf 13490004103)) (node (lf 10738647176) (lf 14832738501) (lf 3424615) (lf 10738647176)) (node (lf 1035923583082487942) (lf 6510321749) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1098981675319574692) (lf 15638241449) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 10134659219) (lf 125908377215173) (lf 3359031) (lf 10134659219)) (node (lf 8191075032088930599054) (lf 123709085556937) (lf 3375485) (lf 8191075032088930599054)) (node (lf 163831125229612) (lf 6376087639) (lf 163831125229612) (lf 163831125229612)) (node (lf 855784546461073558) (lf 811059) (lf 855784546461073558) (lf 855784546461073558)))) (node (node (node (lf 9798992004) (lf 499757) (lf 1999080) (lf 9798992004)) (node (lf 1237015) (lf 118211393151111) (lf 3342667) (lf 1237015)) (node (lf 29140078370853) (lf 1098999269653364932) (lf 1376296) (lf 29140078370853)) (node (lf 16040452263) (lf 141302345474209) (lf 16040452263) (lf 16040452263))) (node (node (lf 10134560903) (lf 106115691372719) (lf 3293443) (lf 10134560903)) (node (lf 118209782145171) (lf 1044949476249731208) (lf 3375457) (lf 118209782145171)) (node (lf 30239321546759) (lf 12765570287955625000986) (lf 126458870415456) (lf 30239321546759)) (node (lf 12282405043) (lf 1612349146651181094) (lf 12282405043) (lf 12282405043))) (node (node (lf 11342585993) (lf 869299194305052832) (lf 3457321) (lf 11342585993)) (node (lf 102265185853586) (lf 7449862223) (lf 3309933) (lf 102265185853586)) (node (lf 1333091880732508196) (lf 761933) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1098981675319459988) (lf 1941613) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 14161207443) (lf 125908377182341) (lf 3506487) (lf 14161207443)) (node (lf 4362346527) (lf 5839167571) (lf 3506557) (lf 4362346527)) (node (lf 12483674284) (lf 123710025195735) (lf 12483674284) (lf 12483674284)) (node (lf 16845873339) (lf 2007251) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 4630683653) (lf 1564735) (lf 25502122044) (lf 4630683653)) (node (lf 47832447049751) (lf 1035945575865442438) (lf 3473749) (lf 47832447049751)) (node (lf 55528894341157) (lf 1098999269653250196) (lf 1490998) (lf 55528894341157)) (node (lf 35737416622121) (lf 194620404039779) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13355835527) (lf 105015642808479) (lf 3449251) (lf 13355835527)) (node (lf 118209782145159) (lf 1794255) (lf 3539297) (lf 118209782145159)) (node (lf 100617059377319) (lf 16846151899) (lf 100617059377319) (lf 100617059377319)) (node (lf 1482805) (lf 1071984270166999206) (lf 1482805) (lf 1482805))) (node (node (lf 3020038157) (lf 46734412161093) (lf 3309867) (lf 3020038157)) (node (lf 4093861909) (lf 16040714439) (lf 3482023) (lf 4093861909)) (node (lf 128104447402121) (lf 123160135155916) (lf 128104447402121) (lf 128104447402121)) (node (lf 1396149973036711958) (lf 15906668716) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 3556941843) (lf 1630279) (lf 3440961) (lf 3556941843)) (node (lf 4362346513) (lf 6107586579) (lf 3408255) (lf 4362346513)) (node (lf 12684992677) (lf 122609976598687) (lf 12684992677) (lf 12684992677)) (node (lf 1548349) (lf 1859795) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11074117765) (lf 4362592311) (lf 25636356158) (lf 11074117765)) (node (lf 12282159251) (lf 1477224663142137864) (lf 3408215) (lf 12282159251)) (node (lf 99517413499013) (lf 1540278906820018198) (lf 125357211287616) (lf 99517413499013)) (node (lf 106114751783057) (lf 1603340847750594596) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 1122313) (lf 1441187619047702576) (lf 3277079) (lf 1122313)) (node (lf 87970997764232) (lf 7315628109) (lf 3424613) (lf 87970997764232)) (node (lf 127005875314855) (lf 1810525) (lf 127005875314855) (lf 127005875314855)) (node (lf 11363464594523139899412) (lf 128108608659657) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 927837190414786694) (lf 55531042086981) (lf 3424565) (lf 927837190414786694)) (node (lf 86441664369572614550798358) (lf 53331750395977) (lf 3252619) (lf 86441664369572614550798358)) (node (lf 1044928033423917192) (lf 6510338135) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 104465887019174) (lf 1648378493358686254) (lf 104465887019174) (lf 104465887019174))) (node (node (lf 46732801122309) (lf 56630687883271) (lf 3227973) (lf 46732801122309)) (node (lf 10805829777) (lf 14698602707) (lf 86871082516496) (lf 10805829777)) (node (lf 8707709976289488437388) (lf 53332689952801) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 499771) (lf 2007269) (lf 499771) (lf 499771))))) (node (node (node (node (lf 1106053) (lf 532541) (lf 16443416757) (lf 1106053)) (node (lf 14295408773) (lf 127008023060679) (lf 3195211) (lf 14295408773)) (node (lf 15100813457) (lf 12544200348022960848916) (lf 126454441230366) (lf 15100813457)) (node (lf 11879702695) (lf 1585320401323032608) (lf 11879702695) (lf 11879702695))) (node (node (lf 2617434119) (lf 4228309023) (lf 3227907) (lf 2617434119)) (node (lf 12282159239) (lf 936859236700815496) (lf 3391835) (lf 12282159239)) (node (lf 1026919682631049348) (lf 122060220711062) (lf 126458065109076) (lf 1026919682631049348)) (node (lf 3691421747) (lf 9003056068993060733092) (lf 3691421747) (lf 3691421747))) (node (node (lf 9731907717) (lf 106115557105825) (lf 3375401) (lf 9731907717)) (node (lf 10738630792) (lf 15906480325) (lf 3457383) (lf 10738630792)) (node (lf 1035927981531652230) (lf 794717) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1098981675319574676) (lf 128108474212521) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 10403094675) (lf 117111478853765) (lf 3408183) (lf 10403094675)) (node (lf 8191210140627843072142) (lf 123709085524113) (lf 3391869) (lf 8191210140627843072142)) (node (lf 1433773) (lf 6376087583) (lf 1433773) (lf 1433773)) (node (lf 4228358203) (lf 679987) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1409359877) (lf 106115557187765) (lf 2097384) (lf 1409359877)) (node (lf 30238650327059) (lf 127008023044231) (lf 3375445) (lf 30238650327059)) (node (lf 55528357437477) (lf 990909030104334484) (lf 1474612) (lf 55528357437477)) (node (lf 16040583343) (lf 1153045214564843680) (lf 16040583343) (lf 16040583343))) (node (node (lf 11208302727) (lf 106115691372703) (lf 3326211) (lf 11208302727)) (node (lf 100615985488007) (lf 181425459019852) (lf 3408225) (lf 100615985488007)) (node (lf 56628540153895) (lf 14967087323) (lf 1835104) (lf 56628540153895)) (node (lf 12550840499) (lf 1612345298024710182) (lf 12550840499) (lf 12550840499))) (node (node (lf 13490069641) (lf 1153027620231151792) (lf 3522857) (lf 13490069641)) (node (lf 119857371898002) (lf 14966989007) (lf 3211631) (lf 119857371898002)) (node (lf 1333088032240467976) (lf 123709890978005) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1499191) (lf 7315693645) (lf 1499191) (lf 1499191))) (node (node (lf 14161240211) (lf 954875284611965060) (lf 3522871) (lf 14161240211)) (node (lf 6509830175) (lf 6107603027) (lf 3539325) (lf 6509830175)) (node (lf 4094042157) (lf 123710025162959) (lf 4094042157) (lf 4094042157)) (node (lf 12819325083) (lf 2007219) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 10000343173) (lf 35738356244511) (lf 208914457788476) (lf 10000343173)) (node (lf 47832446984199) (lf 1646665) (lf 3490133) (lf 47832446984199)) (node (lf 125905692598437) (lf 1761367) (lf 109964048269376) (lf 125905692598437)) (node (lf 35737416605737) (lf 15504023779) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 11208417415) (lf 864796144299262110) (lf 3514795) (lf 11208417415)) (node (lf 7896026205551422750854) (lf 14631420108) (lf 3228003) (lf 7896026205551422750854)) (node (lf 96218610196615) (lf 14967070875) (lf 96218610196615) (lf 96218610196615)) (node (lf 1387141674136125476) (lf 1044962122311188646) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 112159850864772) (lf 55530505183301) (lf 3326251) (lf 112159850864772)) (node (lf 10478164998020239933460) (lf 13893165199) (lf 3359091) (lf 10478164998020239933460)) (node (lf 97318121808009) (lf 123160135106764) (lf 97318121808009) (lf 97318121808009)) (node (lf 1396146124410372118) (lf 15906472108) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 46732801122323) (lf 47834058006599) (lf 3522881) (lf 46732801122323)) (node (lf 6509830161) (lf 14430150867) (lf 3441023) (lf 6509830161)) (node (lf 11611185293) (lf 1008928926708973774) (lf 11611185293) (lf 11611185293)) (node (lf 35738222026805) (lf 1859763) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 11074183301) (lf 4362592303) (lf 17248821441) (lf 11074183301)) (node (lf 14429642899) (lf 128107132035271) (lf 3424599) (lf 14429642899)) (node (lf 125906229502117) (lf 122609976533143) (lf 1572928) (lf 125906229502117)) (node (lf 106114751766697) (lf 1603336999258325028) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 40134926016521) (lf 1441187619047702560) (lf 3440925) (lf 40134926016521)) (node (lf 87970997764232) (lf 14027432133) (lf 3457381) (lf 87970997764232)) (node (lf 127005875364007) (lf 6510321755) (lf 127005875364007) (lf 127005875364007)) (node (lf 1387141674136010772) (lf 15638257865) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 6493974569610265067656) (lf 55531042021381) (lf 3473717) (lf 6493974569610265067656)) (node (lf 86441664369572614550765582) (lf 53331750395921) (lf 3449251) (lf 86441664369572614550765582)) (node (lf 1044931881915957384) (lf 53332690001951) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 104465887019158) (lf 16040902862) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 12147925139) (lf 12027664488512367419398) (lf 3293509) (lf 12147925139)) (node (lf 12953329823) (lf 14430134419) (lf 123154966773776) (lf 12953329823)) (node (lf 3288719399) (lf 1585320401457348688) (lf 3288719399) (lf 3288719399)) (node (lf 35738221977645) (lf 2007253) (lf 35738221977645) (lf 35738221977645))))) (node (node (node (node (lf 1204357) (lf 4094074925) (lf 17181868264) (lf 1204357)) (node (lf 14295670933) (lf 118210990497927) (lf 3244363) (lf 14295670933)) (node (lf 15101075617) (lf 1531274456545656852) (lf 1294366) (lf 15101075617)) (node (lf 12819226791) (lf 141302345490653) (lf 12819226791) (lf 12819226791))) (node (node (lf 4764917767) (lf 106115691405495) (lf 3252619) (lf 4764917767)) (node (lf 14429642887) (lf 1044945627757707400) (lf 3490139) (lf 14429642887)) (node (lf 1368103) (lf 999917328870719638) (lf 1736788) (lf 1368103)) (node (lf 3959857203) (lf 9003074083391570215076) (lf 3959857203) (lf 3959857203))) (node (node (lf 11342520453) (lf 141300197728417) (lf 3408169) (lf 11342520453)) (node (lf 3959676955) (lf 8707854109071898083468) (lf 3506535) (lf 3959676955)) (node (lf 1384489) (lf 6241820749) (lf 1384489) (lf 1384489)) (node (lf 1098977826827436180) (lf 15638012073) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 14161191059) (lf 125907571875973) (lf 3424567) (lf 14161191059)) (node (lf 1318945) (lf 1008921229322190992) (lf 3416479) (lf 1318945)) (node (lf 1532077) (lf 6376054863) (lf 1532077) (lf 1532077)) (node (lf 12819341499) (lf 203416228479026) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 4630585349) (lf 106115557138605) (lf 25502253148) (lf 4630585349)) (node (lf 47832446984211) (lf 963883583378350214) (lf 3391829) (lf 47832446984211)) (node (lf 55528894308389) (lf 1098999269653364884) (lf 116560447045686) (lf 55528894308389)) (node (lf 8781505959783715618958) (lf 1153045214430625952) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 13355786375) (lf 106115691307167) (lf 3350935) (lf 13355786375)) (node (lf 118208171532423) (lf 1695949) (lf 3440993) (lf 118208171532423)) (node (lf 56628540203047) (lf 14832853147) (lf 1867876) (lf 56628540203047)) (node (lf 12148170899) (lf 128108608413863) (lf 12148170899) (lf 12148170899))) (node (node (lf 13490266249) (lf 1153027620231053472) (lf 3162411) (lf 13490266249)) (node (lf 119859250970779) (lf 16040730831) (lf 3285391) (lf 119859250970779)) (node (lf 1333091880732508168) (lf 123709890928845) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 34638307680279) (lf 7315693613) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 7748434236364146507923) (lf 1026932878649892996) (lf 3375425) (lf 7748434236364146507923)) (node (lf 35736342749201) (lf 5704933395) (lf 3359103) (lf 35736342749201)) (node (lf 7315365933) (lf 123710025162911) (lf 7315365933) (lf 7315365933)) (node (lf 16845889723) (lf 2056403) (lf 16845889723) (lf 16845889723)))) (node (node (node (lf 11074084997) (lf 4362592315) (lf 25636487262) (lf 11074084997)) (node (lf 10256777031044682629126) (lf 40136939708425) (lf 3539285) (lf 10256777031044682629126)) (node (lf 99517145063557) (lf 1540282755446358086) (lf 116561118134336) (lf 99517145063557)) (node (lf 35737416572945) (lf 1876069) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 13355901063) (lf 860289795624386718) (lf 3547567) (lf 13355901063)) (node (lf 10805764245) (lf 6241787981) (lf 3342691) (lf 10805764245)) (node (lf 127005338443943) (lf 14698569883) (lf 127005338443943) (lf 127005338443943)) (node (lf 1387141674136125460) (lf 1071983720075411622) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 25840603766799) (lf 55531042054213) (lf 3375413) (lf 25840603766799)) (node (lf 10478164998020239884300) (lf 53331750412361) (lf 3391859) (lf 10478164998020239884300)) (node (lf 128104447385737) (lf 1826911) (lf 128104447385737) (lf 128104447385737)) (node (lf 1396149973036613654) (lf 7449927759) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 3556941829) (lf 56630687899719) (lf 3547567) (lf 3556941829)) (node (lf 6510092321) (lf 14698586323) (lf 3506559) (lf 6510092321)) (node (lf 15906218149) (lf 1008928926708908190) (lf 15906218149) (lf 15906218149)) (node (lf 4362575931) (lf 1728691) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 13221666949) (lf 4362592287) (lf 17248813248) (lf 13221666949)) (node (lf 10671546503) (lf 128106595147913) (lf 3473751) (lf 10671546503)) (node (lf 125906229436549) (lf 122060220809414) (lf 126457259802696) (lf 125906229436549)) (node (lf 106114751766673) (lf 128108474179749) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 9731907719) (lf 1441187619047604256) (lf 3522845) (lf 9731907719)) (node (lf 10738647188) (lf 14832771277) (lf 3539301) (lf 10738647188)) (node (lf 127005875298439) (lf 761947) (lf 127005875298439) (lf 127005875298439)) (node (lf 103915996995749) (lf 15638257833) (lf 103915996995749) (lf 103915996995749))) (node (node (lf 1543675923) (lf 11953868503918762827780) (lf 3506485) (lf 1543675923)) (node (lf 122608365609119) (lf 53331750363153) (lf 3187075) (lf 122608365609119)) (node (lf 1044931881915941000) (lf 6510338127) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100617260679318) (lf 16040706222) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 14295408787) (lf 118211393167559) (lf 3227975) (lf 14295408787)) (node (lf 15100813471) (lf 1531274456545771588) (lf 1179664) (lf 15100813471)) (node (lf 4228259887) (lf 1585320401457348640) (lf 4228259887) (lf 4228259887)) (node (lf 4362575925) (lf 2007221) (lf 4362575925) (lf 4362575925))))) (node (node (node (node (lf 1204359) (lf 499765) (lf 2097396) (lf 1204359)) (node (lf 117110136283269) (lf 127008023109831) (lf 3293515) (lf 117110136283269)) (node (lf 1351717) (lf 121510330671253) (lf 105564391079976) (lf 1351717)) (node (lf 11745419407) (lf 141302345490593) (lf 11745419407) (lf 11745419407))) (node (node (lf 9597689991) (lf 106115691405471) (lf 3260675) (lf 9597689991)) (node (lf 14429905047) (lf 1044949476249747592) (lf 3318163) (lf 14429905047)) (node (lf 30239724216359) (lf 6376104027) (lf 1753174) (lf 30239724216359)) (node (lf 3691405331) (lf 1892455) (lf 3691405331) (lf 3691405331))) (node (node (lf 13490004101) (lf 141300197630113) (lf 3424553) (lf 13490004101)) (node (lf 6107160603) (lf 7449731143) (lf 3178861) (lf 6107160603)) (node (lf 26940786663461) (lf 761941) (lf 26940786663461) (lf 26940786663461)) (node (lf 9002857884217955877012) (lf 1049465172316979368) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 12013723795) (lf 125908377247941) (lf 3473719) (lf 12013723795)) (node (lf 2214846481) (lf 1728595) (lf 3441021) (lf 2214846481)) (node (lf 1532079) (lf 6376054815) (lf 1532079) (lf 1532079)) (node (lf 12685107355) (lf 2007267) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 2483200005) (lf 105565801365676) (lf 25502253116) (lf 2483200005)) (node (lf 30238650327047) (lf 1035941177416278150) (lf 3424597) (lf 30238650327047)) (node (lf 55528088969221) (lf 1098995421161226388) (lf 126456051843126) (lf 55528088969221)) (node (lf 1450033) (lf 6913040483) (lf 1450033) (lf 1450033))) (node (node (lf 11208351879) (lf 105015911309471) (lf 3416479) (lf 11208351879)) (node (lf 118209782210711) (lf 1794253) (lf 3514795) (lf 118209782210711)) (node (lf 56628540137479) (lf 14967070931) (lf 1884262) (lf 56628540137479)) (node (lf 12282388627) (lf 1071984270166999238) (lf 12282388627) (lf 12282388627))) (node (node (lf 7379454313395251101828) (lf 1613893) (lf 3244331) (lf 7379454313395251101828)) (node (lf 119859250946194) (lf 14966972615) (lf 3342703) (lf 119859250946194)) (node (lf 92919941079177) (lf 123160135155924) (lf 92919941079177) (lf 92919941079177)) (node (lf 1396149973036711974) (lf 1639370194458083372) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 1220629) (lf 1026937276964839556) (lf 3408193) (lf 1220629)) (node (lf 53330676293663) (lf 6107619411) (lf 3383707) (lf 53330676293663)) (node (lf 11879686309) (lf 122610245099679) (lf 11879686309) (lf 11879686309)) (node (lf 9224227824150620029082) (lf 2056371) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 13221568645) (lf 35738356211743) (lf 25636487230) (lf 13221568645)) (node (lf 10671546515) (lf 1477220814650114056) (lf 3359063) (lf 10671546515)) (node (lf 125906229469349) (lf 1540282755446358038) (lf 117660629778496) (lf 125906229469349)) (node (lf 106114751783081) (lf 1603340847750594628) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13356032135) (lf 1581121) (lf 3383707) (lf 13356032135)) (node (lf 10805764233) (lf 7315497029) (lf 3391845) (lf 10805764233)) (node (lf 100616656707719) (lf 9224371956933029675162) (lf 100616656707719) (lf 100616656707719)) (node (lf 1387137825643986964) (lf 15638257893) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 43432789811215) (lf 46734143692805) (lf 3391797) (lf 43432789811215)) (node (lf 52229017165847) (lf 53331750412305) (lf 3539315) (lf 52229017165847)) (node (lf 792726454291169416) (lf 6510338139) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 11437260579116744491030) (lf 7449927727) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 5704687637) (lf 47833655336967) (lf 3178821) (lf 5704687637)) (node (lf 53330676293649) (lf 14295916691) (lf 3539327) (lf 53330676293649)) (node (lf 15906349229) (lf 1843297) (lf 15906349229) (lf 15906349229)) (node (lf 4094124085) (lf 1126034062429536434) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 13221798021) (lf 4228341815) (lf 3162371) (lf 13221798021)) (node (lf 12282224791) (lf 128106595131529) (lf 3490135) (lf 12282224791)) (node (lf 810742502202318980) (lf 122060220809366) (lf 1638472) (lf 810742502202318980)) (node (lf 797232803100295312) (lf 9003074085041039229124) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 11342520455) (lf 1441187618913386528) (lf 3440927) (lf 11342520455)) (node (lf 10067542152) (lf 15906513101) (lf 3359079) (lf 10067542152)) (node (lf 819750800968704134) (lf 6510321749) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 846776247694688404) (lf 15638241481) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 1812111379) (lf 117111747322053) (lf 3522869) (lf 1812111379)) (node (lf 7010483411371519295630) (lf 123709085573321) (lf 3219847) (lf 7010483411371519295630)) (node (lf 385069) (lf 6510338079) (lf 385069) (lf 385069)) (node (lf 104465886920854) (lf 811091) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 117110136283283) (lf 127007486189767) (lf 3408201) (lf 117110136283283)) (node (lf 106113677910161) (lf 1531274456545771540) (lf 116558836432926) (lf 106113677910161)) (node (lf 7449485359) (lf 12986944728738600452128) (lf 7449485359) (lf 7449485359)) (node (lf 4362575925) (lf 16443547861) (lf 4362575925) (lf 4362575925))))))
set_option maxRecDepth 65536 in
private def p2678442 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fe0df83eb0391 0x10620e4c1a903b5 0xba418b45318446 0x12de27284b68a67) (w 0x118229ac4ef092d 0xd7c298453789de 0x14ee27284e28a73 0x13cc20c453d8956)) (q (w 0x150624d853f8862 0xc2a2a1c3e3062d 0x742185c31107d2 0xba417f43118346) (w 0x151e27784ec8a8b 0x1526208841909c2 0x150418b454b86ce 0x1536174809106ce))) (q (q (w 0x153e0438263061d 0x5a22a8c0fd0181 0x302113c227045a 0x13bc245422d81f6) (w 0x13942374553892e 0x120e26f84828aab 0x137e27684ef0951 0x134e21b84d307c9)) (q (w 0x102a22cc4db08b1 0xf7c1cd44ed878a 0x1236272848c8aaf 0xf0c1cf45598956) (w 0x157609c83b28ab7 0xc822afc55508ad 0x2c0db45618506 0x159626d848e8ac7)))) (q (q (q (w 0x124c219845d036d 0x159e1b6831e8867 0x11b22b4c2190831 0x66c0b4456b8a6e) (w 0x15b623081ce8337 0x14922b7c3c50811 0x121a2b8c50b010a 0x5841558451094e)) (q (w 0x15d614280088ae7 0x114e0b0842d08a5 0xe6a2bbc2f30619 0x137c298457987c2) (w 0xaec153457b86fe 0x139422b42bb854a 0x124c257845c88af 0x10ce21983008afb))) (q (q (w 0xc0425d84d10921 0x157c11f457f8736 0x6e41f183028b03 0x161625784928b07) (w 0x77225fc4ef097d 0x11440b0458787ea 0x16262b5823a88a3 0x139a2c5c45909cd)) (q (w 0x162c208458d89b6 0x163e10c823a8b17 0x10422c8c3430821 0x14922c9c43109ce) (w 0x73a2cac411067e 0x68c2c4c2190b12 0x138a2cbc0f503fa 0x11c22aac23b0aaa))))) (q (q (q (q (w 0xdca223c44709b6 0x38c06f82cf0666 0x11c613083a286e7 0x81c1a1858b0365) (w 0x125c1ac83148b33 0xf8c0da459b886e 0x167e1d684088b3b 0xf6415584830995)) (q (w 0x73c29f84648907 0x14fe10c83590997 0x13cc24dc4db0935 0xf8c2b483150b43) (w 0x120229fc3590a7e 0x1192240c4ad09b6 0x12b6279846589b6 0x113c2d1c4d90845))) (q (q (w 0x168c24245a58002 0x10422d1c2ab0002 0x1042217c42f09c6 0x68c0d9453d8a7a) (w 0x16a60d481c48b4f 0x15b22cdc59b0915 0x68c0e74437886e 0x16ae086839a8adb)) (q (w 0x10aa26fc4df0831 0x5c40b4442b885a 0x7240e281c3045e 0x12bc24f422f8352) (w 0x132a234c469085b 0x1dc17f45ad8432 0x88c26545af8682 0x95428944cb86be)))) (q (q (q (w 0xba418a45138a32 0x15562aa84108b63 0x6d42d9c55f0475 0x16de29e837c8b6b) (w 0x139a2dcc25505f9 0x16ee18285658aca 0x108e21284230001 0xf8c218848f05fd)) (q (w 0x162c20881b509ce 0xba42cd82fe884b 0x166e0d481c08863 0x11aa225c4350895) (w 0x10d422f446b886a 0x117e2d28160886b 0x6d22d2c11b0b35 0x113c0b0458b8b16))) (q (q (w 0x121624282aa889f 0x70a2dec20b02d1 0x5c40e145bf8036 0x108420f800082e3) (w 0xd061a08430883f 0x11ba210c4d10891 0x11262c78431885e 0x163e18c83e303a5)) (q (w 0x163a2e0c2690745 0x76a230c461092e 0x2241b9449787d6 0xdce0e781d30422) (w 0x10622c7c1a103b5 0xfec20445c386be 0x16b60d185ac8b8b 0x3022a6c2230a99)))))) (q (q (q (q (q (w 0x1dc2c545c781f2 0x68c19f858b840e 0x4fc026828c8b93 0x2240c382d3045a) (w 0x13bc231846106e6 0x49427184e109ca 0xa3607d803704e2 0x13fc14682070b29)) (q (w 0x49429f84cb0a2a 0x14840d1837704e2 0x1492146c5c907f6 0x12409f437387f6) (w 0x84406f818700b2 0x18c27284f10832 0x4c2ca800909c6 0x3ec11680bd040e))) (q (q (w 0x1652024c03707f6 0x144c10380770b76 0x16619f83fb07f2 0xd5409280490b5a) (w 0xdcc1f480a1063e 0x68c09284ca8093 0xa0c14380490a0a 0x1552024c511051a)) (q (w 0x8440ff834301ea 0xa0c1a0851680c7 0x18c28a805900ee 0x125c11583fb04e2) (w 0x16cc0d94059813e 0x496075837c80c7 0xd0c10380eb0b6d 0x1414146c35f027f)))) (q (q (q (w 0x167c024805906e7 0x166179831e8093 0xc62230c04d0185 0x10220ebc1d708d2) (w 0x137c1be446987fa 0x132e234850a892f 0x16f2024c049075a 0x93c18544df841a)) (q (w 0x13be179830e89c7 0x1062289c3470b15 0x76a28ac367043a 0xd1c2124517813e) (w 0xd1c2a24521840e 0x15161a382fe8a7f 0x31e06280c70ae5 0x101a2c5c4db09e5))) (q (q (w 0x167e20d859587f6 0x16b60b181650465 0xff42d9c41b080d 0x16362c684b88b77) (w 0x79410745bd881e 0x6a42df859a841f 0xbe41b4831c8b7f 0x14cc2a982fe8b93)) (q (w 0x6ac09081c08aa7 0xdc0ee45cb82ca 0xb441ee45cd806a 0xf541eb857285a3) (w 0x173e1c983b087ab 0x5022e8c3bb0811 0xac06045d3830a 0x76c2e685d28bab))))) (q (q (q (q (w 0x174e053832103ba 0x20406180150389 0x12bc26283aa8baf 0x160a24fc49f07c2) (w 0x131603b8207068e 0x75e18c849f03ad 0xf2c18185650825 0x136c25c425984b2)) (q (w 0x104c2c683988607 0x1302085c3cd0216 0x134426143198b16 0x42e104810a8827) (w 0x76c0c180a30281 0x154063449f83b2 0x124422d84c48973 0xc841d681dc8923))) (q (q (w 0x4c05e43ad814e 0xfe420444c38182 0x9322c1c3b7098b 0x11740dc424d8306) (w 0x124c2d584af07c2 0x1dc26882fd0976 0x43412a8491068e 0x124609d81d888bb)) (q (w 0x4e0098015037d 0xc3a249c06f0a89 0x100c17984bb810a 0x10ae215800089a3) (w 0x34c06a8051018d 0x154063820901ce 0x10fc06d80d900ae 0x762028c0e70876)))) (q (q (q (w 0x77202ac229049a 0x9d40eb40c7827a 0x1444048850481ab 0x8ce0f28232849b) (w 0x71221dc21d0a95 0x76221fc401023a 0x6140ee458b8312 0xea22c6c1a90392)) (q (w 0x163411943a9871e 0x5c40e242338392 0x1400180b282e3 0x176e0ca84fc8bb3) (w 0x10ee10183470875 0x11ca2eec3890185 0x8bc119447388ea 0x8be0d481c30b1a))) (q (q (w 0x123c10183470b25 0xcc0ec42338926 0x124e26d84c0891f 0x154a260c0770a89) (w 0x5c18744db85d2 0x110623a84408a8b 0x154e0d481ad0165 0x4822c9c3670831)) (q (w 0x16a200cc01902e6 0xffc238417387fa 0x16a61ff85c088e3 0x148225dc4030975) (w 0xd1412c452180ee 0x10a6214800084b3 0x582000c4270001 0x121c1554161889a))))))) (q (q (q (q (q (q (w 0xaae24482aa884f 0xca2226c4a30651 0x12cc1c84329894a 0xe4625a8390890f) (w 0xf92244c4d507c9 0x139422643e589ae 0x12262728488889b 0x10f2194c4af0651)) (q (w 0x13740b0443d88ea 0x11d626c847882c3 0x121a23cc4d908f9 0x1334000447d89b2) (w 0x11ee253847a8003 0x109a214c4a70851 0xff42df4427894e 0x1176103845c890f))) (q (q (w 0x28c251c0990011 0x4342bc81b2894b 0x5c400a8120894f 0x12dc25344af838a) (w 0x11ac0e844a788ae 0x20c00444b389ee 0x4540e244b580fa 0x36425c80da899b)) (q (w 0x6ca02bc0db00ae 0x6c0e040d98b02 0x12e62e581ab01b7 0x168a23bc47704b9) (w 0xe6a26ac2ed05d6 0x1bc1ef81bf020e 0x12dc182c30505fa 0x12e40e144d7891a)))) (q (q (q (w 0x6640b444b98356 0x4ac1d44199833a 0x8ae11581da833b 0xeaa26cc16f0241) (w 0xa0415144dd8256 0xdc61b883228503 0x153a0fcc1f90821 0x6a40e144e58806)) (q (w 0x15e61f083aa8a9f 0xea2012c0250755 0x920bdc17f02f6 0x7c00440258046) (w 0x7d4109823a82ff 0xa6624082988427 0x53611e84470299 0xeaa223c4730475))) (q (q (w 0x4ac1c7819d058e 0x12061108450858f 0xc3418782c104d9 0x16fe002807f0b03) (w 0xff42cd84870241 0x17061018554890f 0xdea21bc4370885 0x9f415942998532)) (q (w 0x11b429b81d08b97 0x178614183228bbf 0xaee15d826f0549 0xa9e15380170541) (w 0xbfa150c26f0541 0x70a2acc37d0ab2 0x2c419140db81b6 0xbec0044285850a))))) (q (q (q (q (w 0x17960f885b68bc7 0x94e12983cb072d 0x7621cbc12f03a5 0xabc1a741318262) (w 0xfec187434f86a6 0x11c04080c286a7 0x79e0f380ce8bcf 0x159a2f4c02d051d)) (q (w 0xac05f45678142 0x29c18f45eb83ba 0x17be21784f08bdb 0x15261a182070a91) (w 0xc822f8c0430185 0x222c3c0a70b0e 0xefc26245f38082 0xc7c167828e8beb))) (q (q (w 0x3022fbc2fb0642 0xf407c85f9813a 0x17f605280c08bf7 0xe7409045ff807a) (w 0xa40614601803e 0x9140df4603817a 0x181600b801f0186 0x714303c1710241)) (q (w 0x8c611885168c13 0x7222c5c18b0b15 0x502247c1a9091e 0xedc202460b8066) (w 0x18361798308880b 0x3fe07f81990491 0x105a0ccc2610611 0x68c0da43198632)))) (q (q (q (w 0x184610c81d08c1f 0x184e184801d0619 0x85c2e0461587f6 0x5fa10bc34701d2) (w 0x5fe0df81c3035a 0x6fa2bec57d0369 0x1dc0da45c1822e 0x185e07d80bc836b)) (q (w 0x47a065c0fb0195 0x984187411f82ea 0xa8615382a082eb 0xc8230cc4350979) (w 0xc3a30dc31f059e 0x104230ec30d0582 0x177c11d461f89d6 0x1886077837c8bbf))) (q (q (w 0x70a311c1950479 0x106c205462587fa 0xc7401a831e8c4f 0xa2614483228c53) (w 0xc82315c2f30c51 0xfc0ad462d8066 0x5d61ff81748c5f 0x18a2318c2270491)) (q (w 0x80c30743ed87da 0x18ce130830a8c1f 0xbec0364635810a 0x1b604d807b035a) (w 0x5d2144c0a50511 0xff4203417585ee 0x18460d186108c6f 0x102231cc2f90c51)))))) (q (q (q (q (q (w 0xbec2b0463b877a 0x10416582a28c7b 0x2ea31fc0a50646 0x5c06140bb8082) (w 0xcac147831c8c83 0xac630e83510562 0xc7a321c0850aed 0x47c1cf464585f2)) (q (w 0x47e1f483f10746 0x3020bac07d02e9 0x191e051839f8082 0x7122f5c0a30bd5) (w 0x1582324c0850806 0x7405f464b87d2 0xb42c34017802e 0xabc1ba45878056))) (q (q (w 0x193602680c0855f 0x193e03d80810011 0xc8c18f828b0bc5 0x65e0cb819a8bc7) (w 0x66e00e830704dd 0x3de07b80ef09f1 0x33a183c33f085d 0xb8415941eb83d6)) (q (w 0x7ac070465185be 0x7ae103859081c3 0x8e22c8c0a70645 0x11a2329c53708da) (w 0x20421f4655877a 0x4c611481308caf 0x13321d6c3ad0ba5 0x8ea266c403010e)))) (q (q (q (w 0x4ec2e7465981d2 0x125e07584968b9f 0x7122c3c5870181 0xb0c135465b87ea) (w 0xff420e840684d7 0xcae19583508587 0x138a318c0fb0c61 0x11406144e380de)) (q (w 0x18f604d863c8cbb 0x15da0cdc2c10335 0x100c321457787f6 0x6661ff81988c87) (w 0x16fa06dc3fd01b5 0x1c2fb45bf8806 0x181600e86048bef 0xaea2dfc2f70b7d))) (q (q (w 0x16aa152c2a5003a 0x9422f42bb871e 0x6cc0be81e300ba 0x15b40e98149036e) (w 0x68c235844b086a 0x5ac0d9417d8256 0x112c21a817d0292 0x5220b5c12b0346)) (q (w 0x4ac0bd8181086e 0x174214417b833a 0xe6c0e98011004a 0x115c25b8537036e) (w 0xe3c0d184450886 0x5aa008c12b021a 0x1760d184350ac6 0x10a412e82ed07c9))))) (q (q (q (q (w 0xe640068295056e 0x8402e84bd0736 0x114423d80110296 0x5ec1c7812b0756) (w 0xf92008c10d0346 0x13541f2416b85e2 0xadc242847504ba 0x107c175847682f7)) (q (w 0xadc0bd816b07ca 0x12f41cd8399052a 0x52c01082c700ba 0x861c7812b0756) (w 0x78c22783d508f9 0x106420a816d0302 0x122422684f5081a 0x14cc24c842d0a76))) (q (q (w 0xba40d3808d00be 0x5b40f1848080bb 0x14ec27a840d0832 0x113a02fc499085a) (w 0x134c270840d02da 0x5ae0e681e30442 0x13d415580d10651 0x9d41c8816b0832)) (q (w 0x10ac02f831504e6 0x17e04984230852 0x8840b084c7079d 0x103420c816d03c6) (w 0x1264216853b09ea 0xba402e805f0a66 0x176128825704aa 0x734215839109a5)))) (q (q (q (w 0x106413b8275011a 0x14d42a38315062e 0x104402e82fe80bf 0x95c02f84e10916) (w 0xf6202ec2e904aa 0x8840b68453099e 0x1044139827503c6 0xc5420c8415081a)) (q (w 0x161429a854709d2 0xba402e82fd0916 0x6dc30c839a80bb 0x7c1ce826c80bf) (w 0xfc00440d18c3a 0x5ae04085f082c3 0x5ee04d807b0179 0x21420186070c91))) (q (q (w 0x60608280c282fb 0x55c26f81350561 0x2fc07d82430bb2 0xc20180c30c26) (w 0x4540df81a9008a 0x13341fa84e5010a 0x4ce0998156826b 0x2740abc0970011)) (q (w 0x7361228594834f 0x1874187856f04d9 0x100c2e081c307ea 0x73406141d3810a) (w 0x4d40e9808502aa 0x4d4317800882ab 0x90c0a980c2839b 0x73402685be82a7)))))))) (q (q (q (q (q (q (q (w 0x2140a9811702b6 0x30c122840a822f 0x2140aa8117029e 0x5a208bc13503a6) (w 0x2401f81970266 0x82c08b81c5035a 0x21420181d3041a 0x3cc27c4117826a)) (q (w 0xb7428f40eb81d6 0x4d620e85948267 0x7440e780230129 0xcc01b8322812b) (w 0xa40168322829f 0x54e14185c8805b 0x556111809103a9 0x65e1b083650ae5))) (q (q (w 0x7161c082b506f9 0x170a0e6c2d50ae5 0x111c27b41d3843a 0x3bc10e81d303ab) (w 0x78e1e084c483a7 0x90e17d80a9063d 0x33a0dbc10d036d 0x6d2035c06b066a)) (q (w 0x9442d140cf83fa 0x94619f8620836b 0x70c0bf83f50975 0x97620180850c06) (w 0x15b213bc35900b9 0xd8c1ea42958256 0x102a158c4170832 0x5b400842b5877e)))) (q (q (q (w 0x68c14a81b3043e 0x110c25f853708ae 0x43422284b70732 0x182c0ed4011871e) (w 0x440a4416d83b2 0xce01985d48293 0x171a10fc0a70181 0xbf215bc04b013e)) (q (w 0x27c2a842c7868e 0xa4601a829085d7 0x7ce0f981fb08a5 0x7620fdc55f0471) (w 0x4340a442ed87d6 0x15e40e741498256 0xbc623584bf039f 0x36201bc0370c59))) (q (q (w 0x12ca06cc10d03fa 0x15942dc43178a86 0x178a19ac40d0653 0xd8e07e80a10986) (w 0xa3a1c8c10d0365 0x954180439d8062 0x6960d281b28603 0x9d417783610629)) (q (w 0x43c12d839a85df 0x113c0948422821f 0x15b40a381b28253 0x11cc23584350472) (w 0x2540008438828f 0x25612a85568003 0x5a2059c0fb0165 0x76c112c2250452))))) (q (q (q (q (w 0xc5604480bc84b7 0x2f20d2c1f70349 0x8aa0fbc09f01fa 0xd860d4822b813e) (w 0xe6e01f809d0171 0xb420dac2570369 0x96c11742578316 0x1042117c1a902e2)) (q (w 0x9da12dc3470652 0x9ac1d04277867e 0x3c427d43298746 0xe8400e826a8757) (w 0x4bc0eb401d8746 0xff42b7412f84f2 0x15a42d085b083af 0xea2135c36504e6))) (q (q (w 0x173400442738632 0x5640c1814284f3 0xd6426d414382ba 0x60e03081dc82bb) (w 0xc5218cc3e10afd 0x4741d1431580de 0x43c010426584ca 0x119c25b84210826)) (q (w 0x68c086838f08c6 0x6ca087c219052a 0x7ec0dd41098212 0xa560d486568367) (w 0x9921b2c3f90809 0xdb41b142658802 0x24e049812e86c7 0x15a010c10d0041)))) (q (q (q (w 0x1084010405781ce 0xbc4245412f897e 0x66c15142f1892a 0x4ac06a419b8186) (w 0x11ac20981ce81ab 0x147a0e7c4a1093a 0x6c185404d809a 0xea6108858e8747)) (q (w 0xaca1e0c3bb0b89 0x138c0dd426784ce 0x7ec1c843d5894e 0xe4603e800883f7) (w 0x104c0db80750041 0x118c23384570842 0x59411a40218346 0x18640dd407582c6))) (q (q (w 0x8d60c8823c82c7 0x2442a083170831 0x86c11a40918446 0x2461b380908437) (w 0x196211ac3c308e1 0x3d4031423d83fa 0xc5e0d1821903fa 0xc5a06cc0f501b1)) (q (w 0x10c0ab4317821a 0x17ec25a80c3017a 0xf6628283c381f2 0xf8c2bf43e189fa) (w 0xf8e086825500be 0xeba17fc59d05fd 0x81c2db43e58776 0x7f40e943f98686)))))) (q (q (q (q (q (w 0x3d41a18448880b 0x49c09444138406 0x108c19e8484824f 0xcf60d481dc8253) (w 0x4b6110812d04e5 0x88603b857d0981 0x9ce1b5827d0639 0xa1412182a70011)) (q (w 0xb7e1b582df04fa 0xdd21dac3f10769 0xcbe1918321065e 0x105605880a90011) (w 0x65e10081f5032d 0x5960b28167033d 0xc72084c2050211 0x11e4227416787ea))) (q (q (w 0x1874136419f84f6 0x1cc03c800083eb 0x4bc22d40018346 0x13b2039c1a308aa) (w 0x6241ee412f8836 0x18a20c4c3b3075e 0xda4314420186d6 0x9ee041830e84db)) (q (w 0x9fe1dd827f0541 0xbf2110c2070441 0x25624684b7012a 0x7d61fd81f50975) (w 0xe8a068c0d1061d 0x7fc031401f803e 0x542ee801e80c7 0xbcc1a9401f8106)))) (q (q (q (w 0x80c078823e8543 0xc761b4864485fb 0x105a131c26304f5 0x151c09485690592) (w 0x11b400780710046 0x18c2da85df0692 0x68c2c484490476 0x1902007c2030432)) (q (w 0x18e309830f0712 0xa7c03380d10c91 0x2f430180c30012 0x19e18684bb0712) (w 0x180c30083890615 0xbdc00481710c92 0x18a033c06707ea 0x7e033801f0cb6))) (q (q (w 0xc82031c0ed0c45 0xd642db40678136 0x4a616582e480e3 0x62415682cd04fd) (w 0x3c40a6417187ca 0x12b40aa403b8076 0x62610e8554829b 0xdea13dc64b0ba1)) (q (w 0x102a13fc33f0a7a 0x2bc192429f8776 0xb2e1af857a815f 0xe5a166c0a10c89) (w 0x2841164025804a 0xb9602385f2845b 0xdea157c2ad055d 0xc8216ac35d05aa))))) (q (q (q (q (w 0x2a40ee430b8516 0x20c2a2430d835e 0x1640308008861f 0xfec18440598c56) (w 0x185402c8576864b 0x16742d7405985e6 0x1234258843500ee 0x62c1ee43498956)) (q (w 0xc8414e85e886a7 0x5dc2cd429d8c36 0x10041c9811b0742 0xe4c08d83290772) (w 0x62c0f043298802 0x153a0c5c13b0b9e 0x1a40e441e583ca 0x196200806503ca))) (q (q (w 0x7b42a780610391 0xe4c03283f703d2 0xca2030c4010352 0xe840bb81c700fe) (w 0xe4c09d81690236 0x18400284010352 0x1940d4818280cb 0xe840bb81c680d3)) (q (w 0x5a203fc4010236 0xec4034807f0b16 0x6a41c9806100ca 0x99400e843e80c3) (w 0xeca00ec401023a 0x6a41c9813d0b9a 0xe4c00e80610012 0x16a4004401d8352)))) (q (q (q (w 0x4f4032c009023a 0x7403083930762 0xd40c582d080d3 0xe4c032813d0766) (w 0x1a400e80610352 0x89426f85a4803b 0x28c06340358802 0x761db801c80c3)) (q (w 0x1402032c5db0a35 0x882034c4fb01da 0x1fe292852705d2 0x732076c19505f9) (w 0x7141be83810676 0x80c21882388277 0xdbc166413d8432 0x60e07d839a82ef))) (q (q (w 0x19a0c5c2f904d9 0x8a401a406785f6 0x6560518586806b 0x2520e2c08503e9) (w 0xd0c2a5409584aa 0x73611281d8838f 0x220ecc0810cb9 0x2040df41e5814a)) (q (w 0x34005805e83d3 0x442d3814b00e6 0x4341c781a30256 0x3617483008017) (w 0x66c18d82cf0521 0x12c1c5838d0182 0xa7c15a810305c6 0x17e18c84328023))))))) (q (q (q (q (q (q (w 0x1ce17a834b0331 0x175a07fc4b901fd 0x5f20a5c30f07ea 0xf042c181c507ea) (w 0xc3c00a865a82fb 0xe7a0cdc403010a 0xd1419a41c5814a 0xd1c09e41ed8796)) (q (w 0x5bc00d8122827b 0xa94024815b02b2 0xb4c1ce401b878a 0x6b403d86248247) (w 0x5be26f850a82b3 0x62e0c582010565 0x2de20180b70295 0xdca0a5c1a90c91))) (q (q (w 0x842b641f581f6 0x2c0f8824b0422 0x14bc0958149031e 0x13b41dd852d0a12) (w 0x1662005c40b056a 0x5260d18021821a 0x1444005841b0a56 0x91c024815a831f)) (q (w 0x6c1f380c302e2 0x6e1e283c10ba2 0x14141af82230a91 0x2c20d852b01f6) (w 0x2740a140498a3e 0x6e429c81070a0a 0x13ac27084350a8e 0x14440d1820703d6)))) (q (q (q (w 0x6c230864d00de 0x63c28483c5009a 0x106c29581b1072a 0x147c28880490016) (w 0x6e02085f88017 0x147c00585f50a59 0x12600d81568017 0x71c15a841b0a55)) (q (w 0x6b423085270c12 0x1361fe807b0136 0x55412c846500a1 0xad427e812b0a5a) (w 0x4bc20d80110a12 0x71c1a382e90a56 0x149c037857106ce 0x13400481c50c06))) (q (q (w 0x179c1fe85d10a5e 0x13611180890a16 0x1bc0ae85b30a55 0xd1c0e286030a4e) (w 0x9740ac85250012 0x1320a1c5e707fa 0x142c288814303e2 0x304026c5050112)) (q (w 0x147c00580410036 0x2f4024804c8287 0x179c0a1800900f6 0x13628f800b0a16) (w 0xd7c02b82090821 0xd0c16582db0446 0x13c429d84f70882 0x67c26e40578a72))))) (q (q (q (q (w 0xe3c1eb81f90216 0x17d4284852d033a 0x15c126808f03ae 0x13cc16b853b0926) (w 0xd0c29c82cb09e2 0x3ec29584fd0a0a 0x13407281050202 0x142c1fe85d10a5e)) (q (w 0x2e28f85110016 0x91431280b50391 0x13631b81a90482 0x134285828d0a55) (w 0x2c08280fb0a0a 0x149c0e3852a80af 0x5041dd827b0c4e 0x14141088229040e))) (q (q (w 0x6bc11581db03ba 0x191c32684c30012 0x23e005851f00ae 0x11640b6821100a1) (w 0x4341f581bb00aa 0x1424203829f09fa 0x964097841b0022 0xa3417483470a56)) (q (w 0x81c03784b50a4a 0x241b380470186 0x29c04c85050a4e 0x14b40478089013e) (w 0x147c02b86470bea 0x1ec00440118016 0x179c2b780478c12 0x4428583fd0352)))) (q (q (q (w 0x2c2fa80570c8e 0x106c14f400b8a3e 0x5ec0e280088023 0x148429240518bce) (w 0x18f417d85d280ab 0x19342618009035e 0x77a02bc0a7038a 0x492014c02b0052)) (q (w 0x4640f4408f86be 0x157412b83b0816b 0xef431d83e705da 0x1602085c5110272) (w 0xa8208cc2f30722 0xc2c08c80170106 0xbcc1e083fb0b06 0x2b6056830a802f))) (q (q (w 0x121a00fc085003d 0x31c05585ad041e 0x8f2055c1a9091e 0x7fc10e84a708de) (w 0xfa41f583ac8233 0x46428d841b080e 0x46428d41258a12 0xd8c28281250c4e)) (q (w 0xba422e41198a12 0x147c12a81190a4e 0x496284852d0a16 0x1bc10885db0365) (w 0xbac0fb85170096 0x17441f5843b0a0a 0x7fc292852d021a 0x4628580110a36)))))) (q (q (q (q (q (w 0xb842b082a70829 0xb7c0b882b307e2 0x44293828302a6 0x142429281250776) (w 0x43422b83d48023 0x7dc06384b48097 0x146c28a8505013e 0xbcc29383f50b3e)) (q (w 0x7fc02580c789e2 0x31a092c59f0a36 0x7fc0928339085e 0xf62063c59f0a36) (w 0x3b429384fd0a2a 0x4be1c285ed024b 0xc2412781190249 0x31c2cf851b025e))) (q (q (w 0x31e2ca83fb0a12 0x12e0258339085d 0x12c23784f1018d 0x167c28d81ff0a12) (w 0x46296850b0022 0xff42ca801f0811 0x5ac02340c78022 0x11cc07684fd0206)) (q (w 0x80c1a3841109d6 0x14942dd80ab0a36 0x441fe81a9018e 0x144408585830a12) (w 0x4d402680c28023 0x11c04084af0a4a 0x2ae1fe81a900c2 0x14cc24c833f0129)))) (q (q (q (w 0x5cc083852d0156 0xd6c2e8851f0112 0x141429580a70a4e 0x11c040822f013e) (w 0x11e1fe81a900c2 0xdca030c2290921 0x11c285852b0456 0x106419f85ee8157)) (q (w 0x4d410883590a4a 0x146c0ff852b0a2e 0xcfc29e8250818f 0x4ea076c35b03fe) (w 0x84c11f81930322 0x147c025846f0956 0x3bc07685250782 0x7fc063850506b6))) (q (q (w 0x14ac29680ab0a36 0x44023850b0a12 0x12e2c1810b0a22 0x68429680210a11) (w 0x11c285852b0096 0x160c08585110022 0x5e05380168043 0x142c025c13500a9)) (q (w 0x42c2888011008e 0x5c28840ab8b06 0x19a00bc0210a4e 0xe4004829704e2) (w 0x130c060819508fe 0x29c19f81f5012a 0x2c00b852504aa 0x14ac01085270156))))) (q (q (q (q (w 0x44023850b021a 0x14242c1852d0a22 0xf7c02f40118216 0x95403b801787c6) (w 0x3cc1fc4021821a 0x9540868016808f 0x17e302850a802f 0x2f2033c3fb0c19)) (q (w 0x1714292409582ae 0x8c00040ab877a 0x68c28980aa8047 0x2ae00886550a16) (w 0x13ac23580230c21 0x8642cb81d30822 0x1e4093402383fe 0x6dc08481a50116))) (q (q (w 0x11ac21a856d03a2 0x142a03cc10d0346 0x14b400585bb0042 0x2ac29585090b06) (w 0x22e31b850a8043 0x31e292859f0a55 0x86428d40218042 0x51a076c0210022)) (q (w 0x7ec1e740ef8346 0x120c264815f0322 0xc9c15c82c9084e 0x10442078569082e) (w 0x68c07784eb09ee 0x3b400883a703fe 0x32079c0ab0a12 0x22006c533062a)))) (q (q (q (w 0x13f40b581078bfe 0xdb40bd850500c6 0x123424d800d0a4e 0x13dc27884f308e6) (w 0x361aa83870ad2 0x18a084c1e50bc5 0x68427e81d10ad6 0x130c2eb816b0112)) (q (w 0xd8c0bd85050212 0x7440f8865280c7 0x30c0d085db0026 0x2404085d702d6) (w 0x42e0448097013a 0x141408582330179 0x18c293854d05d2 0x40c2ed813c80c7))) (q (q (w 0x147c292800d00c6 0x174400f85090a5a 0xff423486370b06 0x14ac00880f30a16) (w 0x8428d80ab01da 0xd940a48518801b 0xddc20e86370a16 0x4400680ab0a0e)) (q (w 0x42404d85e2803f 0x2401380de8043 0x130c116817b03ce 0xed2031c0fb0142) (w 0x2414580ad0056 0xd542a4850b02f6 0x28411684c30042 0x8441a9850501f6))))))))) (q (q (q (q (q (q (q (w 0x3fc27e40ed801a 0x142c16e83fd00c6 0xcfc12a80170532 0x1bc116803902ee) (w 0x2c07d80a1017a 0x2b425a40178a12 0xd5400b852505e6 0x28426180bd0042)) (q (w 0x2ac076850501f6 0xdc200bc00d0b06 0x5c14385050142 0x861a1800c802f) (w 0x16540be860509a1 0xe42a4850a8073 0x341af82230156 0x142a01cc0170022))) (q (q (w 0x149412a8079060a 0x2c28481f10072 0x12dc29d80210822 0x88c27b84f1091a) (w 0x4405580170a72 0x5e2c1852d001a 0x861af8223092d 0x3400882770a4d)) (q (w 0x2fa01cc00b002e 0xc0cd80c30166 0x72c0be80850b7e 0x142a03cc5830022) (w 0x149428480790292 0x2c14980390a5a 0x4400f80170b06 0x3200bc00d0156)))) (q (q (q (w 0x3600880170826 0x252008c6250a15 0x5e07c85fb02d6 0xc1a00fc2c30a15) (w 0xe619f84d703e2 0xc4203cc13309f9 0x2c28d40898112 0x2ae1798272812b)) (q (w 0x2b608d820d0381 0x18fa059c0a10c2d 0x7fc21240ed84fa 0x3e60e4850a81e7) (w 0x112207fc1ad0a15 0x70c285410983fe 0x466105850a8217 0x142a092c20d0a15))) (q (q (w 0x6fc2854085810a 0x1ee03d850a824f 0x142a040c0810a15 0xff42854087810e) (w 0x4ce201850a825f 0x142a09cc4010a15 0x6a42854115822a 0x50e0de850a8277)) (q (w 0x142a0a3c1ab0a15 0x474285411b8236 0x5260b9850a823b 0x142a0a9c5bb0a15) (w 0x134428540138026 0x56e2c6850a82ab 0x142a0aec5d70a15 0x12bc285415f8aa6))))) (q (q (q (q (w 0x5c6247850a82db 0x142a0b9c5e70a15 0x36c28541778c6a 0x5f60bf850a81b7) (w 0x142a036c06d0a15 0x6c408f417f8c9e 0x63e321850a823f 0x142a08bc1170a15)) (q (w 0x5ac285417b82f6 0x64614a850a82d7 0x142a0cac22f0a15 0xd4285419d86c2) (w 0x7600e850a806b 0x142a0cfc1d90a15 0x7a428541a5867a 0x66e0cd850a8353))) (q (q (w 0x142a0a5c14b0a15 0x134285405180a2 0x2d605a850a809b 0x142a05bc0b70a15) (w 0x18c285415982b2 0x5e00b850a80c7 0x142a01cc0390a15 0x5440a040ad815a)) (q (w 0xce06081dd0066 0x162066c32d0199 0x2ae05582b306d2 0xbcc055825f0649) (w 0x5460c580088157 0xd2c17982730565 0x2f2055c0ab069a 0x5cc00d804902fe)))) (q (q (q (w 0x40c0b5404981f6 0x115c24682fe8207 0xcfc01180f28317 0x3ce17b85808047) (w 0xb9413083bf0551 0xefc08f41ab82ea 0xd42041c2610106 0x20c319411f857a)) (q (w 0xbd40d58651023e 0x44c15f83d28107 0x9841ff82350ab6 0x20e04181ab07e2) (w 0x1944041811f02ed 0xaca041c2f50356 0x1cc1a686510502 0x24020819904c2))) (q (q (w 0xffc041826302ea 0x145410e81d48083 0x172a041c0e900e7 0x49a089c29b058a) (w 0x14c427f4115822a 0x334036411f8a1a 0x4cc0be80090232 0x2140598155031e)) (q (w 0x414195802c80db 0x2140528603017e 0x3360c781550582 0x3b208cc1530a55) (w 0x49405a40ed84de 0x14440108504816b 0x47608e81a88043 0x58201ac03501f1)))))) (q (q (q (q (q (w 0x284116817b0986 0x12ac047850501f6 0x149429682550072 0xddc08b85270016) (w 0x4641a181e30232 0xd605380348073 0x56a036c0cd00d9 0x5ac08340cd814e)) (q (w 0x47a080c10102f6 0xdfc25485470ab2 0x41e03c834301d6 0x37c318816500d5) (w 0x2b4083822700c6 0xfd417382f906aa 0x1bc013829d005a 0xd405286030182))) (q (q (w 0x1440bd83c70012 0x51c0f7402780da 0x5a408d8178805b 0xcc40c68053005a) (w 0xdd41ed82af0666 0x186c18f83c90062 0xb9c20680370642 0x2fc1fa829c806b)) (q (w 0xde265800d0022 0x41c255853b0069 0x1e41a1837706fe 0x6340568168806b) (w 0x32c1fa802d0062 0x53c1f6832307b6 0xd5414486390c52 0x3409785f5006a)))) (q (q (q (w 0x3ec072806d0202 0x1bc1208247009a 0x56400480a5006e 0x3b2016c08b048a) (w 0x15d4191832f055e 0x24052802d078e 0x9c07d824502b2 0x4bc265837700da)) (q (w 0x9e080808b001a 0xc6c15781290545 0x59c19b8112805b 0xf4400c80c9005a) (w 0xfbc1fa8147078e 0x4740d48013006e 0x40400684cb01b6 0x20405980b5000a))) (q (q (w 0x22c02f8155069e 0xabc1478166800b 0x50c1d283d3055a 0x1440ae83c707e6) (w 0x17c0598005048a 0x9c0018081016a 0x3404584cb025e 0x4641bb85270072)) (q (w 0x1604e80ba8007 0x4e29583430041 0x42010c1e30a11 0x922013c0130276) (w 0x4e426c812100ea 0x57c004810b0132 0x180c06180bd002a 0x41409380030626))))) (q (q (q (q (w 0xfc0c0402d804e 0x45400880ff0012 0x22013c027005a 0x22002c00502e6) (w 0x5630180c3002a 0x52016c2770a21 0x9c07d801101fe 0x39c27d4011824e)) (q (w 0x4a00ac0eb0a02 0xb4295401382a6 0x9e0a980030016 0x9e01385950a49) (w 0x180c061819b009d 0x441228049002e 0x1492016c0270026 0x25c002807904fe))) (q (q (w 0x9140f88017017a 0xb4013800306b2 0x55a002c0110026 0x9c1228617033e) (w 0x1400981830022 0x1c2002c1530a56 0x61c026805b002a 0x5b40e6849f0032)) (q (w 0x7c4097822b0292 0x18409282250686 0x44002813b02de 0x128a009c52b0006) (w 0x4c0c880f902e2 0x140088125044a 0x4ec008816f0262 0x2a002c153000a)))) (q (q (q (w 0x15c400240118526 0x1bc1a0852a8027 0x9d40a98013000a 0x1422005c0030016) (w 0x6742814013807e 0xd1c13b808f0a1e 0x147429f848d0956 0x214291806f0022)) (q (w 0x54c2948003000a 0x17da001c00d0016 0xa002c00d0136 0xa74116400b8a42) (w 0x1492008c00d0142 0x442e240158016 0x4fc001401185e6 0x5200bc50506be))) (q (q (w 0x11c27e40118022 0xd6400a80030786 0xe00b80110a4e 0xe001800b018d) (w 0x8fc10a819308a5 0x2e10d81f30476 0x4607880e909f1 0x24078804309f1)) (q (w 0x180c061809901d2 0x4200ac0e5017a 0x5fc05180c1007a 0x772008c0e5002a) (w 0x4404f813b0056 0x4404f80e50182 0x540bf81f6802b 0x3dc03440118022))))))) (q (q (q (q (q (q (w 0x28c04c800902d6 0x5600880e5013e 0x2e402180f50755 0x5400880e50102) (w 0x540978194802f 0x662fd8008802b 0x3c427d801500f6 0x3d400b80110a02)) (q (w 0xf5c096401181d2 0x5e1e28508802b 0x1422013c0450a11 0x5140a0402d826e) (w 0xd60a283c68063 0xc201bc0130011 0xa140184039829e 0xbdc2f58008807b))) (q (q (w 0x5c204403f87ea 0x11613484ee8087 0x2140a5803f01a1 0x10a01fc4cb025e) (w 0x6140184043825e 0x6bc054830d03b6 0xfe0c8803e808f 0x24c04681b5058d)) (q (w 0xbc4174826b01aa 0x9d410c81cf05de 0x4441cc40498256 0x8141e685bd079a) (w 0x4c0138008809b 0xb405881a48027 0xbc0c38030804f 0xbe0ff80ee805b)))) (q (q (q (w 0x1872018c3ff0089 0x11609982f3010a 0xb641bc800b0555 0x58c15d400b86ae) (w 0x1c023404f821a 0x13c2964007801a 0xda4127806f04ce 0x164033857706d6)) (q (w 0x340fe852f0a4a 0x4c2fe40478a56 0x165403e84b5070e 0x1494027c0590aee) (w 0xce41a3852b008e 0x5c20540478686 0x166001851a80a7 0xb40f04047808e))) (q (q (w 0x38c09180af07ea 0x16e1a48382805b 0xc7407e80e10059 0x16440918243014e) (w 0xb54237800a805b 0xd240c5805b06fa 0x2e03b80f503fa 0x10d42aa83a9019d)) (q (w 0x16e0fe841109d6 0x17e10e80c50561 0x1442030c0e90311 0x37428b40638892) (w 0x1444282821f0bda 0x149428d8023080a 0x101c2ca83e907d6 0x4c0018313083a))))) (q (q (q (q (w 0x30a011c52b000a 0xe141c4862b096a 0x140098595009e 0x9406b8000809f) (w 0x184430785690212 0x34a000c1a30432 0x394282806f00be 0x29c10f82eb017e)) (q (w 0xc0c12980010a22 0x10d421e84bf0a8e 0x13ac27084e708d6 0x7fc1c78411009a) (w 0x14bc292851b0a5a 0x84001800d0626 0x8c02780050026 0x187a000c51f008e))) (q (q (w 0x4e10c81ff005e 0x8e006836d0059 0x146a012c4050a09 0x1492005c0030016) (w 0xc295800b026a 0xc009851a8017 0x182009c001008e 0x1444011850503fe)) (q (w 0x11c28d800b0026 0x628f80010006 0x17b418f80890a21 0x11ac2a3841906aa) (w 0x104410e84eb09c2 0x159c04a81ff0a0a 0x14c0018293083a 0x2e00b840907d2)))) (q (q (q (w 0x2009c2930129 0x3429740178bea 0x8c406e80388047 0x3640d081db03ba) (w 0x29c00682b70bb6 0xc5c288802500ae 0x16a012c00b0026 0x1444053805701ca)) (q (w 0x14ac0558525021e 0x4c011852d004a 0x5c02380010016 0x2e078800e8003) (w 0x16d2007c0030095 0x20c1f040138342 0x68c03f81fd0016 0x2e02c80010a4e))) (q (q (w 0xac108801303b9 0x1bc25a80f10052 0x27c1e181f709fa 0x7f4041850505d6) (w 0x149c005851100aa 0x6007800100b2 0xca005c0f30011 0x3407e809f0462)) (q (w 0x42fa803e801f 0x404380308027 0x1140a8841c802f 0xbcc00b808b000a) (w 0x402c82370bea 0x19401d40178a4e 0x20c28283c309fa 0x14ac020851f0406)))))) (q (q (q (q (q (w 0x8dc00b812b0826 0x69a012c2190042 0x3f405e80c3016e 0x14ac10180830a06) (w 0x340128413010a 0x1642888001002e 0x8dc00f40138026 0x5e000837700b2)) (q (w 0x42a009c0130a49 0x403d401f8002 0xa60008080804b 0x4ca015c001025d) (w 0x409c402d8002 0xc6000813a805f 0x5ca01cc0010995 0x4045403b8002))) (q (q (w 0x106000818e807f 0x642022c00102f5 0x40ca40478002 0x76000801c8097) (w 0x142026c0010349 0x405b404f8002 0x14e000808480a3 0x4202ac0010205)) (q (w 0x406640118002 0x10e000804280af 0x164a000c001004d 0x642824027829a) (w 0x18c2ed80e900aa 0x141a38203027a 0x146c00b852b0bea 0x9405e40198006)))) (q (q (q (w 0x6c01d81a70012 0x6c024851e8037 0x149c013850501fa 0x8409582190032) (w 0x5c29580030a36 0x5e28880230026 0xc402382790b21 0x107401f4019802e)) (q (w 0xca012c2370047 0x129402b8019070e 0x5c00e8031008e 0x1c01284070072) (w 0x1e00b8021005e 0x156403785e5003d 0x1ca00cc2e9067e 0x1c29380110406))) (q (q (w 0x1c293401f802e 0xbc1ac8018800f 0xca00cc0170062 0xe4252823101fa) (w 0x141400c852b008e 0x7c008801d0062 0x1640038013002e 0x260148008800f)) (q (w 0x15c2f0803d0099 0xe00180228023 0x14b2009c0a70095 0x130c01b4017800e) (w 0x3f405080450182 0x112419c80408033 0x85c10180e90a4a 0x6600180190a0a))))) (q (q (q (w 0x1400080090025 0x6401580430a22 0x3f410b85048003 0xd4055804f0a4a) (w 0x4001800d0072 0xe1c0084005800e 0x144401a80a7009e 0x14006803f0072)) (q (w 0x149c00380030002 0x80c041400180b2 0x2f4028800a800b 0x3f406186030036) (w 0x1e003802d00a6 0x172004c0910001 0x14282400b868e 0xc0008007000b))) (q (w 0x65c12d400780b2 0x147c00581ed002a 0x2428280fd0036 0x3429780170006) (w 0x4003852505d2 0xe40078004800f 0x144401880010006 0x59000e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2678442 : (runProg 5 (evenMask 217) (s2678442,get4 s2678442 0) p2678442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h14 h28 h44 h52 h56 h58 h59 h60 h62 h63 h64 h92 h108 h120 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3936 u12 12) u56 56) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2678442 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u62 Z1515 62),(R u121 Z2981 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u76 Z499 76),Z1798,Z3654,(R u76 Z499 76)⟩,⟨(R u76 Z820 76),(R (R Z2141 u44 44) u58 58),Z3972,(R u76 Z820 76)⟩,⟨(R u21 Z1144 21),(R (R Z2460 u44 44) u64 64),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u63 Z1571 63),Z3318,(R u1 Z92 1)⟩,⟨(R u76 Z545 76),(R Z1865 u108 108),Z3724,(R u76 Z545 76)⟩,⟨(R Z932 u81 81),(R (R Z2220 u108 108) u123 123),Z4114,(R Z932 u81 81)⟩,⟨Z1235,Z2589,Z1235,Z1235⟩⟩,⟨⟨(R u76 Z176 76),Z1642,Z3467,(R u76 Z176 76)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u101 Z1936 101),Z3787,(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R Z985 u81 81),(R u14 Z2342 14),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1336 u92 92),(R u124 Z2688 124),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1752,Z3572,(R u65 Z434 65)⟩,⟨Z772,Z2048,Z3873,Z772⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u63 Z2394 63),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1393 u123 123),(R u57 Z2927 57),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u62 (R u14 Z1520 14) 62),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z512,Z1809,Z3670,Z512⟩,⟨Z894,(R Z2164 u108 108),(R (R Z4030 u56 56) u120 120),Z894⟩,⟨(R u85 Z1168 85),Z2477,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1584,Z3325,(R u65 Z116 65)⟩,⟨Z554,(R Z1870 u108 108),Z3758,Z554⟩,⟨Z944,(R Z2299 u61 61),Z4134,Z944⟩,⟨(R u121 Z1265 121),(R (R Z2616 u52 52) u59 59),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1653 u92 92),Z3512,(R u76 Z184 76)⟩,⟨(R (R Z665 u69 69) u78 78),(R u37 Z1972 37),Z3816,(R (R Z665 u69 69) u78 78)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u62 (R u14 Z2349 14) 62),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨(R Z1340 u92 92),Z2753,(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨(R u65 Z447 65),Z1758,Z3578,(R u65 Z447 65)⟩,⟨(R u14 Z780 14),(R u57 Z2067 57),Z3878,(R u14 Z780 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2409,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1482 85),(R u121 Z2933 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1553,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u1 Z44 1)⟩,⟨Z531,(R Z1817 u97 97),Z3712,Z531⟩,⟨Z901,(R Z2169 u108 108),(R (R Z4061 u56 56) u120 120),Z901⟩,⟨Z1187,(R (R (R Z2511 u17 17) u33 33) u53 53),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z127 65),Z1596,Z3333,(R u65 Z127 65)⟩,⟨Z558,(R u101 Z1895 101),Z3764,Z558⟩,⟨Z967,(R u101 Z2316 101),Z967,Z967⟩,⟨Z1288,(R Z2642 u123 123),Z1288,Z1288⟩⟩,⟨⟨(R u14 Z261 14),Z1723,Z3524,(R u14 Z261 14)⟩,⟨(R u14 Z677 14),(R u101 Z1996 101),Z3830,(R u14 Z677 14)⟩,⟨Z1025,(R (R Z2379 u78 78) u126 126),Z1025,Z1025⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R (R Z2801 u117 117) u120 120) u126 126),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u14 Z465 14),Z1765,Z3616,(R u14 Z465 14)⟩,⟨(R u14 Z791 14),(R u57 Z2083 57),Z3882,(R u14 Z791 14)⟩,⟨(R u85 Z1107 85),Z2426,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1500,(R u121 Z2942 121),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z1560 63),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u65 Z67 65)⟩,⟨(R u76 Z541 76),(R (R Z1844 u44 44) u52 52),Z3718,(R u76 Z541 76)⟩,⟨Z926,(R (R Z2194 u44 44) u59 59),Z4071,Z926⟩,⟨Z1216,(R (R Z2563 u52 52) u58 58),Z1216,Z1216⟩⟩,⟨⟨Z141,(R (R Z1628 u28 28) u64 64),Z3427,Z141⟩,⟨(R (R u76 Z612 76) u92 92),(R u37 Z1913 37),Z3778,(R (R u76 Z612 76) u92 92)⟩,⟨Z971,Z2329,Z971,Z971⟩,⟨(R Z1313 u58 58),Z2676,(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨(R Z349 u69 69),Z1729,Z3566,(R Z349 u69 69)⟩,⟨Z747,Z2022,Z3854,Z747⟩,⟨(R Z1039 u92 92),(R u63 Z2388 63),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z2829 u53 53) u56 56),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨Z479,Z1785,Z3635,Z479⟩,⟨(R u76 Z808 76),(R u121 Z2102 121),Z3897,(R u76 Z808 76)⟩,⟨Z1128,Z2444,Z1128,Z1128⟩,⟨(R u62 (R u14 Z1510 14) 62),(R u124 (R u121 Z2974 121) 124),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 (R u14 Z1516 14) 62),(R u121 Z2982 121),(R u65 Z19 65)⟩,⟨(R u76 Z500 76),Z1799,Z3663,(R u76 Z500 76)⟩,⟨(R u76 Z821 76),(R Z2142 u58 58),Z3974,(R u76 Z821 76)⟩,⟨(R u85 Z1156 85),(R (R Z2461 u44 44) u64 64),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u63 Z1572 63),Z3321,(R u1 Z102 1)⟩,⟨(R u76 Z546 76),(R Z1866 u108 108),Z3735,(R u76 Z546 76)⟩,⟨(R Z934 u81 81),(R (R Z2221 u108 108) u123 123),Z4117,(R Z934 u81 81)⟩,⟨(R u57 Z1239 57),Z2591,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z178 76),Z1646,Z3508,(R u76 Z178 76)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u101 Z1937 101),Z3789,(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R Z988 u81 81),(R u62 (R u14 Z2345 14) 62),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1337 u92 92),Z2689,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1753,Z3574,(R u65 Z437 65)⟩,⟨Z775,Z2055,Z3874,Z775⟩,⟨(R u85 Z1060 85),(R u63 Z2398 63),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u21 Z1449 21),(R u57 Z2928 57),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1527,(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R u1 Z37 1)⟩,⟨Z524,Z1811,Z3707,Z524⟩,⟨Z896,(R Z2165 u108 108),(R (R Z4046 u56 56) u120 120),Z896⟩,⟨(R u85 Z1170 85),(R Z2486 u108 108),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1585,Z3327,(R u65 Z117 65)⟩,⟨Z555,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3759,Z555⟩,⟨Z945,(R u101 Z2304 101),(R (R Z4137 u56 56) u120 120),Z945⟩,⟨(R u121 Z1268 121),(R (R Z2618 u52 52) u59 59),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u76 Z185 76),(R Z1654 u92 92),Z3515,(R u76 Z185 76)⟩,⟨(R (R Z666 u69 69) u78 78),(R u101 Z1986 101),Z3820,(R (R Z666 u69 69) u78 78)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2356,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨Z1341,(R u62 Z2770 62),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z450 65),(R Z1760 u97 97),Z3579,(R u65 Z450 65)⟩,⟨(R u14 Z781 14),(R u57 Z2070 57),Z3879,(R u14 Z781 14)⟩,⟨(R u21 Z1078 21),Z2413,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u85 Z1487 85),(R u121 Z2934 121),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1556,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u65 Z63 65)⟩,⟨Z532,Z1818,Z3713,Z532⟩,⟨Z922,Z2170,Z4067,Z922⟩,⟨Z1193,(R u121 Z2516 121),Z1193,Z1193⟩⟩,⟨⟨(R u65 Z128 65),(R Z1603 u127 127),Z3337,(R u65 Z128 65)⟩,⟨Z564,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3769,Z564⟩,⟨Z968,(R u101 Z2317 101),Z968,Z968⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2644 u123 123),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1724,Z3525,(R (R Z295 u69 69) u78 78)⟩,⟨(R u14 Z694 14),(R u101 Z1997 101),Z3833,(R u14 Z694 14)⟩,⟨Z1027,(R (R Z2381 u78 78) u126 126),Z1027,Z1027⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R (R Z2803 u117 117) u120 120) u126 126),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z469,Z1770,Z3619,Z469⟩,⟨(R u14 Z792 14),(R u121 Z2093 121),Z3883,(R u14 Z792 14)⟩,⟨(R u85 Z1108 85),(R Z2429 u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1501,(R u121 Z2943 121),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z1562 63),(R u124 Z3309 124),(R u65 Z69 65)⟩,⟨(R u76 Z542 76),Z1850,Z3719,(R u76 Z542 76)⟩,⟨Z927,Z2214,(R (R Z4075 u56 56) u120 120),Z927⟩,⟨Z1219,(R (R Z2565 u52 52) u58 58),Z1219,Z1219⟩⟩,⟨⟨Z160,(R (R Z1629 u28 28) u64 64),Z3454,Z160⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 Z1932 101),Z3780,(R (R u76 Z613 76) u108 108)⟩,⟨Z980,(R u62 Z2332 62),Z980,Z980⟩,⟨(R (R Z1314 u28 28) u58 58),(R u124 Z2681 124),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z400,Z1732,Z3568,Z400⟩,⟨Z749,Z2026,Z3861,Z749⟩,⟨(R Z1040 u92 92),Z2389,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R (R Z2853 u117 117) u120 120) u127 127),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u76 Z488 76),(R Z1787 u33 33),Z3639,(R u76 Z488 76)⟩,⟨(R u76 Z809 76),(R u121 Z2106 121),Z3909,(R u76 Z809 76)⟩,⟨(R u21 Z1130 21),(R (R Z2456 u44 44) u64 64),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1511,(R u124 (R u121 Z2975 121) 124),Z1511,Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z1518 62),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u65 Z21 65)⟩,⟨(R u76 Z501 76),Z1800,Z3665,(R u76 Z501 76)⟩,⟨(R u76 Z822 76),(R (R Z2143 u44 44) u58 58),(R (R Z3977 u56 56) u120 120),(R u76 Z822 76)⟩,⟨(R u85 Z1166 85),Z2464,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1580,Z3322,(R u1 Z103 1)⟩,⟨(R u76 Z547 76),(R Z1868 u108 108),Z3739,(R u76 Z547 76)⟩,⟨Z936,(R Z2222 u123 123),(R (R Z4120 u56 56) u120 120),Z936⟩,⟨(R u57 Z1242 57),Z2592,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z181 76),Z1648,Z3509,(R u76 Z181 76)⟩,⟨(R u14 Z621 14),Z1957,Z3791,(R u14 Z621 14)⟩,⟨Z989,(R u62 Z2346 62),Z989,Z989⟩,⟨(R Z1338 u92 92),(R u124 Z2693 124),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),Z1754,Z3575,(R u65 Z441 65)⟩,⟨Z777,(R Z2061 u120 120),Z3875,Z777⟩,⟨(R u85 Z1062 85),(R u63 Z2399 63),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u85 Z1475 85),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1537,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u1 Z39 1)⟩,⟨Z528,(R Z1813 u97 97),Z3708,Z528⟩,⟨Z898,(R Z2166 u108 108),Z4054,Z898⟩,⟨Z1180,(R Z2487 u108 108),Z1180,Z1180⟩⟩,⟨⟨(R u65 Z118 65),Z1587,Z3328,(R u65 Z118 65)⟩,⟨Z556,(R u101 Z1889 101),Z3760,Z556⟩,⟨Z954,(R u101 Z2311 101),(R (R Z4144 u56 56) u120 120),Z954⟩,⟨(R u121 Z1271 121),Z2630,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u76 Z187 76),(R Z1657 u92 92),Z3517,(R u76 Z187 76)⟩,⟨(R (R Z668 u69 69) u78 78),(R u101 Z1987 101),Z3823,(R (R Z668 u69 69) u78 78)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2366,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1353,(R u62 Z2771 62),Z1353,Z1353⟩⟩,⟨⟨Z455,(R Z1761 u97 97),Z3614,Z455⟩,⟨Z785,(R u57 Z2074 57),Z3880,Z785⟩,⟨(R u21 Z1085 21),Z2415,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u85 Z1488 85),(R u121 Z2940 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z1557 63),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z64 65)⟩,⟨(R Z534 u12 12),Z1822,Z3715,(R Z534 u12 12)⟩,⟨Z923,(R (R Z2191 u44 44) u59 59),Z4068,Z923⟩,⟨Z1199,Z2541,Z1199,Z1199⟩⟩,⟨⟨(R u65 Z129 65),(R Z1605 u127 127),Z3339,(R u65 Z129 65)⟩,⟨(R u76 Z592 76),(R u37 Z1907 37),Z3774,(R u76 Z592 76)⟩,⟨Z969,(R u101 Z2320 101),Z969,Z969⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2646 u123 123),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z308,Z1726,Z3563,Z308⟩,⟨(R u14 Z697 14),Z2016,Z3835,(R u14 Z697 14)⟩,⟨Z1031,Z2382,Z1031,Z1031⟩,⟨(R (R Z1366 u28 28) u59 59),(R u63 Z2823 63),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u14 Z476 14),Z1773,Z3620,(R u14 Z476 14)⟩,⟨(R u14 Z793 14),(R u121 Z2096 121),Z3885,(R u14 Z793 14)⟩,⟨(R u85 Z1109 85),(R Z2432 u127 127),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u62 Z1504 62),(R u121 Z2944 121),(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z1563 63),(R (R (R Z3314 u120 120) u126 126) u127 127),(R u65 Z70 65)⟩,⟨(R u76 Z543 76),Z1854,Z3721,(R u76 Z543 76)⟩,⟨Z929,(R (R Z2217 u108 108) u123 123),Z4107,Z929⟩,⟨Z1222,Z2583,Z1222,Z1222⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1631 u28 28) u64 64),Z3458,(R u76 Z172 76)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u101 Z1933 101),Z3783,(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z982,(R u62 (R u14 Z2339 14) 62),Z982,Z982⟩,⟨Z1319,(R u124 Z2682 124),Z1319,Z1319⟩⟩,⟨⟨(R u1 Z408 1),(R Z1734 u33 33),Z3569,(R u1 Z408 1)⟩,⟨Z760,Z2029,Z3866,Z760⟩,⟨(R Z1041 u92 92),(R u63 Z2390 63),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R (R Z2856 u117 117) u120 120) u127 127),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u76 Z489 76),Z1796,Z3645,(R u76 Z489 76)⟩,⟨(R u76 Z810 76),(R (R Z2138 u44 44) u58 58),(R (R Z3914 u56 56) u120 120),(R u76 Z810 76)⟩,⟨(R u21 Z1131 21),(R (R Z2458 u44 44) u64 64),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u14 Z1512 14),(R u124 (R u121 Z2976 121) 124),(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 (R u14 Z1519 14) 62),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R u65 Z25 65)⟩,⟨Z505,Z1808,Z3668,Z505⟩,⟨Z883,Z2161,Z4019,Z883⟩,⟨(R u85 Z1167 85),Z2471,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1582,Z3323,(R u65 Z115 65)⟩,⟨(R u76 Z548 76),(R Z1869 u108 108),Z3756,(R u76 Z548 76)⟩,⟨Z941,(R u37 Z2278 37),(R (R Z4129 u56 56) u120 120),Z941⟩,⟨(R u57 Z1251 57),Z2594,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u76 Z182 76),Z1652,Z3510,(R u76 Z182 76)⟩,⟨(R u14 Z622 14),(R u37 Z1970 37),Z3810,(R u14 Z622 14)⟩,⟨Z990,(R u62 (R u14 Z2348 14) 62),Z990,Z990⟩,⟨Z1339,(R Z2696 u120 120),Z1339,Z1339⟩⟩,⟨⟨(R u65 Z446 65),Z1755,Z3577,(R u65 Z446 65)⟩,⟨(R u14 Z779 14),Z2064,Z3876,(R u14 Z779 14)⟩,⟨(R u85 Z1066 85),(R u63 Z2401 63),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),(R u121 Z2932 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1550 u78 78) u126 126),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u1 Z43 1)⟩,⟨Z529,(R Z1814 u97 97),Z3710,Z529⟩,⟨Z899,(R Z2167 u108 108),Z4058,Z899⟩,⟨Z1182,(R u57 Z2490 57),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z126 65),Z1591,Z3331,(R u65 Z126 65)⟩,⟨Z557,(R u101 Z1891 101),Z3763,Z557⟩,⟨Z956,(R u101 Z2313 101),(R (R Z4150 u56 56) u120 120),Z956⟩,⟨(R u121 Z1277 121),(R Z2641 u123 123),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z190,Z1712,Z3521,Z190⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1995 101),Z3825,(R (R Z669 u69 69) u78 78)⟩,⟨Z1018,(R (R Z2378 u78 78) u126 126),Z1018,Z1018⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z2776 u53 53) u56 56),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z459,(R Z1763 u97 97),Z3615,Z459⟩,⟨Z787,(R u57 Z2076 57),Z3881,Z787⟩,⟨(R u85 Z1103 85),Z2421,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1496,(R u121 Z2941 121),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1559,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z65 65)⟩,⟨(R u76 Z539 76),(R (R Z1842 u44 44) u52 52),Z3716,(R u76 Z539 76)⟩,⟨Z924,(R (R Z2193 u44 44) u59 59),Z4069,Z924⟩,⟨Z1213,(R (R Z2562 u52 52) u58 58),Z1213,Z1213⟩⟩,⟨⟨(R u65 Z130 65),Z1606,Z3341,(R u65 Z130 65)⟩,⟨(R u76 Z596 76),(R u37 Z1911 37),Z3776,(R u76 Z596 76)⟩,⟨Z970,Z2325,Z970,Z970⟩,⟨(R (R Z1312 u28 28) u58 58),(R u124 Z2675 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z309,Z1727,Z3564,Z309⟩,⟨Z731,Z2020,Z3841,Z731⟩,⟨(R Z1036 u92 92),(R u63 Z2385 63),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1367 u59 59),(R u63 Z2824 63),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u14 Z478 14),Z1774,Z3632,(R u14 Z478 14)⟩,⟨Z797,(R u121 Z2100 121),Z3886,Z797⟩,⟨(R u85 Z1111 85),Z2435,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u62 Z1507 62),(R (R u121 Z2945 121) u123 123),(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z1566 63),Z3317,(R u65 Z71 65)⟩,⟨(R u76 Z544 76),Z1860,Z3722,(R u76 Z544 76)⟩,⟨(R Z930 u81 81),(R (R Z2219 u108 108) u123 123),(R (R Z4110 u56 56) u120 120),(R Z930 u81 81)⟩,⟨(R Z1231 u120 120),Z2588,(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1632 u28 28) u64 64),Z3463,(R u76 Z175 76)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u101 Z1934 101),Z3784,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z983 u81 81),(R u62 Z2341 62),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1335 u92 92),(R u124 Z2687 124),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨(R u1 Z411 1),Z1749,Z3570,(R u1 Z411 1)⟩,⟨Z771,Z2042,Z3868,Z771⟩,⟨(R u21 Z1044 21),(R u63 Z2392 63),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u57 Z2926 57),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z495,Z1797,Z3653,Z495⟩,⟨Z811,(R (R Z2140 u44 44) u58 58),Z3970,Z811⟩,⟨(R u21 Z1133 21),(R Z2459 u64 64),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u62 Z1513 62),(R u121 Z2980 121),(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2678442 ok2678442)
