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
private def s2676382 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15436284006) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 47834058006599) (lf 15638241481)) (node (node (lf 3020038157) (lf 12080144436) (lf 3020038157) (lf 3020038157)) (lf 8707709976289488437388) (lf 15906480269) (lf 16443547829)) (node (node (lf 10256632915856606773254) (lf 16644735060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1098981675319574676) (lf 1098995421161226388) (lf 3473717)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 123710025162959) (lf 3359079))) (node (node (node (lf 2483200005) (lf 125354929586206) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 8486466157489772093634) (lf 1925347)) (node (node (lf 927828394321764486) (lf 117659958689846) (lf 927828394321764486) (lf 927828394321764486)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 25636356158)) (node (node (lf 118209782210711) (lf 2031723) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 12765570287955625000986) (lf 3547567)) (node (lf 106113677910169) (lf 1441187618913386528) (lf 141302345490653) (lf 3506547))) (node (node (node (lf 2617434119) (lf 13423108168) (lf 2617434119) (lf 2617434119)) (lf 1044928033423917192) (lf 1044949476249747652) (lf 1076488969238724782)) (node (node (lf 12013707411) (lf 16644571200) (lf 12013707411) (lf 12013707411)) (lf 106114751766673) (lf 14027432137) (lf 3449251)) (node (lf 2080595987) (lf 4362575931) (lf 53332555767885) (lf 3457359)) (node (lf 811043) (lf 680003) (lf 59930162520133) (lf 3473791))) (node (node (node (lf 40134925950981) (lf 98967321215016) (lf 40134925950981) (lf 40134925950981)) (lf 3288703013) (lf 1679437) (lf 811059)) (node (node (lf 117108257235091) (lf 2031683) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 14698586323) (lf 3309863)) (node (lf 34636831121431) (lf 103916332548268) (lf 123160135106764) (lf 3318163)) (node (lf 99517145063557) (lf 97926681115943859833552900) (lf 1612349146650951718) (lf 15771762704)))) (node (node (node (node (lf 1597573) (lf 10603487262) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 56629748359175) (lf 128108474212521)) (node (node (lf 112711552868493) (lf 117659824472116) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 6375989319) (lf 17181909236)) (node (node (lf 118207768879251) (lf 15772336214) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 1540282755446358086) (lf 3408183)) (node (lf 1318945) (lf 105015911309471) (lf 122609976598687) (lf 3506535))) (node (node (node (lf 11074084997) (lf 11274616867) (lf 11074084997) (lf 11074084997)) (lf 1333091880732508168) (lf 8486466157489704943750) (lf 7315693613)) (node (node (lf 26940249612297) (lf 15772074038) (lf 26940249612297) (lf 26940249612297)) (lf 35737416605737) (lf 53331750395977) (lf 141303956119745)) (node (lf 7896026205551422750854) (lf 4228341787) (lf 14967070931) (lf 3342661)) (node (lf 123708011454623) (lf 141300197744801) (lf 1153045214564942032) (lf 3187075))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 1044949476249731208) (lf 17248936113)) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (lf 12953460905) (lf 15101206729) (lf 3178765)) (node (lf 102265185853586) (lf 35738221977645) (lf 6510321741) (lf 3424597)) (node (lf 1859747) (lf 1728707) (lf 1603336999258325028) (lf 86871082516496))) (node (node (node (lf 92919001325703) (lf 13087604776) (lf 92919001325703) (lf 92919001325703)) (lf 3020201997) (lf 5436448781) (lf 2007267)) (node (node (lf 117110136316053) (lf 123158724870216) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 14698569875) (lf 3457321)) (node (lf 86441664369572614550798350) (lf 35738356211759) (lf 53332690001999) (lf 3490145)) (node (lf 125906229436549) (lf 125908377215173) (lf 1071984270166999206) (lf 1335448)))) (node (node (node (node (lf 1335443) (lf 100066161770526) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 118211393167559) (lf 136904835670185)) (node (node (lf 17043571204103) (lf 12080472116) (lf 17043571204103) (lf 17043571204103)) (lf 12819243183) (lf 14027448519) (lf 138004414546106)) (node (node (lf 100615582834823) (lf 15033262176) (lf 100615582834823) (lf 100615582834823)) (lf 1396146124410372118) (lf 12617996332616565440534) (lf 3522871)) (node (lf 35736342749201) (lf 860289795624386718) (lf 1843297) (lf 3342701))) (node (node (node (lf 13221601413) (lf 12214255651) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 12101424440460528091144) (lf 15906480301)) (node (node (lf 7674638247921714299016) (lf 109964048269376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 12396644407632502292496) (lf 3195139)) (node (lf 88520954912905) (lf 16845873339) (lf 9224371956933029675162) (lf 3424585)) (node (lf 123708011454609) (lf 869299194305052832) (lf 1153045214564843680) (lf 3416479))) (node (node (node (lf 11208351879) (lf 15302156388) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 1794253) (lf 15638077617)) (node (node (lf 3556941843) (lf 15033983072) (lf 3556941843) (lf 3556941843)) (lf 1466419) (lf 1728595) (lf 3490077)) (node (lf 981886983952621714) (lf 4362575917) (lf 761941) (lf 3359063)) (node (lf 29139809902597) (lf 55530505183301) (lf 8707908163813707907236) (lf 100065222246416))) (node (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 12685025453) (lf 14027432133) (lf 1859795)) (node (node (lf 954862087049461892) (lf 15772221512) (lf 954862087049461892) (lf 954862087049461892)) (lf 1387141674136125476) (lf 1531274456545771540) (lf 3244331)) (node (lf 122608365609119) (lf 4362592287) (lf 6510338079) (lf 3228003)) (node (lf 1368103) (lf 117111747289221) (lf 128108608659657) (lf 12886147136)))) (node (node (node (node (lf 1409359877) (lf 109961766567966) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 127007083520135) (lf 909419)) (node (node (lf 96217938927759) (lf 12214362166) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 13893165199) (lf 208914457788476)) (node (node (lf 118208171532435) (lf 15772450916) (lf 118208171532435) (lf 118208171532435)) (lf 104465887019174) (lf 122060220711062) (lf 3375425)) (node (lf 6509830161) (lf 1441187619047702576) (lf 12986944728738600452128) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 1597475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447385737) (lf 114912455614661) (lf 7449927727)) (node (node (lf 1543675923) (lf 125357211287616) (lf 1543675923) (lf 1543675923)) (lf 11879702673) (lf 15101206735) (lf 3293443)) (node (lf 84122707067016) (lf 16845856923) (lf 6510321755) (lf 3195211)) (node (lf 1335331) (lf 1153027620096835744) (lf 106993846205060452603936802) (lf 3359103))) (node (node (node (lf 13356032135) (lf 1335403) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 1925327) (lf 1153052362329948336)) (node (node (lf 5704425477) (lf 15436636262) (lf 5704425477) (lf 5704425477)) (lf 3959873587) (lf 6107619411) (lf 3522847)) (node (lf 6241394709) (lf 499757) (lf 1008927827197329612) (lf 3490135)) (node (lf 88255274378863047984037892) (lf 55531042086981) (lf 1892455) (lf 109960827043856))) (node (node (node (lf 110511187435657) (lf 15771959336) (lf 110511187435657) (lf 110511187435657)) (lf 15906218149) (lf 15906480325) (lf 16712114405)) (node (node (lf 30238650327047) (lf 125358553464916) (lf 30238650327047) (lf 30238650327047)) (lf 1387141674136010772) (lf 121510330671253) (lf 3227955)) (node (lf 122606218043535) (lf 4228309039) (lf 6376054815) (lf 3424613)) (node (lf 56628540153895) (lf 8412634141899923931268) (lf 15638257833) (lf 14228324436))))) (node (node (node (node (node (lf 1106053) (lf 1245291) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 56630151028807) (lf 15638241449)) (node (node (lf 5167521805) (lf 13087703092) (lf 5167521805) (lf 5167521805)) (lf 1433647) (lf 1695823) (lf 16443416757)) (node (node (lf 10256777031044682629126) (lf 123159664394326) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1098977826827436180) (lf 9003002017000365523092) (lf 3506485)) (node (lf 8191210140627843104910) (lf 106115691372719) (lf 123710025162911) (lf 3408231))) (node (node (node (lf 4630683653) (lf 126454441230366) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 7896134315035445444742) (lf 2056427)) (node (node (lf 927837190414786694) (lf 123157516910646) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 1712209) (lf 210014103650366)) (node (node (lf 118209782145159) (lf 2031851) (lf 118209782145159) (lf 118209782145159)) (lf 4228358203) (lf 14967087323) (lf 3178821)) (node (lf 123705863954585) (lf 141300197744829) (lf 123710025212065) (lf 3539315))) (node (node (node (lf 4764917767) (lf 14227767331) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957384) (lf 936859236700815496) (lf 17248936173)) (node (node (lf 14161191059) (lf 13422362691) (lf 14161191059) (lf 14161191059)) (lf 12953460909) (lf 15101206733) (lf 3514795)) (node (lf 3959676955) (lf 4362575931) (lf 6510321749) (lf 3178833)) (node (lf 1351843) (lf 811075) (lf 59930162520101) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 100066832859176) (lf 40134926016521) (lf 40134926016521)) (lf 4094042157) (lf 5436448837) (lf 679987)) (node (node (lf 117110136283283) (lf 2031811) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 14295916691) (lf 3375401)) (node (lf 34636696870935) (lf 1564735) (lf 1826911) (lf 3375457)) (node (lf 125906229469349) (lf 117111747322053) (lf 128108608413863) (lf 16644177936)))) (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 56630687948871) (lf 16712016073)) (node (node (lf 112161729937549) (lf 123157382692916) (lf 112161729937549) (lf 112161729937549)) (lf 4228243495) (lf 7449731143) (lf 16712106216)) (node (node (lf 87421443301511) (lf 16644751446) (lf 87421443301511) (lf 87421443301511)) (lf 34638307680279) (lf 1540282755446358038) (lf 3424567)) (node (lf 2214846481) (lf 105015642808479) (lf 1008928926708973774) (lf 3539303))) (node (node (node (lf 13221568645) (lf 11275624488) (lf 13221568645) (lf 13221568645)) (lf 1333091880732491784) (lf 1646665) (lf 13429720636300764741676)) (node (node (lf 44533509398537) (lf 16644489270) (lf 44533509398537) (lf 44533509398537)) (lf 35737416605713) (lf 53331750395921) (lf 17248821441)) (node (lf 88520954929301) (lf 11584834534455804051482) (lf 16846151899) (lf 3211591)) (node (lf 106113677861009) (lf 106115557105825) (lf 1013431976714698912) (lf 3219847))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 12175328519692063703106) (lf 17248919729)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 11879653521) (lf 123709085524113) (lf 3211543)) (node (lf 119857371898002) (lf 4362575925) (lf 794717) (lf 3473749)) (node (lf 1351717) (lf 1859779) (lf 128108474179749) (lf 10939924496))) (node (node (node (lf 110511187370119) (lf 109962437656616) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 7315497029) (lf 2007251)) (node (node (lf 117110136283269) (lf 125357748158536) (lf 117110136283269) (lf 117110136283269)) (lf 33538661834773) (lf 8043744303020015894674) (lf 3522857)) (node (lf 86441664369572614550765582) (lf 35738356211743) (lf 6510338135) (lf 3514795)) (node (lf 6641602578041397330052) (lf 117111478853765) (lf 1044962122311188646) (lf 11275534376)))) (node (node (node (node (lf 1597587) (lf 105563719991326) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 127007486189767) (lf 9150634525732254580904)) (node (node (lf 25840603766799) (lf 15772057652) (lf 25840603766799) (lf 25840603766799)) (lf 16040468655) (lf 14966989007) (lf 25502253148)) (node (node (lf 118207768879239) (lf 15772418144) (lf 118207768879239) (lf 118207768879239)) (lf 1396149973036613654) (lf 122060220809414) (lf 3359035)) (node (lf 53328528793617) (lf 1581121) (lf 53332689952801) (lf 3211631))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 1477220814650114056) (lf 1067481769849749676)) (node (node (lf 7674638256168252850316) (lf 116561118134336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702697) (lf 123709085573321) (lf 3227907)) (node (lf 720660063086346376) (lf 12819325083) (lf 1810525) (lf 3457353)) (node (lf 864779649745617040) (lf 1153027620231151792) (lf 1153045214430625952) (lf 3441021))) (node (node (node (lf 13355835527) (lf 15435874339) (lf 13355835527) (lf 13355835527)) (lf 1433763) (lf 1925325) (lf 1153052362330144976)) (node (node (lf 5704425491) (lf 15301640259) (lf 5704425491) (lf 5704425491)) (lf 3691421747) (lf 5839167571) (lf 3522845)) (node (lf 6241394715) (lf 532541) (lf 761933) (lf 3408215)) (node (lf 55528894308389) (lf 55531042054213) (lf 9003056068993060733092) (lf 105562780467216))) (node (node (node (lf 110511187370117) (lf 125355600674856) (lf 110511187370117) (lf 110511187370117)) (lf 15906250925) (lf 14832771277) (lf 1859763)) (node (node (lf 1237015) (lf 16644636744) (lf 1237015) (lf 1237015)) (lf 1387141674136125460) (lf 1531270608053633044) (lf 3309867)) (node (lf 105014032031895) (lf 34638576148511) (lf 6376087639) (lf 3342691)) (node (lf 30239724216359) (lf 125907840311429) (lf 128108608659625) (lf 1245251)))) (node (node (node (node (lf 4630585349) (lf 116558836432926) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 127008023109831) (lf 876643)) (node (node (lf 113810124972175) (lf 13087719478) (lf 113810124972175) (lf 113810124972175)) (lf 12819226767) (lf 16040845519) (lf 208914457788476)) (node (node (lf 118209782145171) (lf 16644866148) (lf 118209782145171) (lf 118209782145171)) (lf 104465887019158) (lf 999917328870719638) (lf 3408193)) (node (lf 6510092321) (lf 1441187619047702560) (lf 1585320401457250336) (lf 3359091))) (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 128104984289417) (lf 128106595147973) (lf 13503516619794991923246)) (node (node (lf 1812111379) (lf 126456722931776) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 123709085573265) (lf 3326211)) (node (lf 87971199107208) (lf 9224227824150620029082) (lf 6241869909) (lf 3244363)) (node (lf 303139) (lf 1597507) (lf 15504023779) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 1925283) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925307) (lf 1794243) (lf 1153052362061512880)) (node (node (lf 5704687637) (lf 1925187) (lf 5704687637) (lf 5704687637)) (lf 3691405331) (lf 5839151123) (lf 3178789)) (node (lf 10478164998020239933460) (lf 106115557187765) (lf 123160135155924) (lf 3539287)) (node (lf 99517413531813) (lf 55531042021381) (lf 1612349146651181126) (lf 116557896908816))) (node (node (node (lf 110512261243017) (lf 16644374568) (lf 110512261243017) (lf 110512261243017)) (lf 12684992653) (lf 13758931085) (lf 16712114389)) (node (node (lf 47830836371463) (lf 126458065109076) (lf 47830836371463) (lf 47830836371463)) (lf 134702859460773) (lf 1098999269653364932) (lf 3375413)) (node (lf 122608365592727) (lf 4228309023) (lf 6375989279) (lf 3457381)) (node (lf 56627600613383) (lf 8412670170696942895236) (lf 136904835915977) (lf 14362542166))))) (node (node (node (node (node (lf 1204357) (lf 1925272) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 56630687899719) (lf 136904835899593)) (node (node (lf 9887797121270329483268) (lf 109963242962996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 5436465223) (lf 140754200461544)) (node (node (lf 87421443301523) (lf 125358687682646) (lf 87421443301523) (lf 87421443301523)) (lf 9002857884217955877012) (lf 1098999269653250196) (lf 3522869)) (node (lf 8191210140627843072142) (lf 106115691372703) (lf 123710025097375) (lf 3424615))) (node (node (node (lf 9463472261) (lf 15771877406) (lf 9463472261) (lf 9463472261)) (lf 1333091880732508196) (lf 8486430125394151096454) (lf 1941613)) (node (node (lf 927837191354310790) (lf 125356540198966) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416622121) (lf 53331750412361) (lf 17249018081)) (node (lf 6715326495144419672198) (lf 4094124083) (lf 16846135515) (lf 3227973)) (node (lf 106113677910161) (lf 106115691323553) (lf 141302345490641) (lf 3252619))) (node (node (node (lf 4765048839) (lf 14228414548) (lf 4765048839) (lf 4765048839)) (lf 1044931881915941000) (lf 1044945627757707400) (lf 16040960209)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 123709085556881) (lf 3547567)) (node (lf 6107160603) (lf 4094124085) (lf 6510321749) (lf 3375445)) (node (lf 1368227) (lf 1614019) (lf 1603340847750594628) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 105564391079976) (lf 84122371432583) (lf 84122371432583)) (lf 3288702989) (lf 6241787981) (lf 203416228479026)) (node (node (lf 99516071190661) (lf 116561655005256) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 14698602707) (lf 3408169)) (node (lf 52228882915351) (lf 35738356244535) (lf 53332690034775) (lf 3408225)) (node (lf 99517413499013) (lf 125907840344261) (lf 131407143297191) (lf 10604445726)))) (node (node (node (node (lf 1335431) (lf 92369580261406) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 56630687883271) (lf 16712016041)) (node (node (lf 112161729912964) (lf 125356405981236) (lf 112161729912964) (lf 112161729912964)) (lf 7449600047) (lf 7449862223) (lf 17181909224)) (node (node (lf 100615985504407) (lf 125359358771296) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973036711974) (lf 1540278906820018198) (lf 3473719)) (node (lf 4362346527) (lf 864796144299327662) (lf 1008928926708908190) (lf 3178861))) (node (node (node (lf 10000375941) (lf 12080021539) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 40136939708425) (lf 15906676941)) (node (node (lf 6493974569610265067656) (lf 12885450816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 53331750363153) (lf 3162371)) (node (lf 84122774184073) (lf 12819341499) (lf 14967070875) (lf 3375433)) (node (lf 123705863905425) (lf 141300197728433) (lf 1153045214564941984) (lf 3375485))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 1695949) (lf 17248886993)) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460881) (lf 14027399313) (lf 3277079)) (node (lf 119859250970779) (lf 4362575925) (lf 6241820749) (lf 3490133)) (node (lf 29140078370853) (lf 1613893) (lf 9003074085041039229124) (lf 92368640737296))) (node (node (node (lf 84122371432581) (lf 116559507521576) (lf 84122371432581) (lf 84122371432581)) (lf 7315234829) (lf 5167947789) (lf 2007219)) (node (node (lf 810731505810817156) (lf 126457259802696) (lf 810731505810817156) (lf 810731505810817156)) (lf 29140480991253) (lf 1744981) (lf 3162411)) (node (lf 88521357615255) (lf 4362592311) (lf 53332690001951) (lf 3539297)) (node (lf 8412490009117514285188) (lf 125907571875973) (lf 15638257893) (lf 12080840756)))) (node (node (node (node (lf 873787397950718084) (lf 10603749406) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707362447522) (lf 127008023060679) (lf 1925227)) (node (node (lf 43432789811215) (lf 16644472884) (lf 43432789811215) (lf 43432789811215)) (lf 12819226791) (lf 14966972615) (lf 25502253116)) (node (node (lf 118209782161559) (lf 16644833376) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579116744491030) (lf 122060220809366) (lf 3391803)) (node (lf 53330676293663) (lf 35738356260897) (lf 1585320401457348688) (lf 3285391))) (node (node (node (lf 13221666949) (lf 12885426211) (lf 13221666949) (lf 13221666949)) (lf 128104447402121) (lf 1477224663142154248) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 117660629778496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783057) (lf 14027448521) (lf 3252619)) (node (lf 720660063086346376) (lf 16845889723) (lf 53332555817045) (lf 3490121)) (node (lf 1008894837821472912) (lf 1153027620231151776) (lf 1859683) (lf 3506557))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 1695939) (lf 1153052362330144944)) (node (node (lf 46732801122323) (lf 15302418532) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 6107603027) (lf 3440927)) (node (lf 4093861909) (lf 4094074925) (lf 123709890978005) (lf 3424599)) (node (lf 55528088969221) (lf 46734143692805) (lf 9003074083391570215076) (lf 9664225296))) (node (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 12684992677) (lf 15906513101) (lf 1728691)) (node (node (lf 47830836371475) (lf 117661971955796) (lf 47830836371475) (lf 47830836371475)) (lf 1387137825643986964) (lf 12544200348022960848916) (lf 3326251)) (node (lf 122606218076311) (lf 4228341815) (lf 6376087583) (lf 3375461)) (node (lf 56628003282983) (lf 125908377182341) (lf 16712016103) (lf 1597592)))) (node (node (node (node (lf 2483134469) (lf 117658348077086) (lf 2483134469) (lf 2483134469)) (lf 26940786663461) (lf 118211393151111) (lf 1941739)) (node (node (lf 96217938911367) (lf 109963377180726) (lf 96217938911367) (lf 96217938911367)) (lf 16040583343) (lf 14966972559) (lf 25636487262)) (node (node (lf 100615985488007) (lf 15772467302) (lf 100615985488007) (lf 100615985488007)) (lf 100617260679318) (lf 1794139) (lf 3440961)) (node (lf 53330676293649) (lf 11806208975238779502624) (lf 1585320401323032608) (lf 3391859))) (node (node (node (lf 1543577607) (lf 1597603) (lf 1543577607) (lf 1543577607)) (lf 792726454291169416) (lf 110514274869385) (lf 16040911055)) (node (node (lf 10134659219) (lf 12885778496) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 14027448465) (lf 3350935)) (node (lf 87971199090824) (lf 1548349) (lf 6241869909) (lf 3293515)) (node (lf 319523) (lf 565315) (lf 8634112179769926238370) (lf 3408255))) (node (node (node (lf 1122313) (lf 2031651) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 1925339) (lf 1153051262549885104)) (node (node (lf 46732801122309) (lf 1597547) (lf 46732801122309) (lf 46732801122309)) (lf 92484965266054652776169490) (lf 6107586579) (lf 3227941)) (node (lf 10478164998020239884300) (lf 106115557138605) (lf 123160135155916) (lf 3391835)) (node (lf 95119098552453) (lf 97926090784102505085681668) (lf 1612349146651181094) (lf 117657408552976))) (node (node (node (lf 7379454313395251101828) (lf 100067638165556) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 15906611405) (lf 16712114357)) (node (node (lf 47832447049751) (lf 14227955796) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 990909030104334484) (lf 3391797)) (node (lf 7010483411371519295630) (lf 4228243487) (lf 123710025195735) (lf 3506533)) (node (lf 56628540203047) (lf 8412670172895966150788) (lf 136904835915945) (lf 15033630816))))) (node (node (node (node (node (lf 1335429) (lf 2031768) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 47833655336967) (lf 136904835899561)) (node (node (lf 95117487743109) (lf 116560312827956) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 7449747535) (lf 140754200461544)) (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 1098981675319459988) (lf 1761367) (lf 3359031)) (node (lf 8191210140077751713934) (lf 106115691307167) (lf 122610245099679) (lf 3457383))) (node (node (node (lf 10000343173) (lf 16644292638) (lf 10000343173) (lf 10000343173)) (lf 1333088032240467976) (lf 8486466154191170060422) (lf 7315693645)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 53331750412305) (lf 17249018049)) (node (lf 7895918115861830975622) (lf 4228341811) (lf 14832853147) (lf 3293509)) (node (lf 123705863954577) (lf 141300197744817) (lf 141302345474257) (lf 3449251))) (node (node (node (lf 9597689991) (lf 14362001443) (lf 9597689991) (lf 9597689991)) (lf 385069) (lf 1044949476249747592) (lf 17248936145)) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 14027432081) (lf 3383707)) (node (lf 102815008776339) (lf 499771) (lf 6510321741) (lf 3391829)) (node (lf 1466531) (lf 1630403) (lf 1603340847750594596) (lf 10201726992))) (node (node (node (lf 110510650499207) (lf 11274838056) (lf 110510650499207) (lf 110510650499207)) (lf 7315267629) (lf 7315529805) (lf 2056437)) (node (node (lf 117108257235077) (lf 117661166649416) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 14430134419) (lf 3424553)) (node (lf 86441664369572614550798358) (lf 4362592315) (lf 6510338139) (lf 3440993)) (node (lf 125906229502117) (lf 112713432342661) (lf 1071984270166999238) (lf 1245219)))) (node (node (node (node (lf 1597575) (lf 98966650126366) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 98531217821735768159698950) (lf 15638012073)) (node (node (lf 1171471) (lf 126455917625396) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 100949364644900102929432590) (lf 16846119099)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973036711958) (lf 1540282755446259734) (lf 3506487)) (node (lf 6509830175) (lf 864796144299262110) (lf 1004422578034032798) (lf 3309933))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 1477224663142154308) (lf 15906676909)) (node (node (lf 7674566190327676371080) (lf 13087801408) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215908654132681342992) (lf 12396576851988690042896) (lf 3187075)) (node (lf 88520954929289) (lf 12685107355) (lf 14698569883) (lf 3408201)) (node (lf 123708011454617) (lf 141300197728417) (lf 9445746397716005126304) (lf 3391869))) (node (node (node (lf 10134610055) (lf 15301640227) (lf 10134610055) (lf 10134610055)) (lf 1532077) (lf 1679555) (lf 17248886961)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 7084346957107568115856) (lf 15101206673) (lf 3440925)) (node (lf 119859250946194) (lf 4362575917) (lf 6241820749) (lf 3539285)) (node (lf 55528357437477) (lf 46734412161093) (lf 9003074085041039229092) (lf 98965710602256))) (node (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (lf 11879686309) (lf 7315628109) (lf 2056419)) (node (node (lf 954846693886673028) (lf 13422649416) (lf 954846693886673028) (lf 954846693886673028)) (lf 33538661720085) (lf 1531274456545771588) (lf 3195179)) (node (lf 105014166282395) (lf 4362592303) (lf 6510338127) (lf 3195235)) (node (lf 8412526040113556504708) (lf 125908377247941) (lf 136904835916005) (lf 12215058486)))) (node (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 118210990497927) (lf 893035)) (node (node (lf 87420906365063) (lf 105565330604086) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 16040714439) (lf 25502122044)) (node (node (lf 100615985488019) (lf 15301697636) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841255) (lf 118211594469526) (lf 3522875)) (node (lf 4362346513) (lf 11806208975238779502624) (lf 1585320401457348640) (lf 3342703))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (lf 97318121808009) (lf 1477224663142137864) (lf 7449927759)) (node (node (lf 7674638256168252833928) (lf 123158187999296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 114912858284177) (lf 3260675)) (node (lf 87971199107220) (lf 12550824091) (lf 6510321755) (lf 3162443)) (node (lf 1008911880453079184) (lf 1153027620231053472) (lf 6913040483) (lf 3539325))) (node (node (node (lf 13355901063) (lf 1925155) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 1794255) (lf 1071986469257216176)) (node (node (lf 3556941829) (lf 15435874371) (lf 3556941829) (lf 3556941829)) (lf 3557187603) (lf 5704933395) (lf 3490079)) (node (lf 4093911061) (lf 499765) (lf 123709890928845) (lf 3473751)) (node (lf 55528894341157) (lf 55530236715013) (lf 9003074085041038983332) (lf 13087408144))) (node (node (node (lf 92919001391241) (lf 11275165736) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 14832738501) (lf 1126034062429536434)) (node (node (lf 47832446984211) (lf 123159530176596) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 1531274456545656852) (lf 3178801)) (node (lf 105014031999119) (lf 4228341791) (lf 6376054863) (lf 3391845)) (node (lf 30239321546759) (lf 7822338331541218279556) (lf 15638257865) (lf 13423018056)))) (node (node (node (node (lf 4630618117) (lf 123155906297886) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 127008023044231) (lf 1958123)) (node (node (lf 113810124955783) (lf 116560447045686) (lf 113810124955783) (lf 113810124955783)) (lf 16040452239) (lf 16040714383) (lf 25636487230)) (node (node (lf 118208171532423) (lf 16644882534) (lf 118208171532423) (lf 118208171532423)) (lf 104465886920854) (lf 6376104027) (lf 3522881)) (node (lf 88521357598865) (lf 1441187619047604256) (lf 123710025212113) (lf 3424627))) (node (node (node (lf 4764803079) (lf 13422362659) (lf 4764803079) (lf 4764803079)) (lf 1044931881915957412) (lf 128106595147913) (lf 16040911023)) (node (node (lf 10403094675) (lf 15772155968) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 123709085556937) (lf 3416479)) (node (lf 1269787) (lf 35738222026805) (lf 761947) (lf 3342667)) (node (lf 417827) (lf 581699) (lf 1876069) (lf 3441023))) (node (node (node (lf 40134925950983) (lf 2031779) (lf 40134925950983) (lf 40134925950983)) (lf 1417261) (lf 1053962173398220994) (lf 811091)) (node (node (lf 99516071190675) (lf 1925315) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 14430150867) (lf 3309861)) (node (lf 1302559) (lf 105565801365676) (lf 121510666338508) (lf 3490139)) (node (lf 125905692598437) (lf 97926681079912863791333380) (lf 1612345298024710182) (lf 123154966773776))) (node (node (node (lf 1155085) (lf 105565196386356) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 14832738445) (lf 16443547861)) (node (node (lf 47832446984199) (lf 15772319828) (lf 47832446984199) (lf 47832446984199)) (lf 1098981675319574692) (lf 1098999269653364884) (lf 3424565)) (node (lf 8191075032088930599054) (lf 106115691405495) (lf 123710025195679) (lf 3539301)) (node (lf 56628540137479) (lf 1630279) (lf 16712016101) (lf 15302066276))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24960c6836b0735 0x1422493c4050a11 0xc1a205c40b0ad2 0xc6a17ec2fd0cda) (w 0xdec350430785be 0x24ae269850a9253 0x1d42496c7b10eed 0x24c6396892f8f76)) (q (w 0x24a2499c7bb0e0d 0x1ec43d749358ae2 0x1a4c49cc765126f 0x189c2a3893b8b2e) (w 0x174433485d6927b 0xde40f9830c8ba3 0x1b6c37881d90492 0x1ab435986af0d6a))) (q (q (w 0x2fc0a445d78002 0x1b043df86a08db7 0x21ea4a0c755127f 0x19403487e3055a) (w 0x16142bf845e9287 0x251e331850a928b 0x13f6282866b09f9 0x141607e82d3061d)) (q (w 0x1ee24a4c4d309e1 0x25363d6894b8f76 0x15e44a7c6970d42 0x414085801492a3) (w 0x255607e850c92a7 0x2504285495789a6 0x256626980fd0af2 0x256e2c084110a31)))) (q (q (q (w 0x257607583eb0a01 0x257e17382e5029d 0x9724b0c1a30275 0x4ea1c0c381070e) (w 0x16dc2ed43878342 0x259607484fe92c7 0x259e3a887bb0e89 0x245441381a91181)) (q (w 0x25ae3d8871a92d3 0x207a4b6c7ab0e71 0x4ec4b7c1af0342 0x25ce3dd876292e3) (w 0x259c27949758f72 0x1b1c3cd866492ef 0x25e633d86848f37 0x1a824bdc1a30269))) (q (q (w 0x1c644bec6c70f72 0x1bfe3d386fe92ff 0x204a4b8c971116d 0x4ec4b881af0346) (w 0x1e1c3cc875692e3 0x260e49986fa9303 0x17224c2c6110d19 0x1ec43a349878cbe)) (q (w 0x1d424c5c7651313 0x17aa4b9c50912e6 0x1dac3b4498d8416 0x263e4b586fc8ed3) (w 0x145a4c8c7690b31 0x6417a4993882a 0x265e3d38748932b 0x1d34361870305e9))))) (q (q (q (q (w 0x266e2c185149333 0x1d1c35f87650b39 0x267e1f184fa933b 0x14624b2c68312c9) (w 0xdb435049a1882e 0x26963dd87189347 0x1ee43638719073d 0x4063658100934f)) (q (w 0x1a324d4c9330e31 0x1b2c08149ab8c16 0x26b615d825c8d97 0xe7a4d7c3e309f9) (w 0x1c1c18649b186da 0x26d626485b29367 0x26de43680e910c1 0x24024dcc6110d15))) (q (q (w 0x1b424ddc89501d2 0x1d8439e46c38d86 0x1b46124844b0de6 0xc724dec68911e5) (w 0x19f444249bf8412 0x105c00a49c191e6 0x92435e86f49387 0x271633585168deb)) (q (w 0x272620b89c78d16 0xc7a4e5c4df09fd 0x17224e6c3850412 0x25d449449cf8cc2) (w 0x19b418e49298b32 0x1114238844693a3 0x2756137825c93a7 0x524ebc7b10df9)))) (q (q (q (w 0x1c0a471c85f11c6 0x13ca4ecc74d0ed6 0x1e643a549999332 0x276e2e484f30ef6) (w 0x16324eec4170a2d 0x26943dc49df8a5a 0xbdc33184f48f73 0x26764ce84f6934b)) (q (w 0x21fa3a6c76b0e99 0x270a4f0c88b035e 0x6bc45949c3878e 0xb2412249e391ee) (w 0x70c0e2824093cb 0x27a62be89a093cf 0x1e024f5c5830a31 0x27be3ba89ed8f76))) (q (q (w 0x177a4f8c6750639 0x2fc0be49f393de 0x1bce379824893eb 0x117a4fbc4970c81) (w 0x16cc24a852308ee 0x76c12249f98b62 0xac412142bb8576 0xb84094825d00aa)) (q (w 0xaee15d89e7018e 0x205e40588170029 0x27ee08781130212 0x212446689531039) (w 0x152c0ae49fd93f6 0x21144a9881a93ff 0xc7441949539192 0x332500c1c5038e)))))) (q (q (q (q (q (w 0xb241214a0382de 0x26a41cd4a058c1e 0x282637f87b2940f 0x1a5a505c7a70f65) (w 0x283e17c8a0d9412 0x1c6c508c36d0735 0xb4c17986fd0d7e 0x28562a586969427)) (q (w 0x1f7250bc5250ced 0x1e409a4a19855a 0x1b043d986969437 0xa8c0c483a0943b) (w 0x288603c813a943f 0xc34511c9330f59 0xd34512c36d0d2e 0x28a61b6830c944f))) (q (q (w 0xe6a515c6c70e0e 0x1a9c4594a2d8e32 0x28c634b8543145f 0x28ce1b68a070619) (w 0x28d60cd834b05a6 0xe6c4b5c96b0f5d 0x1bf43d886e4946f 0x28e606781388dfb)) (q (w 0x28ee37387a70e39 0x5f424a852d0b15 0x28ac38c4a3d830a 0x28fe1f485d29457) (w 0xbc2347c68f0ced 0x29061ab854b141a 0x1d44521c56b0a11 0x198c1794a458d8e)))) (q (q (q (w 0x29262f1868a948f 0x25b43c94a4b8cf6 0x1c2a4b6c63b0896 0x15ac49fc30d127e) (w 0x1e9c3aa4a4d86da 0x1424528c7bf149f 0x15ac52686631346 0x6541b8839e949b)) (q (w 0x1cc63d3873094a7 0x166c21a8a558ece 0x1efc3d3870a94af 0x296603187c68e17) (w 0x1bc452dc7a50d65 0x1e9c3734a5d8002 0x452d873a94bf 0x1b9c1114a5b8896))) (q (q (w 0x1a5a111c7670d82 0x1a5a373c6bf0f5e 0x29862ce87679272 0xc0a531c2d305e1) (w 0x29143a24a6585be 0x150c1e984ef148b 0x299e26986790ffe 0x29a63a387b10e5d)) (q (w 0x178c1ff8a670d15 0x26ca533ca4b0ff2 0x198418649b38d8e 0x29b6169830c94d7) (w 0x1a82537c1d30b91 0xccc1c64a7192ea 0x1aea539c18502fe 0xb8c06646bb8d7a))))) (q (q (q (q (w 0x1a9c51387f08d7b 0x197c2e24a7585a6 0x1afc3a3877709de 0xe2413a825c8eef) (w 0xb7c18383030602 0x1ebc1a9869694ef 0x29ee1a9839894f3 0x15c43e187690b29)) (q (w 0x1d942cb4a7d926a 0x1ebc0ca85710d7e 0xd3409086970fca 0x1a9c53a87f10fde) (w 0x19ac33e85150fda 0x299c3fd85431492 0x299e52587f903e2 0x1d6253ac92f0f59))) (q (q (w 0x2a063878a7f8ed6 0x892541c19b0b2d 0xb9412e4a8583a6 0x1a5c1ca86a0950f) (w 0x1d8c3d687bf0b2e 0x1d443aa86c70d82 0x15ac2a183958a12 0x1fec26986a70fe2)) (q (w 0xffc53387f7082a 0xe52363ca4b0ff2 0x2a0a1cac54309a6 0x1afc53c4a678a86) (w 0x150c2b18a670eca 0x292c3fc86a70fe2 0xdb453646bf8d8e 0x292e1b6893e8d8f)))) (q (q (q (w 0x299e2a280db09e1 0x24fa53cc67d0d0d 0x1a32541c57106f6 0x1afe35f8a898bc6) (w 0x1a5a545c0db09ed 0x25cc2cb4a8d8f5a 0x2a3e33184ee92e7 0x2a4645c83d31161)) (q (w 0x1422549c6790d09 0x28dc34b4a9589a6 0x2a5e4c7839a946f 0x1d9c2cb4a9985e6) (w 0x196c13986529537 0x1a52139c6530c66 0x2a761a683a112d6 0x165a54fca810621))) (q (q (w 0x1dac39a4aa18a96 0x2a8e1e984ee8e6b 0x13dc552c9970f65 0x1ad43598000954f) (w 0x1b043a484f08d67 0x1a5c17987b30cc6 0x19e42e646b5941a 0x134c52284f08d83)) (q (w 0xa5414783b29553 0x2ab60f882269557 0x195432d84750c65 0x15ac2b8881c88eb) (w 0x2ac60798312955f 0x2232347c4e50d1d 0x1e5a559c88507a6 0xf4c44e4ab58dea))))))) (q (q (q (q (q (q (w 0x2a1c18d4ab7914a 0xbfa55cc1c5041e 0xcd433b4abb85be 0x1bae36286ea957b) (w 0x21fa388c6c50e21 0xd8c34f4abf8d4e 0x1b1636287049583 0x922382c6a7112d)) (q (w 0x79c55d4a5d94ba 0x295652a859c9587 0x922562ca0d05e5 0x2a9427846f18de2) (w 0x1cec2254ac78d26 0x2b261ad825c8e77 0x1b92565c96b0d35 0xcc1804acd925a))) (q (q (w 0x2b4613a8300959f 0x165a399c7990e65 0x1ab40004ad38a8a 0x151455446ad8d5e) (w 0x2b562a284f08d5f 0x1ba256bc92f0df5 0x134c52146e98f32 0x2a7e54f850c95b3)) (q (w 0x21fc1cac56b0729 0x2b76373871a95b7 0xf342774a119422 0x2b862b5897295bf) (w 0xc42571c7630b2d 0x174a572c50d0cc6 0xdec4a84ae787ea 0x1c1c3a88ae495d3)))) (q (q (q (w 0x2bae2ae850295cb 0x89a576c66d0635 0x281c5364aef83a6 0x2bc62b18514940f) (w 0xc441b180f31479 0xb4418d4a3d861a 0x2bd61fa84fc95e7 0x21ba57bc5710d41)) (q (w 0x1ed434b4af98ad6 0x2bf63dd872c95f7 0x1a2a57fc06d015d 0xb4c5254b018cf6) (w 0x2c163dd86e29607 0xdec4ac47078e0e 0x2c1e0cf813a92b3 0x2c261ab80db1589))) (q (q (w 0x2c2e0678189026d 0x2c3616985431611 0xe1c109807b0845 0x28f407982970932) (w 0x1ec43dd870915ca 0x7140f887af0f5a 0x68402c83c707fe 0x28f41ab8a30947b)) (q (w 0x293454188b31036 0xb4c2c883ff03e2 0x1afc586867b11ea 0x2b961698a82947b) (w 0x19ec0f88a35145d 0x28c03b8212945f 0x1a841b1817d052e 0x1ebc05f87b10f7a))))) (q (q (q (q (w 0xd5c0138a31002a 0xe4c0d08387026e 0x7141e380590cf6 0x36c5538a308f5f) (w 0x19ec33c8a9106ae 0x1ebc5818a318a86 0x43c28a856303e2 0x2a0a3d7ca2f0cd6)) (q (w 0x204a553c2d303e2 0x289c5538b038d4e 0x106c51785430f5e 0x7c41698a3d082a) (w 0x1d2454547af8d7e 0x1ecc20a87a7156e 0xd341ca86971142 0x1ebc44f85430e0a))) (q (q (w 0x1c1633d867907fe 0xd342a5819b146d 0x1abc45a47af86c6 0x22cc51880db082a) (w 0xe1433d83ff0f5e 0xbc23d7c10d15da 0x63c2cb4a27952e 0xd5c0c78a9a945f)) (q (w 0x28f62b88a318a96 0x45440e83951605 0x2a6c58586b49517 0x2a5e2a18b03069a) (w 0x158c2b585151039 0x28f440d8a8b152e 0x19ac33d87050f5e 0x2ad2382c6bf07fe)))) (q (q (q (w 0xa34332863b0382 0x9ac1a282eb090e 0x165434e86a10c2e 0x1efc3d086930d2e) (w 0x1e9c3b587ad0ec6 0x1d443aa87590f76 0x150c2698ad91552 0x1c163828a4885d7)) (q (w 0x19da3aac4df0a29 0xbaa19cc339066e 0x12a42ca42eb8ad6 0x292652785088f5f) (w 0x4f2545c2970145 0x3cc2864a9780f6 0x2aa615683a0954f 0xc5618a8a810a19))) (q (q (w 0x2a6a540c67d0d15 0x158c1a98ab58336 0x165a55bc10f0a2a 0xdc40ca8b0394e2) (w 0x2c364078b0b8ae2 0x150c345866b156e 0x2ade5408abf1502 0x2a0455b8b01110d)) (q (w 0x1afe38286bf0bc6 0x2c0444383ff0729 0x1c1435f88890bc6 0x2b2235fc705157e) (w 0x9d41af470586ba 0x92c12a835e956f 0x2c3e06484ea9593 0x1afe2f18a810d7d)))))) (q (q (q (q (q (w 0x2a22588c1991535 0xbac56d46bf8d7e 0x2b6e4c182f29513 0x2c4e1cf89a90625) (w 0x2c562e984790b9d 0x13ba58bc3cd09f9 0x137c2804b19954a 0x2c262a88b089637)) (q (w 0x1a8258ec7bb0ee9 0xc6a58fc57906e2 0x154435a4b21821a 0x2a9434b4b2386ae) (w 0x2c9e2a88949164b 0x19da594c35701b6 0x117431088df161e 0x197c2ed4b0f8c46))) (q (q (w 0xad43824b2b8a1a 0x2522596c3b7076a 0x14cc2d74b2f8aa2 0x2cc659284f08b5f) (w 0x26405a4b338aa2 0x2cde2a884f0966b 0x2ce60a181450da1 0x1efa59dc4c90885)) (q (w 0x19ec3444b3d8f4e 0x1a1a5a0c6a9167f 0x2d0e2fa86878d4a 0x2d16125824f071d) (w 0x2d1e2f785bb0bd5 0x49e0028003024d 0x1a22534ca69086d 0x2d2e33e8b498d52)))) (q (q (q (w 0x1a54505ca0b0ef1 0xb7c5678aba969b 0x13942be8512959f 0x2d462738516969f) (w 0x259c2784b538236 0x2a442794b559256 0xb840f682fe96af 0x16418e4b59849e)) (q (w 0x18e43684b5b80ae 0x154434b4b5d8c6e 0x2d8632f85de96bf 0x17a2498c9310865) (w 0x17ec3454b638b76 0x2d9e14a821696cb 0x2da633a89f10636 0x2d9a5b5c04b0275))) (q (q (w 0x145c18e831b16b6 0x259c2864b67822a 0x2db626984051292 0x39409e80290605) (w 0x1dac3c485de96df 0x26923acc7590cc2 0x269606d83570aa2 0xc5628687590629)) (q (w 0x13d43accaa50d31 0x1de25b8c3d90c4e 0x282c2e347798f4e 0x73e31481cf0d32) (w 0x1e12505c60b11e1 0x1d5c2844b3d967a 0x224c4a2880e96e7 0xb0c1c049459106))))) (q (q (q (q (w 0x1e1a5bac3b50772 0x15445b647878f32 0x2de62c185b096ef 0x28025bdc359039d) (w 0x2d9e5b38b7d822a 0x2dfe25c85810b61 0xbda582cb050f01 0xb5c068851115ae)) (q (w 0x182c4724ad789b6 0xa3c08882169703 0x2e0e18c831b038a 0x29725c2c0931671) (w 0x50c0a080910126 0x2460c5816702d6 0x158c5c3c3630d41 0x1d2c38089a49713))) (q (q (w 0x2e2e4ec84f4934b 0x178e28b85e30639 0x3cc18e4b8d822a 0x1e643bd4b8f83e2) (w 0x4ec01381368ef7 0x2e4e33c868a9723 0x17d434645ef8bde 0x2ada5cbc6a5172b)) (q (w 0x2ade1818301065a 0x1c141c0828f076d 0xb041c04b9986ba 0xa825cdc3b50772) (w 0x2e641c082b50132 0xa865cd835d0e0a 0xdfc1c182c304b9 0xc625ccc3b50772)))) (q (q (q (w 0xdfc12e4b9d841e 0x9c01482fc973f 0x1d4658e87509743 0x10141e9850d0b92) (w 0xa444ea4b1d8b6e 0x2e8e0678b3693ab 0x14025d2c04d0bd5 0xeb459a4ba781d2)) (q (w 0x19a433982fe875b 0x19a433983029753 0x1a0c26f8ba69757 0x2ebe240808c975b) (w 0x2ce235dc6bb0001 0x62c0ad815d0102 0x2ece2a88ae89763 0xadc1db829d0cb1))) (q (q (w 0x2ce41ac8bb0976b 0x5ac0b380950126 0x24e0c586cf0daa 0x1b562dd85ed0bd5) (w 0x1c125dbc063086d 0x84418e4bb9856e 0xedc1c187049777 0x101418a4bbd8772)) (q (w 0x2f064ac8826977f 0xe3a5e1c0970169 0x5940ad4bc5865a 0x1e9c3a986cf0a12) (w 0x5963a387490f62 0xc0a367c37112a1 0xc623a3c68103d2 0xa5418e4bc78532)))))))) (q (q (q (q (q (q (q (w 0x17725e4c2df060e 0x2f245e24bcb8b6e 0x2b441814bc5860e 0x14001812895a3) (w 0x1f0c53f8510979b 0x7c41b1831e979f 0x2f4e198867697a3 0x2f561a985510d9d)) (q (w 0xe7438fc7210e3d 0x16dc2ef4bd78f8a 0x29442854bd9880a 0x2f125edc579163e) (w 0xb7c1808bc914ee 0xd4c2a88a1c97bb 0x7b23a4cba30e92 0x2876181850107d2))) (q (q (w 0x2f7e26485f7088d 0x2f8602580510159 0x2f8e0d48381076d 0xf4c3c08afd0865) (w 0xc077478197b2 0x15418c4afd8016 0x1e163d3878497cb 0x16b25f3c30916f9)) (q (w 0x36c59b4be98ac6 0x92c12a836097d7 0x2fbe2dd85e697db 0x14025aac4d316a9) (w 0x15e45244bf18056 0x2f5c58f4a498f7e 0x1b625fac37117e7 0x43409b46d98e42)))) (q (q (q (w 0x2f7e20c8bde97ef 0x269e58f8371134d 0x2ee65de8bb91731 0x2ef61ae82c30771) (w 0x2fe616f82e30251 0x7b25fdc5790d41 0x2a2a017c02f04ee 0x70c017427780a2)) (q (w 0x8560e28214805f 0x1902311c6230d21 0xf1c21446418c3e 0x10861e384208853) (w 0x16f2212c3c70849 0xf1c21145bd8796 0x13ae1e484ea8847 0xfda1fec3c507f9))) (q (q (w 0xf141fc43f7878a 0xfee1e283fa87f3 0x862109c1c50425 0x71410b4219838a) (w 0x109e1e38426842f 0x7b2319c61d0c65 0x70c0f541ed8386 0x7be0e181ee83d7)) (q (w 0x2aea348c61f13ed 0x19f453249f78cfa 0x27560e189d494cb 0x18aa545c6a51355) (w 0x6f4100462b8c2e 0xb760df82dc8403 0xf7a1f0c3bd07c1 0xefc20743df877a))))) (q (q (q (q (w 0xf761de83dc881f 0x16e231dc6190c75 0x6ec0ec45b98c36 0x273608e89cc83b3) (w 0x2b9a51fc67f147d 0x1a0c5d34ae78cfe 0x27e61e289f8974f 0x2d62591c0db1645)) (q (w 0x6945cd4b5984b2 0x2dc62a68b709737 0xa825aec61916b9 0x2f2453b42a1834a) (w 0x2d9e1848b6694ef 0x22ebc1bb0bad 0x1ac400046b98d72 0x635b80008d63))) (q (q (w 0x92235bc6ed0491 0x1be416e42498dde 0x1bb6389832a85bb 0xcaa377c7150655) (w 0x1cdc225432b8e2e 0x1c4e39c844a8df3 0x112a38ac73d0895 0x1d04247444b8e7e)) (q (w 0x1c5e3ae8520891f 0x16e2290c75f0a41 0x1dcc2dc47378ee2 0x16e63b785b88e73) (w 0x199239ec79d0cc9 0x1e8c332473f8f3e 0x19963d086648e83 0x1bba376c7bb0dd9)))) (q (q (q (w 0x1ec438b46ef8f62 0x1cf63d8873c8e2f 0x1cfa247c799091d 0x1dac36b473f8f4e) (w 0x14863b585208daf 0xcaa369c7210da5 0x1ea435b432b8e42 0x1be63d486f88d6f)) (q (w 0x922358c7ab0d61 0x1eac38942498f56 0x16e63d585b88e27 0x1c9236ec7a50db9) (w 0x1e9416e47218f4a 0x1c963d2873685bb 0x1c9a000c7950001 0x1d8435c47278ec2))) (q (q (w 0x1c563b087148d73 0x5239bc8df0029 0xf2400a445588aa 0xf161e280148793) (w 0x523aec8390029 0xeec00a475f91ba 0xf1e1e380148777 0x521e5c3cb0029)) (q (w 0x116c00a444f889e 0x1d86434801488b7 0x523b5c8d50029 0x232400a476f918a) (w 0x1dce45780148ee3 0x523cac8cd0029 0x236400a47999136 0x1e7e3fa80148f3b)))))) (q (q (q (q (q (w 0x523d0c8d10029 0x1f5c00a47a39106 0x4e009845e802b 0x117a3d2c83d08bd) (w 0x3c22f40098012 0x117e42d87a4801f 0x16f239bc85b0e6d 0x6e43ae45bd8392)) (q (w 0x1d7e42c875e8ebb 0xf2a1ddc83b0775 0x19f456743cb8392 0x1ce60e087388f4b) (w 0x1c922dcc1c10b71 0x20ac3b047258382 0x1dae428876a8ec3 0x1dc23b7c8410edd))) (q (q (w 0x20dc3b94771908a 0x1e5642487948ee7 0x1e723ccc8330f31 0x1fa43cf479d90aa) (w 0x1e8642687a08f3f 0x523d1c82f0f45 0x2ae418f40158f96 0xaee16f82ba8f4f)) (q (w 0x1ea608881070ee5 0xdac28289a9072d 0x74c4e782f08f57 0x1eee0358bde8f63) (w 0xc0c568802903d9 0x275c49687b08f97 0x3c00988e28f63 0x11223ebc9230012)))) (q (q (q (w 0x1fd630084c907da 0x20ce08881070789 0x20e6088810711c5 0x20f63e28711061d) (w 0xd7a42ccab70631 0xc0c2e782e10c5e 0x78c3408bab05fa 0x5945b6485b8c06)) (q (w 0x134c06d835717d6 0xc0a0b2c551080a 0x1d82434c1e305c6 0x111a441c0e101ce) (w 0x1b4244dc4c90c1e 0x172430b826708d6 0x101444748af8b8e 0x78418148c5910a))) (q (q (w 0xf12466c2df1193 0x234627e896509c6 0x2540b38b8502d5 0xd2c3d548d582d6) (w 0xb4c56d85048f57 0x44408387a291b3 0xad41608b9e91bb 0x1a7a46fc3b9076a)) (q (w 0xcc17f49a98c6a 0x2ae65ac82e1139f 0x296a391c72307b9 0x22aa52dc4d709aa) (w 0x295421b4acf926a 0xbf40e585c894ab 0x13dc27780cf0cbe 0x2d664c4892d15b7))))) (q (q (q (q (w 0x2e160fa81fb14b9 0x2ae61708ab90601 0x2e7e16082b504b9 0x1a825efc3630761) (w 0x7e45e54bfd8ace 0x6f40dd822497ff 0x2ff44ba85969803 0xc3a29ac5350ace)) (q (w 0xe1418d4c0385b6 0xb7c603c121180b 0x14e42b385969813 0x14542b186a08a73) (w 0x30360fc85de9817 0x1f5a607c0eb09fd 0x1dca608c5890b0e 0x304e004800f0026))) (q (q (w 0x2f0a60ac1f70621 0x47c4d0406780ce 0x305e30b86949787 0x14624eec11f13b9) (w 0xd1c34b4c198b12 0x2576341895c868f 0x306e08c811f11c5 0x307614382890d3d)) (q (w 0x307e1e083bd09dd 0xabe15786b70ded 0x12bc37bc6f90e85 0x1d0e16f8300895f) (w 0xb7619382dd0de1 0xc32193c6610bbd 0x185c3494c21850e 0x3096131869a9847)))) (q (q (q (w 0x309e31383d90eed 0x177a614c3430d2d 0xa145e54c2b8086 0x1046154c2d8512) (w 0x30be2db85c49857 0x1a82618c6190d39 0x11bc2e24c3386ce 0x30de19e839a986b)) (q (w 0xf1261cc3670735 0x841134c3b806e 0x4c007876a987b 0x99c6124c3f8012) (w 0x30ee0e18c3a984b 0x1462620c1210641 0x22fc6094c438ac6 0x118c23387769827))) (q (q (w 0x185c30d85c48eef 0x140423b855c8c37 0x2b0631a8ac0988b 0x1a4a623c013078d) (w 0x1e3c3154c4988ce 0x1e5c31d4c4b8e2a 0x1a4c312865c8f2f 0x313e1a88a5c989b)) (q (w 0x1bca61cc3431871 0x17a2628c2a50552 0x8a231fc63f041e 0x1a5a629c39f1476) (w 0xd4c54d4c55867a 0x38c5688a1c98af 0x28764ae868305c6 0x316620b81230a2d))))))) (q (q (q (q (q (q (w 0xe6a62dc71f0735 0x2ab41904c5d92fe 0x30ce61986d0955b 0x209a62fc4d509dd) (w 0x304428c4c618242 0x2c141144c1b9836 0x1724566822698c7 0x177a632c5b703f2)) (q (w 0x7e42db8bff0916 0x31a61bc86f298cf 0x1632635c7830bbd 0x10542234c6d889a) (w 0x13043eb4c6f8bee 0x11dc1fc4c71896a 0x38c639c4ff0a02 0x115c2ae4c75800a))) (q (q (w 0x2aec3d281ec98ef 0x15c454d4c798cfa 0x2f145a28c7898f7 0x241fc4bc5860e) (w 0x13fc280847718fb 0x3206388878a98ff 0x152c641c353146d 0x15bc2b38714990b)) (q (w 0x26ce4d986e2990f 0x304a1cbca3b072d 0x177a51dc5870b12 0x318e2db81f918c6) (w 0xa84596829d0e09 0x972150c1a51736 0xbfa5cdc2c3056e 0x1f6a644c1c70386)))) (q (q (q (w 0x211447f881b0542 0x104420b8c469917 0x1c64499830e988f 0x323e1f38448991b) (w 0x11124b5c96b0741 0x84a648c9d307fa 0x324e2f585e70532 0x11022dec6210b79)) (q (w 0x110264ac4470056 0x7e46294c9787fa 0x2c4a64cc36d18a7 0x262c2784c9b83f2) (w 0x273c1804c9d8b2e 0x327e0248442939f 0xc4a589c36b1625 0x188a650c5df1902))) (q (q (w 0x48c28c4ca38a4a 0x139c1e44ca5882e 0x32a619e8a9a994f 0x32ae2cb89750d39) (w 0x32b615c80990165 0x1712657c7850e39 0x231a2e2c3d10c4e 0x7fc1884cb1983e)) (q (w 0x121c24285da9967 0xef421788c2996b 0x940594cb7877e 0x80c18c4cb9816a) (w 0x32f61a686949977 0x156a0a8c0c502a1 0x7b22adc56108a2 0x1a9c346456187d2))))) (q (q (q (q (w 0x232660c60b197f 0x9605980b5004a 0x6040bf829b0145 0x330e39e87bc8303) (w 0x4f2662c67b0a01 0x13d2663c07301ca 0x45409b4cc98e9a 0x333602684249997)) (q (w 0x333e28a85170b02 0x1f2668c10f1335 0x133c261800f0012 0x2e960258ba499a7) (w 0x295a66ac62d0ba1 0x24bc2854a57880a 0x24e42cc4cd78ec6 0xc7402581389273))) (q (q (w 0x335e66b859699b3 0x234148864d0161 0x2d140db838f08a2 0xb9418f81710b1a) (w 0x2d6c20e805900a6 0x23626f85170a2a 0x1ef20dbc1150a29 0xd5c4a74cdb8dce)) (q (w 0x4f266fc54b19bb 0x27c428b4ce180da 0x1ac1e449f1822a 0x33963028b9299c7) (w 0x1454673c4950849 0x33ae273851719d3 0x67c676c10b0275 0x14cc66b4cef80ca)))) (q (q (q (w 0x2be657c8a9a99e3 0x33ce09b80490279 0xdc09e83af05f9 0x43c09b4cf58056) (w 0x15861f5856099ef 0xc0c67ccad103d9 0x33f6341830099f7 0x173a5b0cb61124d)) (q (w 0x17a267fc62f03ce 0x2c82680c5e70d7e 0x259c5514d038716 0x16ec2e74d05924e) (w 0xa7614e8bc69a0f 0xc1a5e3c4df0a2d 0x143a5f2c2df17ca 0x15410b4d09880a))) (q (q (w 0x34360f8831e9a17 0x143c687c9810bbd 0xc6c18c80f303e2 0x344e20a84409a23) (w 0x276a68ac4df09f5 0xec268bc5b707a6 0x61a68cc1a5173e 0xfa427d4d1b829e)) (q (w 0x24bc4f68b2a9a3b 0x347e39684349657 0x3372690c4c90cb9 0x2cf434f4cdd8aa2) (w 0x348e0918bc6967b 0x171a692c3d309ed 0x30941d04d278b6e 0x13242d84c2586a2)))))) (q (q (q (q (q (w 0x6f40df830c9a53 0x34b616982f29a57 0x16b2697c36d061d 0xd427f4d318d52) (w 0x34d633d8d3389f6 0x34de38687870bbd 0x34c269cc36b1905 0x63469c4d3b835e)) (q (w 0x22b440a8d398aa2 0x34d4463852d1a76 0x59a69ec52f0a4e 0x15c43e286d906f6) (w 0x34f4467818f126a 0xeec3f9810f102a 0x226428a80f3018a 0x59e296852f027e))) (q (q (w 0x34f630885fd0849 0x30ea69fc543183d 0x350617e830105c6 0x350e2bc89410a21) (w 0x219a6a2c0bf0775 0x17d430688d7181a 0x351e3c383c3077e 0x3512522ca451a7d)) (q (w 0x14bc33d84ff1a6a 0x15e45e74d498a4e 0xf041df80fd163e 0xd4c58c8696979f) (w 0xef41e08b198aa2 0x352c6a488c69a97 0x307e2a88c1e9a97 0x35363a989891a7d)))) (q (q (q (w 0x1fcc69d8a45119d 0x352c4568d49118e 0xf041df81671196 0xbca0b3c5270a5a) (w 0x39c6a24a4593b2 0x352607283ba9a8b 0x28b26a5c4c90b51 0x16ac0c4836d0f36)) (q (w 0xd3416983c30782 0x353e4c48c1e945b 0x25520b3c16711c1 0x28da4aac3c1077e) (w 0x6246a8c3530aa2 0x21636480849aa7 0xbf2364c4130bcd 0x1e6c5464d5583c6))) (q (q (w 0xf0c1e082d3069a 0x355e0d1814a951b 0x3f41e083bf1a85 0xf041df850c9a87) (w 0x32c06285149ab3 0x241dd4d5b9aae 0x357e25c8d5d8026 0xbca5c5cb8b05e5)) (q (w 0x1a044344d6181b6 0x358e0d0813690d3 0x29526b2c1a10295 0xef45374a55895a) (w 0x9e40f54d678786 0x4f40628d649ad3 0x1ec09c4d6b8272 0x35ae03d8d6a9adb))))) (q (q (q (q (w 0x13ca6b7c37b1029 0x35c61de83c101b6 0x35ce1e183bf1819 0x35226afc4c31abd) (w 0xfa42804d75817e 0x325e64a8c969aef 0x35e6179879b0df5 0x1dec6b385ff11a5)) (q (w 0xef41e084ef0e96 0x35f6362877e9af7 0x35fe28a84950a2d 0x286a6c0c1af026d) (w 0x1dc0994a1b833e 0x17ec3424d83833e 0xf0406d8b8a9b0b 0x11dc2804b8b877a))) (q (q (w 0x311427f4d8789fe 0x4e40b6813c988b 0x1f540cc8a549b13 0x174039806d1186) (w 0x22b252ac3bd1b12 0x29540a54d8b951a 0x351462280cb0792 0x233c41d854b0fe6)) (q (w 0x1edc34b40cb8cf6 0x23840b380ca94ab 0x3516169879a8197 0x273a646cc8d0735) (w 0xc026c6c67d067a 0x19f46c683bb017e 0xb44169833d1102 0xf0c1e0879b0d2e)))) (q (q (q (w 0x150c3a687b50e8a 0x363646388cf1a7e 0xc026c7c2ad073d 0x363444c4d918cfa) (w 0x357a065c0cb11c2 0x1c644924d5f91b6 0x22b416983570f36 0x3146c88d811102)) (q (w 0x52c19b832f017e 0xf0c1e08815029a 0x2fc5c883ba924b 0x1f0c4d188ad1b02) (w 0x5d4465850914fe 0x158c49285830346 0x157a05fc3c1077e 0x1aa459f85b108e6))) (q (q (w 0xf220bac1a31a62 0x334408784e71722 0x1efc52785091196 0x68c0ba88ad1346) (w 0xf0441d83bf124a 0x357c5164175817e 0x230a492ca8d0a66 0x232c6638d591262)) (q (w 0x314087805d0776 0x68c09b8d8901e6 0x28b66ba83bd077e 0x5441dd833716dd) (w 0x356c6ba8137018a 0x28b440a85791196 0x2fc49288810cfa 0x22046a2874482a3))))))))) (q (q (q (q (q (q (q (q (w 0x1a24299867d1962 0x22b43548d3b167e 0xf0405f817502a2 0x1aa434640bf8786) (w 0x158c66189a282a3 0x5d616983c30782 0x23840b380bf1131 0x353c3a940bf8196)) (q (w 0x59e38f8a7a8197 0x199205fc0bf0fe5 0xcde1e183c105a6 0x1452332c55709f9) (w 0x1d2a492c51300ae 0x4ea516cd3f1a8e 0x13451688cf1aae 0x2c492851909ca))) (q (q (w 0x52a53dc8c70226 0x2a36296800b0b06 0x231c5468a2d119d 0x17fc2de4a7b94f6) (w 0x14b420f814f0672 0x19ec26f89250a2e 0x22643f9811314f6 0x146219cc0bf0016)) (q (w 0x137c492441d883a 0x2a36335868a94f7 0x5d44404cc3924a 0x145a698ccc31502) (w 0x1a2c09d866b009a 0x1fcc00581131aca 0x330c2968d31115a 0xce619c80bf1132)))) (q (q (q (w 0x146424984e5001d 0x15422389d30a2e 0xfdc2e949d38096 0x34c602a85169987) (w 0xf041df8d4716e5 0x231c6a68a9496e7 0x2dcc34583bf0cf6 0x1a944674b738ad6)) (q (w 0x307a5b9cb731a8b 0x220446383370e9a 0x17d4342867d0cf6 0xce4465889916e6) (w 0x2dce2ff868c866f 0x14b424984c3001d 0x258260fc5ad0b66 0x2054079886700d2))) (q (q (w 0x255c6ac8d730fe6 0x32c43a2892f13da 0x255e46783bf09da 0x2c6ab810b0309) (w 0x161404f83330fe6 0x155c007814b029e 0x14cc2938957118e 0x52e467800b11b6)) (q (w 0x236c3f981a3183d 0x14b4249858e92af 0x22b260fc5ad0b66 0x1fcc40a81af179e) (w 0x1a940a58957183e 0xcdc46588d7119e 0x2fe44c80bf0672 0x290a0a5c1f91499))))) (q (q (q (q (w 0x2fc4abc3c1077e 0x1e2453f83391196 0x1a3430888671ae6 0x293619b88d71132) (w 0x35cc3c48a7f1485 0x196a5e7c3c1077e 0x12b431a87d50596 0xefc21785db0946)) (q (w 0x1e1c6a383c3077a 0x219c4ab87570e66 0x232c52688c3179e 0xcdc46b88990672) (w 0x15ac4d14337817e 0x255e35388ad0cb7 0xf041df8a4314a2 0xce446580bf066e))) (q (q (w 0x1a412140bf9132 0xce633f8d76866f 0xbca526c3810761 0x149c27f4bcf86ae) (w 0x1652297cd6b0a5e 0x160c5e14c1f8946 0x32c61a98d2c9787 0x232a6a3c2d3179d)) (q (w 0x353607981131ab2 0x353e25f83e50885 0x357a05fc0bf11c1 0xfa427e4d57801e) (w 0x3326adc0e91ab3 0x42406f82e309ce 0x256c4f4800e9abf 0x1fcc0d1881493d3)))) (q (q (q (w 0x3c6ae4d6592aa 0x8fc14a83b69abb 0x12e446d8d569ad7 0x357646d8d5c9aaf) (w 0x1fd220ec1130839 0x353c4f447f580e6 0x27a60358113082e 0x35726a7c4e30671)) (q (w 0x2e2a6bac57d0b02 0x1a942d44b8b86ae 0x362635286889aef 0x6bc2d84d8d8cfa) (w 0x36561698b8a9b27 0x155c4638d8d1102 0x1a226cbcd770a66 0x366e4408d998cfa))) (q (q (w 0x155c2d088c71b2a 0x22b26cacd970a66 0x1a942d981af02ea 0x365c6ca8d8d1102) (w 0x17d46b988d682eb 0x22640ba87f29b2b 0xb4c697417591c2 0x2e2e2998b8a9b2f)) (q (w 0x1a8a6cdca6f1b35 0x16a42b1857f1ade 0x357439f87bf1716 0x9cc16986350c7a) (w 0x19ec33c8881118e 0x236c2fa86850cfa 0x366a39fc3c30782 0x35cc6b7c783125a)))))) (q (q (q (q (q (w 0x17fc30688d310ce 0xef439f88d70d1a 0x5d447088990786 0x24920bac8e10d4a) (w 0x36542f5473f89ca 0x235c0bf805100a6 0x35344aa8d73102a 0x2fc49789ed1aca)) (q (w 0x32da4aac89911c2 0x232c25189550e5a 0xeea39fc1750e7e 0x34cc27f895581c2) (w 0x1a2265bc55509c2 0x1a942d645a78b4e 0x22b444c836d1aa6 0x231c2d388e11a76))) (q (q (w 0x23843f9873f196e 0x182c540473f82ea 0x35363058686996f 0x5d46ab88e10e7e) (w 0x19c42d385308e7f 0x355c05f873f0cde 0x2e2a2d3c8e102ea 0x14c444088c705a6)) (q (w 0x19ac33e866f8cf6 0x22646ab85a70cce 0x169e0ba88e1017e 0x15fc40a837b1a85) (w 0x35d424988cb1aba 0x169e0ba88990b4e 0x169439fc60d0d19 0x199c335866e8b4b)))) (q (q (q (w 0x1a94306868514f2 0x2fe47080bf1132 0x2fa337c5fd0d15 0x219c0ba88e10b4a) (w 0x130c0ba8d570b4e 0xd3417840bf82ea 0x1696273899282eb 0x105464989d30bd5)) (q (w 0x39c4aa45a78bf6 0x25563538d8a8d0b 0x36524e9c07b0f95 0x219c4698b8b9ade) (w 0x1a9c346860d0bfe 0x324e44c83c3077a 0x219c1e18b8b1131 0xef42ff88d30c1a))) (q (q (w 0x232c08787549717 0x255c2b18815118e 0x2e2c4d18935145a 0x219c6ca87870f82) (w 0x2fc46788990c1a 0x25524abcc93115a 0x226454088810a96 0x1a344ab80bf119e)) (q (w 0x184a05fc7f312ae 0x66c1cd46138436 0x1ac24984429133 0x144a4aac1130a32) (w 0x115c2918957884a 0x2382516cd870aba 0x3a44e540bf817e 0x324e1f48d149717))))) (q (q (q (q (w 0xc726a1c4e50a29 0x35a42e64d5385ce 0x355e33586710ba6 0x20526aec4c90891) (w 0x353a40ac8cf0ada 0x1ac09d4d4f81c2 0x23826b7c1111acb 0x44466c4d739726)) (q (w 0xc7c1d4808c99b3 0x13402c85a10276 0x2360888d2314f6 0x35ce47085ff1ae5) (w 0x20560d6819f1029 0x3442176c2ed0e79 0x1a841b1873d05a2 0x290c3a98a7f0f86))) (q (q (w 0xf0c1e083bf0ad6 0x1a9c5444d11817e 0x231c1df868d1502 0x2a2646b85f51602) (w 0x16326bac8e11a22 0x15146bd4d8b8a46 0x16469e8d7b90ce 0x1a2c28a8517092a)) (q (w 0xc1c33686751102 0x2fc08a831f0636 0x5c4249858c9a7b 0x35bc65284170886) (w 0x2d9c10b84e500d6 0xa5418b85fb1372 0x18346bd4d958d16 0x366e470868b1af7)))) (q (q (q (w 0x1ec3b28c1f0891 0x109410b89890c22 0x2d6c35f8d3f0a86 0x145428b8563092a) (w 0x2fc18b81150cd6 0x232c4708d3d052a 0x35245324c1f9aea 0x82c104822f19d6)) (q (w 0x4ea69fc0bf022a 0x12c5e2851902e2 0x45410b86a716b6 0x17d418bc295062e) (w 0x36546cd88811a7e 0x164460f86890d16 0x23844638d3d017e 0x307e6ba88cb1ae6))) (q (q (w 0xb7c3458d7b1101 0x231c60f831d0cda 0x232c47080bf022a 0x2343424c1f9aea) (w 0x137c28084fb01ce 0x2fc33d8b3f1602 0x307c6ba88cb11c2 0x2346c488ce811b)) (q (w 0x359c3068866983f 0x1d346b84d3f91a6 0x22046b98d3f0efa 0x307c33d88c70cfa) (w 0x3526352868c983f 0x23604688cf183e 0x238260fc6750635 0x82c18e408d811a))))))) (q (q (q (q (q (q (w 0x3a434183029ae3 0xac01a81389ae7 0x12c02689f09aeb 0x3626228858c9af7) (w 0x2e4c580817107fa 0x10f421d84110276 0x139c5a9831b0a2a 0x10ee08a8d7505ce)) (q (w 0x1b1402e8a3905f1 0x230c3bf872f0866 0x2c043058d3f0f62 0xef41df81d311c2) (w 0x1834580443d8b7e 0x2634339831c9473 0x365651c88e09a7f 0x7b221ec43d10ce))) (q (q (w 0x35cc56880371b2a 0x220416f80e90d06 0x16fc04680bf087a 0x366e3538b3e887b) (w 0x10f41a988ad11c2 0x36762ff8b00887b 0x10f621e88d311c2 0x10cc40a80630fa9)) (q (w 0x1df449787350a1e 0x36544338d670eea 0x2384532813d1102 0xac1f588d31186) (w 0x232c61d868507ea 0x45408881071066 0x20ec1df843d01e6 0x10f604680bf077a)))) (q (q (q (w 0xfec342c5ff1725 0x10f404683fb9aea 0x32c1e083bf154e 0xfea065c43d118e) (w 0x23406588cb022a 0xff2065c0bf087a 0x1814272817118da 0x272462c8d6f194a)) (q (w 0x233c21d8d3d0776 0x4546ba843d118e 0x32c545808d017e 0xfee54580ca811b) (w 0x233c0468d111195 0x2a246a243fb87f6 0x17ec346808d1196 0x23606583fb11ae))) (q (q (w 0x32e16f86810605 0x1a040f180df0605 0x10ee03d813a87f7 0x238221ec9d30271) (w 0x78c065408d811a 0x23604687f28c0b 0x1f5606f80e50ee1 0x146428a841f194d)) (q (w 0x78c17082fe8fe7 0x20ce15889ac902b 0x13e601a84f907f9 0x2f64202821f0865) (w 0x11bc28f844a9187 0xdd41bc86d091a7 0x24ee2a1893a91af 0x1f224d6c5431955))))) (q (q (q (q (w 0x1aea4e9c19d032a 0x1b9a544c0d501ba 0x4c3cf4aa78a86 0x31b64028009001e) (w 0x1af627180e30d79 0x3a652c333029d 0x282688c4b3097e 0x9dc18f804f021a)) (q (w 0x28633f8c92809f 0x285213bcca502fd 0xd5434b4a1586ae 0x329608a85189927) (w 0x7624cfc557133d 0x1ae436e80ff182a 0x5d236ec6f30de2 0x20c260ac1bb037e))) (q (q (w 0x43c08a88091506 0x2f7269ec1bf037a 0x6e642b81b90cfa 0x6fc0dc8a411059) (w 0x134439e41b98376 0x158c2b588470a2a 0x28a41b68709127e 0x6fc0de81b91062)) (q (w 0x33c35388350382 0x215e352884a8373 0x1c641cc41b98372 0x359e2fe8a809a8b) (w 0x20240868a4b1061 0xd34532882c9497 0x1c7c3ae839b0052 0x2c7c41887c5020e)))) (q (q (q (w 0x6f40ca83711506 0x34f44238049037e 0x34f4423856b1496 0x6fc0de86a51096) (w 0x20d23aec6a7106a 0x1c443e286a70cb6 0x292e0df81bd0622 0x292c42581a30279)) (q (w 0x4340878831108e 0xe6a525c75d01e6 0xc4c49987190696 0x36560c481bd06d6) (w 0x1bec6cfc94b163d 0x20c408a8847182a 0x20243ae813d1b2a 0x1a9c41a80f31496))) (q (q (w 0x1c7c61b8d909b2b 0x2c7c41887c505be 0x34f442383711506 0x1a9c41a81bf037a) (w 0x36544168a4b1012 0x1d7409e88570312 0x2c720dcc0cf0372 0x2604287475d89a6)) (q (w 0x315a404c40517b2 0x3943a348578a96 0x2c761c18cba9497 0x7040de84050bbd) (w 0xf4c5d38842986f 0x1cf42e484d1079a 0x7040dd81bf125a 0x27c418b83069a7b)))))) (q (q (q (q (q (w 0x211c1ff8689022a 0x34f43c18c370bbe 0x17fc305884f107e 0x19f40e081bd0c1a) (w 0x19f434588530fce 0x36562fa8a80862f 0x45428b4317862e 0x2e365c68b669b43)) (q (w 0x232634180eb1191 0x17226d1c123137d 0x7040dd8da587a6 0x824088831c9b4f) (w 0x36ae269873c9b53 0x2d8a6d6c18d0735 0x63c5814b63841e 0x36c62a285711b5f))) (q (q (w 0x36ce26781ad0169 0x4ea18bc31710b9 0x182c41f4db59af6 0x19d41814c37986e) (w 0xce626f83389b6f 0xfda6dcc70b0d3d 0x34f43f34dbb88f2 0x17fc305884f107e)) (q (w 0x28a4384867d0d16 0x6f40df83171062 0x34f63538688862f 0xc5c41a8dbd8cfa) (w 0x36fe59f8842862f 0x1a726e0c1af076d 0x32fc41a4dc38ad6 0x371e31586949b8b)))) (q (q (q (w 0x252218bc31710b9 0x148c2ae49498a86 0x372e256859c9b93 0x37360d780e9152d) (w 0x293250ec4e31439 0xd6c40a4a4d8342 0x17409c48158d02 0xc5c1ab882c9b9f)) (q (w 0x20b40dd81bf05e2 0x108a6e8c9d7062e 0x20b224bc5e9092e 0x2c026e9c317182a) (w 0x30dc3454dd58bea 0x37443c18dd510a6 0x30de421885d0cf6 0xc5c41681bf1611))) (q (q (w 0x1b141784c37986e 0x375e19e83b29ba3 0x375a6ecc56b0b29 0x300417883630546) (w 0x1c4437586c51a56 0xc5c41681bb037e 0xbd40dc87e69803 0xc5c41681bb037e)) (q (w 0x2c5e0678b168373 0x374a695c4930b65 0x182c41f8da71afa 0x19e4427867b1086) (w 0x348450f85b29baf 0x369c41f84c9143f 0x14cc2a186251096 0x1c6c3db86970d2a))))) (q (q (q (q (w 0x1c044eb86c50ef6 0x213c33d8843182a 0xc5c416834d0cf2 0x1b146e94c159bae) (w 0x212c2a186970f6e 0x210c1a68c150d4a 0x1a2418b882d0cf6 0xd342a18a54982b)) (q (w 0x1a940dc884b0d8a 0x6e618b882d182a 0x6fc3528a411095 0x212e18b882d0376) (w 0x89c2e4842d0bbd 0x1c044f686e90ef6 0x7040dd81bd0df6 0x213c41f885302ea))) (q (q (w 0x25e42ff860b0bea 0x20b40dd81bf1096 0x5d60dc8843062e 0x210c0ba8a391051) (w 0x1a9c39f41758372 0x6ee0ba88350373 0x2d9a0dec1751b89 0x1a240dfc66b0cda)) (q (w 0x1dfc60088310fce 0x17d4427883f1b4e 0x211c0de85ff0c16 0x5d441a86a7186e) (w 0x1a9c6df81bb1052 0xbe20bac175106a 0x1c409e41bb8696 0x5d60ba885c837b)))) (q (q (q (w 0x16c20e0c1090b49 0x16960d68317899e 0x1f9e151833d0771 0x1ce2392c3c30e49) (w 0xf0c2dc47398786 0x13e623b84f88787 0x1f522dcc67b1395 0x1a0c5c547d581d2)) (q (w 0x20b633f8d1c9053 0x234a418c683181d 0x6343d548358c2e 0x20fe3418c748f57) (w 0x309a421c0111439 0x2c67548478a9a 0x213e07488d09097 0x334a429c19b1909))) (q (q (w 0xd467a485d8972 0xac61588d6a91a3 0xfea469c44d18ed 0x138c41f43fb85c6) (w 0x11962328776907f 0x32423bbc4c910b9 0x2d4242ec445006a 0x16dc53749cb817a)) (q (w 0x296652c87f6943b 0xc8c05c8c2b14b9 0x89417a82f1050e 0x1bac3628a6d0622) (w 0x5d40fc82d30e22 0x89413182f094bb 0xb4c37586c514ba 0x26cc112426383f2)))))))) (q (q (q (q (q (q (q (w 0x2ffc0fc8c2d051a 0x30ac05c86b89367 0xbd42e483110046 0x1b8c4eb892d1266) (w 0xc2405f82d30dca 0x5d40fc81d30b6e 0x1b144ca826294bb 0x265618480bf05a6)) (q (w 0x1ae41ee84d70e81 0x171c00d842d08d6 0xfc4ca877f0b92 0x1bcc3938a5d044e) (w 0x7e42ef8309017e 0x74c16989b30b6e 0x1c9e0ba8bff0c32 0x1d0226ec4dd0e81))) (q (q (w 0x1cec39083dd14b6 0x1c8a1eec17508d6 0x13743a086ad09aa 0x171c216846b07ba) (w 0x2fc4ca877f0b92 0x2ffc30c8c670612 0x7e42ef8227007e 0x1c921eec1750b6e)) (q (w 0xa3419186f116ba 0x1a4c350869d04d6 0x1cf438b87c31846 0x24ac3a98a7f126e) (w 0x2fc16d80f70176 0x2ee0ba84d30612 0x1a84135832318d1 0x24dc3e18c230d26)))) (q (q (q (w 0x10b60ba875314fe 0x30c4349826b0de1 0x1cf43cd87bd0f5a 0x5d4185832306f2) (w 0x112c0aa852088d7 0x1ef43e189371846 0x101439c846b0d42 0x1aec21685090802)) (q (w 0x2fc07f86b30d72 0x18aa216c1750612 0xc8c1bc86b70f1a 0x308c34986a104d6) (w 0x1d4c53f89370f86 0x134c05d842d1256 0x5d41e783d507a6 0x1aec39c879a8177))) (q (q (w 0x101c20280f70616 0x252c284850b0d42 0x5d418480bf125e 0x1a5c05d84f08617) (w 0xf5418587ad0e8a 0x1e5a05dc4d307a6 0xc8c1bc826b0dea 0x1a4c34b8401080a)) (q (w 0x1424350869d1862 0x1d34497894b0f6a 0x134c05d84ef0e8a 0x29a427740bb82ea) (w 0x19da185c4d307a6 0x230c2e4442d8b7a 0x1d2c4f687330ef6 0x16dc2698aa30e8a))))) (q (q (q (q (w 0xbd46be85c888d7 0x1ab607287a889bb 0xc32391c6631661 0x1772192c323064a) (w 0x172c1fc472594d6 0x2e9c39ccd87006e 0xf223a0c0e90d06 0x19d401487cb00d2)) (q (w 0x10142ed47a98386 0x26ce48c8c3e932b 0x145c28a849513bd 0x2c00180f093bf) (w 0x29a6202850c94bb 0x29ae5ec8c810621 0x13bc34b8023189d 0x5d449b898909e2))) (q (q (w 0x2d460728ce09663 0x2e2e08480df026d 0x3a43418cf91ae5 0x303e0d7813c9803) (w 0x8f438282071459 0x6841d5845d179a 0x4f46998139188a 0x1c400180070d06)) (q (w 0x3a40f082fd05be 0x28b6464867512ba 0x113c22d83c515d5 0x29f62568a7c95d7) (w 0x3a434187a915d5 0x81411e47a98386 0x1e841fd883e840b 0x2f360748cf3152e)))) (q (q (q (w 0x41c4818ae91145 0xcf4297843d1abe 0x213c180883f0a66 0x1a0c00582e307f6) (w 0x68440f884d01d2 0x2cfa21eca2d179a 0x26e43a0452f875e 0x364417e86750576)) (q (w 0x4e408989150a5e 0x68421e87a100d2 0x3a43418913179a 0x15450242bb945a) (w 0xfe41e2807b0272 0x19d41718d870a02 0x1a0c6aa83011912 0x29f4479443d81d2))) (q (q (w 0x209c455854b0c1e 0x68429788390fc6 0x8e409e81390356 0x28b415d843d01d2) (w 0x90c19b87a88473 0x4f215dc1e3145a 0x20fa19bc3ab046e 0x78c12182bb00f6)) (q (w 0x11d215dc0e9066e 0x1a34491825d0532 0xaec116813d075e 0x70c0f18239066e) (w 0x10f41ad835d01d2 0x81412e422d945a 0x2bac22e80691066 0x71c33a82e3188a)))))) (q (q (q (q (q (w 0xd741ad822d0606 0x28b40748683087a 0x63c0cc87c8840b 0x8e63368d70845b) (w 0x3c00480130029 0x34ac2d642998fc2 0xc3402081028577 0x21a441f4103861e)) (q (w 0x16428c433781c6 0x13428c43ab80aa 0x10545a7443d8092 0xdec07e83128a5f) (w 0x1ea62b9869c8e83 0x5d42b985770da1 0x131425d8008909f 0x2460ba809090d3))) (q (q (w 0x24a516c1751671 0x5d45d8409382ea 0x2ba60ba8b5c94fb 0x22ba575c1751709) (w 0x5d400048af82ea 0x1ac60ba86b08003 0x1aea52dc17514b5 0x5d435946bb82ea)) (q (w 0x1ae60ba86b88d67 0x2352379c1750de5 0x5d437a48d582ea 0x1bc60ba86f08deb) (w 0x92235bc1750d6d 0x5d4619424982ea 0x1b460ba86d09673 0x314216ec17505b9)))) (q (q (q (w 0x5d41574b5d82ea 0x235e0ba88d6855f 0x1b72544c1751511 0x824121417582ea) (w 0xdc457b46dd80d2 0x1ae4370820095ef 0x1b8635c86f28403 0x19ba5c2c4090bbd)) (q (w 0x74c43742398472 0x1ec1224bb1920a 0x190432b4bcd8c22 0x309e62d87c4982b) (w 0x2bde0ca837115ee 0x9be13c826f0cad 0x7660ec86b90dbd 0x1e8236fc6071725))) (q (q (w 0x244c0098009001e 0x30b60ab86969727 0x1214618c6bb0895 0x8c1ec80b90086) (w 0x13bc284892b0b2a 0x2624527876909e2 0x134c3de87bf0f86 0xd945ae40238ad6)) (q (w 0x2a82242c39b0742 0x36e45364aa18336 0x2d760fe863906f2 0x30ce273811b0a29) (w 0x287261bc1d305e9 0x34941e9874b0ef6 0x90c014823e987f 0x313e08a8754988b))))) (q (q (q (q (w 0xbc4179802103b1 0x406358810083b3 0xc7c18d8203150d 0x314649b8b5e950f) (w 0x358262dc27f0115 0xf3c6184c678696 0xfac07384fc98d3 0x31de1d38d9898eb)) (q (w 0x321649183a71729 0x173a669c1d30455 0x19d45d34ce18be6 0x3a467983011a82) (w 0x7e45354ceb8d06 0x33e608a831c99eb 0x248a68ec56b0175 0x33c5e74c7798ee))) (q (q (w 0x4ec05e813c979f 0x1c1e38382289a57 0x8ec43c81f914da 0xc3a6b0c2a300ba) (w 0x1c1e16981f90e0e 0x34ac39b810b0721 0x95c1848d610276 0x24741d2836304b6)) (q (w 0x1a3463b8893190a 0x1cda6b5c3a71246 0x85a6d3c1070222 0x4ec18e804b0476) (w 0x22a4344866d1b4e 0x95c491868d1ad6 0x35ae64283a7074a 0x26cc0e9875d1415)))) (q (q (q (w 0x1a2459f867911fe 0x248c22e845908a6 0x248a4d9cb9101e6 0x23c24d9c9b30d1a) (w 0x23fc491898502ca 0xa6409e818b01ce 0x26cc43c82c700e2 0xe1408a88251212)) (q (w 0xe9c22e845908a6 0x31dc4498c85123a 0x5961d28d6b1722 0x275c6b08bcf0279) (w 0x3cc169830f0e12 0xd42e842c79722 0x72c0e9813d1232 0xb1c383822500ba))) (q (q (w 0x7e4187870d0dd2 0x22a416982c910f2 0x35ac5c880f302ca 0xe941b1861d0546) (w 0x31dc4498c85123a 0xb1e0fc8a6c82cb 0x2ba2383cae90d3d 0x15d634f86a10aea)) (q (w 0x1164229816518d9 0x1a9c5b9416588ba 0x26ce48c8923130b 0x31b653d84df12ad) (w 0xbc41ba826b0e4d 0x24cc4eb82d3058e 0x24b42e386e313da 0x31de2db81d30dca))))))) (q (q (q (q (q (q (w 0x321618c8d0b0635 0x248a685c3d308d5 0x39c6074d619b7a 0x32143368d3c9ad7) (w 0x17640b282571246 0x369e63b822482cb 0x74c0b288a903f2 0x26cc1518d611126)) (q (w 0x39c09e416590f2 0x35866e682049367 0x16ca0b2c2c902c9 0x34045c94db98362) (w 0x187c49185f502a2 0x188422e845908a6 0x4f20b2c165123a 0x3dc2854453819e))) (q (q (w 0x15c0298d1a9b7b 0x38409b4d1b8016 0x2d7e19e8b5e9b7f 0x4e25b5c05516d5) (w 0x194a6e2c10901c2 0x340448986a5099e 0x248c310861d0c3e 0x95c1288165059e)) (q (w 0x1e40868b068ca7 0x300616f8c009b9b 0x1cea6e9c55109dd 0x14f6359853d0a9e) (w 0x248a2a7c6631451 0x248a329c6530bea 0x248a329c6530bfa 0x188430f86531a02)))) (q (q (q (w 0x2e5c49146219226 0x4344b046218c42 0x28a6086831e8ca7 0xc726ebc10f0265) (w 0x2c3e33e82df161e 0x1bd26edc121063d 0xe626eec33f0692 0x2a2441a498f931e)) (q (w 0x1a5434b81ff0c6e 0x29b434f89a305e6 0x24cc4a589d7126e 0xb4c1cc87190e36) (w 0xe3a41ac34d06da 0x19b418c831d021a 0x2a2612d82570d16 0x236c33e88351125))) (q (q (w 0x24740b288bf0546 0xd7c17f4ddf8c42 0x22a46ef868a9bc3 0x201458088ff1512) (w 0x369a544c92302ca 0x2baa6d3c1f903a6 0x20126efc2d505ae 0xf4c50e4de3821a)) (q (w 0x1ac635886ca9bcb 0xc32365c40516c1 0x1c444f68327864e 0x14243a88de496c3) (w 0x23fc58784d31126 0x1d464848405167e 0xf4c0d385af08d5 0x158c2bc88ff104a))))) (q (q (q (q (w 0x16be2838751167e 0x1c440d68ab10275 0x2f6402e878b100a 0x22a40fc836d18c6) (w 0x21e445f82a30b5e 0x2464328864f059e 0x94450584050bfe 0x2474544825702ca)) (q (w 0x37443e245af8c42 0x74c2b586a10696 0xd8c16882df1126 0x52c454831f063a) (w 0x22fc310891d080a 0x378c412465182ca 0x143c3ad871f14a6 0x15ac151865101e6))) (q (q (w 0x2474202814b1152 0x24640b288bf0c42 0x282c2d789130bfe 0x27422d7c8791512) (w 0x193c4028689022a 0x16be2d789091512 0x369c328cd991125 0x247415185af1152)) (q (w 0x246432788790c42 0xc7a2d7ca890bfe 0x18342d74751822a 0x376c45445af9512) (w 0xd8c1b8836d104a 0x2a26087851894a7 0x8622d7c5af1245 0x2ac609d8b6b022a)))) (q (q (q (w 0x8c60258231042d 0x85c10a80591a45 0x2c3e02c8d30842b 0x1b2e49789ed0d95) (w 0x248a631c0590849 0x34c62d782331502 0x59445f82a31361 0x16bc0f88a2a9363)) (q (w 0x224c1698165117e 0x6245b54a2b9a62 0xc2410c8a2b1362 0x26c62d7862104ae) (w 0x33c0798b7711e1 0x1b7c09e813b10ba 0x247422c89090852 0x82412b86210462))) (q (q (w 0x26c44548b0111fe 0x62449185af0466 0x188411881891562 0xe3a515c5af04ae) (w 0x19ac576851502e2 0x96c08a868b0276 0x95c310823102ca 0x26c445485af0466)) (q (w 0x32bc5ec4ab19246 0x21741b188f1073a 0x2474151813915da 0x2c0412b823103e2) (w 0x2ac421489091456 0x246422c86210412 0x8cc345834d0dbe 0x248c4d888a90b5e)))))) (q (q (q (q (q (w 0x59445f8d311126 0x4345fa88248467 0x22fc151834d0466 0x22a4698889302ca) (w 0x2ac44848a2b1362 0x2b345424233900a 0x17fc50589191bca 0x7c4310891d0546)) (q (w 0x8cc43c89230b5e 0x2bdc677882490bb 0x85c16786a51226 0x95c1198251069a) (w 0x22fc49186210b5e 0x2174402868d02ca 0x248c32881659246 0x8cc327868a8467))) (q (q (w 0x248c0b288930cfa 0x248c3278b0082cb 0x23fc59f816511fe 0x1c9a0b2c92302ca) (w 0x33dc484423393de 0x16742b580cf0312 0x1da42a185950d6a 0x23fc2a186970f6a)) (q (w 0x195c251868b0cf6 0x209430e861f02ca 0x32fc45f834d15ee 0x28d2167ca811126) (w 0x352448945af83f2 0x2ba2167c805059e 0xfe427d45378a6e 0x19462fa82ce8c43)))) (q (q (q (w 0x20141318b671151 0x1dd448480dd13da 0x74c2358c3f0efe 0x18341e98879143a) (w 0xb3c46d86151416 0x1944131c91d0b6e 0x19ec44988ff0a86 0x34f4335866d0cfa)) (q (w 0x11ac5a4891288d7 0x20144f889088c2b 0xffc20281f11152 0x1cd42188aef18ca) (w 0x1dfc3be80630dd6 0x133c50e81d30fc2 0x19641e988790946 0x187430f8a0b0c1a))) (q (q (w 0x24740b2c2cf02ca 0x185433e88930ca2 0x244c3548b3f11fe 0x197c4ca443188d6) (w 0x1efc5278785124e 0x2462235c56b1b86 0x10c616784310bfe 0x21e230ac55d09f5)) (q (w 0x224a30ec2cf0c1a 0x3664335866d04c6 0x23fc2fa85430d12 0xb3c2ff8919167e) (w 0x19f40b2889284c7 0x23fc13189130d12 0x24642fa891d167e 0x224a0b2c2cf0bfe))))) (q (q (q (q (w 0x94419e834d18f2 0x187410d8431117e 0x244a128c2cf0bfe 0x2ad40b286a50a96) (w 0x15ac0a588a904a2 0x187421888bf080a 0x244c2fa891d1416 0x52e16781650d4a)) (q (w 0x9463e187691541 0x31b452985630d42 0x22fc22c8257042a 0x182c30e821b0862) (w 0xb3c2fa86a51226 0x98e0a5890902ca 0xd343b28b591125 0x150c54d8597067a))) (q (q (w 0x2d6c1c68d1a8c3b 0x145428c8675084a 0x158c2b88825021e 0x117422c825b04ae) (w 0x212c5c8873684af 0x1f844128cef021e 0x22fc0c4819d032a 0xb3c30585f50862)) (q (w 0x24240b286a51226 0x187212dc8050296 0x22fc13188ff07a6 0x95c2ff89191416) (w 0x244c0a58909100a 0x17d430581650d4a 0x52e12d8431059e 0x20f20b2c5630755)))) (q (q (q (w 0x2a945514257928e 0x4ea131c69304b7 0x74c17842cf80ca 0x10c60298424871b) (w 0xbc222cc3d309e5 0x18dc34e445d85aa 0x14ec62f461d8ade 0x15cc284461f87a6)) (q (w 0x1e32328c40509b2 0x1bdc25846b78d6e 0x7541ed85c88963 0x1cd61b3869e8def) (w 0x1aca39bc4cb0b55 0x10920fbc6f103ee 0xb54377477d9ae2 0xf461e8842e8ddf))) (q (q (w 0x1bca2a0c5410b39 0x13f23f0c36f06ce 0x19ac66848058056 0x52e0a58922904b) (w 0x1b2a41ec4cf0cb1 0xa342ee485d83f2 0x39c09c428b8516 0x29b410e82f090f3)) (q (w 0x1c7c38886c50732 0x40c00086cc9127 0xae01583f68003 0x2a8c081c3d3130d) (w 0x22a60d083b08d9b 0xe6245fc05302fd 0x3fc35d48db82ae 0xf6461a84ee91e3)))))))))) (q (q (q (q (q (w 0x2426314869491ff 0x371a022c045044d 0xdb434f478d8f1a 0x6ee0e981ba9227) (w 0x1102484c3511211 0x30c248cc5f70992 0x17aa48ec3d50802 0x2e1c18d49238422)) (q (w 0xe0c0e2825c930f 0x52c18d831d06fe 0x26c606c853c932b 0x8aa4f7c0191879) (w 0x112a4f8c0190042 0xd2417c4a0b879e 0x99c1154a2b839a 0x2a161ba86a094a7))) (q (q (w 0x175a552c0f3026d 0x175e0e982d3039a 0x16a558c53b0e2d 0xd1422e405b812e) (w 0x282e50584ee88bb 0x24761e784071239 0x89a022c03f0089 0x1142868041007a)) (q (w 0x177657585dc808b 0x2ad60e381c50631 0x2b36203805f0865 0x4da5a4c1f90bc1) (w 0x26c25b3c10d0346 0x17b42e649b181a6 0x300e07b8c0296ef 0x9725bbc5bb16ed)))) (q (q (q (w 0x52c4fc425d8296 0xe060a5838093f3 0x29da3d3c14b0f4d 0x52c23a4a778296) (w 0x1c160a5870488eb 0x2dd2139c14b04e5 0x52c5dc4b758296 0x27560a589d49773)) (q (w 0x2f8a5ccc14b1731 0x52c5ee4be38296 0x2cb60a58b2c97bb 0x237a004c14b0011) (w 0x52c5cf48df8296 0x3e0a5800e973f 0x31fa009c14b0025 0x52c63e4c318296))) (q (q (w 0x1dde0a58776986b 0x2e6a150c14b0541 0x52c6234b9b8296 0x27a60a589e8987b) (w 0x169a61fc14b1a31 0x52c41945a78296 0x311e0a58d109067 0x2932434c14b10d1)) (q (w 0x52c5434a4d8296 0x2a1e16c879a8297 0x40604680b90201 0x2ee262fc70505f9) (w 0x34341134c658d56 0x31fe00487a298fb 0xb7c657c10d1809 0x24009879899ef))))) (q (q (q (q (w 0x4c007879c9a23 0x6c418b4d198012 0xb245de8be2862f 0x259c5344d1b8d56) (w 0x1ec3078d5c92cf 0x371e10187049a63 0x31fe009800f18fd 0x1d8201ec03d0869)) (q (w 0x6126e8c0090026 0x27e085809f04ee 0xbc40ec82610731 0xcfc1a486f283b3) (w 0x9de03d889a84c3 0x2a5a19fc4070a19 0x70c18143498346 0x16dc2e44407838e))) (q (q (w 0x376e06d87ec9137 0x2aea19fc0ff067d 0x26526f1c68103c6 0x9726f3c2fd03b6) (w 0x4026f4c38b0712 0xb9c6b84deb81ba 0x37460078dd09bdb 0x972688c00f1a21)) (q (w 0xb7c6b84def86fe 0x43408388169be3 0xbf40ed81e1132a 0x1aec5054df385be) (w 0x20cc12249b19362 0x282e0f188150c12 0x37d6034810b0265 0x26c606c80d31361)))) (q (q (q (w 0x4cc101820b0461 0xe140868a290762 0x37de4198be28463 0x31a26f7c3831bdd) (w 0x4743d04c6987aa 0x17cc1204df9822e 0x1ec4b0420d841a 0x26242db88fe8be7)) (q (w 0x161463f48ff925a 0x30741cc4dfb8afe 0x35406e853c983b 0x1b82279c4f309de) (w 0x142229ec0d501ba 0x376a498c4051262 0xd5c3ac4dfd85d2 0x21623accbeb0aa2))) (w 0x2994117885985be 0x209c407867d1502 0x217a6ffc39316ce 0x38060e1882f14ca)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(17,7768425352015874300990411751727170),(18,62871669684270893737582734),(21,954875284611965065),(23,125355601207437),(30,12101424440460527722503),(34,103374078441400680801665031),(39,7600914342913118437519),(45,59847953106111429574983815),(51,62871559003799854343397511),(66,14315015698960621871108),(70,67),(72,47522051017481406482645614443572109316),(73,571691990604895075436296667886447153545233),(79,549711271537550549222809550983),(80,1031445275377049801),(93,3468402264857574449207),(95,1491011),(101,1031424932129833108),(128,1992383480595245744132),(129,13134536690778379984932),(147,963857191877664901),(165,7010587001310781128854),(168,136904768757953),(178,118208708272223),(179,238048629997616),(186,28317776298909169624835092882556359134184931999748),(192,549707643026093256057979797638),(219,999917328870596761),(220,16711688361),(221,11363649248705133223956),(222,761196308224704645),(223,9039940542241757790361),(224,1040449724912705683),(231,3726683706234373513257),(236,3568538476257635046128936893837132156448686086),(245,810742502202318980),(246,1026915284316102788),(247,1026919682631049348),(251,17613609726801645310645872814238875652),(256,252559716987521837668862312452),(258,8265100717857529208985),(262,8523427179288220205191),(265,819750800968704134),(266,8486470664935945076903),(267,1035923583082487942),(268,1035927981531652230),(273,13023617511363596025864),(278,86871083065377),(280,477901681429948200968596430996),(281,883920321616120134887067189289),(284,1121523313090568342),(292,1769972931565568044),(296,210562987049025),(299,115767265224433358701256726),(301,14056873898312282554441),(302,102266259734690),(304,14905446628856040955950),(305,3984951634066867372105),(311,1071984268623061157),(313,9445804950009255952588),(315,1013420430365892761),(325,1612345298024652847),(332,981897982155816976),(334,131403921899695),(336,9445602259984048185489),(343,32038895664264827462058000),(344,77379812613877415105822880),(349,1153045214430617760),(355,11437445230550093045801),(359,720660063086321799),(366,262462330902642123870004674578),(373,3763572688035064102965),(374,15385025955320782168085),(382,103366241058964),(387,104465887043734),(389,30528771538038851413549064),(394,255041945254946268964603609110),(395,1153045214564720785),(402,1396149423549374502),(403,108210298300744259745538086),(405,15975159623998677336090),(411,959376683940782227),(412,1031442526463664276),(415,12617964804669790674951),(419,25502122043),(420,8301940149613803806868),(448,869299742987010207),(451,869282149525799048),(454,11363649245956354228265),(458,436896998315573313),(459,10957658747848140128288),(469,122060220457095),(470,5213094309532466471032427897823368),(477,80273342496835),(481,216060880781411),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(488,12101519019901463371846),(494,59488956659663841706005026728650768388),(495,11953940561512800755716),(496,11953940565911115702276),(507,954875284611965060),(508,1026932878649892996),(509,1031423831812808851),(510,1026937276964839556),(515,134152566628500),(517,12618036870511105556559),(519,12027736550504854511622),(526,999917328669024391),(528,1035945575865450695),(529,963883583378350214),(530,1035941177416278150),(531,1035945575462789254),(532,1035945575865442438),(534,9224471041622993944754),(536,1035941177416278159),(541,905316444572688534),(542,122060220211335),(549,15053020595190753755202),(551,923326993851793540),(553,87971198992405),(554,932334193106534532),(556,12544240880419607224340),(557,986377388634980484),(558,169328750534692),(559,119860593524899),(562,1878056575655616589),(565,495452590369857609),(570,9445804950009255690412),(578,1000352269719158943043713048608),(583,128452427041132916653998094),(587,574474002033391393989526339718),(599,262470492148165809933201719312),(600,262472305868950137102397882384),(622,30528992813381748808515604),(629,981902380739747986),(633,6896281734222595728917461140414470),(636,125359158239381),(638,120960574849172),(642,11437373172956055117855),(656,15827729804191410569242),(663,1040455223679312073),(666,436899197338763296),(667,274853822140296724579724247084),(668,193520556793888),(670,2150145887743171664255145149112326),(672,12986944723789992796192),(679,1396161518579933222),(685,15034196180),(688,7859218307238809895077),(698,945817322658087977592191025183),(722,1153045214564393105),(723,75264155684704446714396840),(727,3800466164085841895465),(732,1121517267924459668),(734,15436906723),(738,1603336999258398793),(744,1062977070777794724),(747,421967748591690496340153399992239440052228),(750,487302628465916385529092530473523625476100),(753,70428452356703584127434902),(759,16711999717),(761,8301940149613803806870),(770,1031424932129874068),(777,9150634525732254580777),(778,73752740119739232385859780),(781,195720251220036),(782,210013633912911),(783,1531279404750774345),(784,604183656060510382628976263300),(785,16846110906),(789,1639370194458083372),(793,130307430383788),(797,1648378493358686254),(799,1044962122311065775),(800,131407076245678),(808,1540287703517159497),(809,1013410532143865992),(813,1720428389808480311),(818,1013427027905642644),(823,136905574113449),(834,2040037),(835,136905574121697),(839,9003029041897000100018),(840,131407076188334),(854,58035191665068833410031680),(855,436896998315573268),(856,25994340227052891329839108),(857,1787965337157812228),(858,414377898989232148),(859,1643872141999194156),(860,1823994134176776196),(861,1842008532686258180),(862,959366236768223379),(863,1121523314164293729),(864,9187541525778134745284),(865,3514653),(866,3547445),(867,1396151622304178214),(868,8781695141208057831625),(869,15237474527328594370598),(870,107606942186586264648097828),(871,414378998836461599),(872,262470492037476332793191841836),(873,3547421),(874,127008962560166),(875,3514655),(876,3547423),(877,102265185853589),(878,8560113505701406646407),(879,16711983273),(880,262463237744553761983627837444),(883,27985150012),(884,3481897),(885,3547433),(886,15237289861050295271450),(887,15384863813639971708954),(888,1783483730447679532),(889,1819512527466643500),(890,1842030525603495980),(891,13134536697925339521029),(892,14352044320389790793794),(894,2531625),(895,3449141),(898,869298644079460514),(899,945817323174641849851623981100),(901,3137847),(904,3547447),(905,14499618272979467206722),(906,14942340130748496445506),(907,15385007946422381330458),(911,3547457),(912,3252549),(913,414377898989215764),(914,108210298332287599078989862),(915,886396201694690895436865437737),(920,3449161),(921,3481929),(922,210014103412795),(923,8302034753246343725201),(924,604185166959516967586600624276),(925,14610298737421724516418),(926,229254751731762),(927,17181909161),(928,1396163716931960863),(929,1098981675453816980),(931,1031423832416747653),(932,81919321194561),(934,3514709),(936,968378385771577497),(938,122060220833942),(940,59379332825141),(942,31133566489239492302766102),(943,80273342496875),(944,756685010740740136),(947,23690182716),(948,3514721),(949,1026900988382969956),(951,900800198816596040),(952,954843394345042004),(953,864771401797632064),(955,1013429776952918153),(956,3449189),(957,3481957),(958,510091749819185802653262332038),(960,255046176679849920946541740040),(962,3449191),(963,3481959),(966,14316384824037694996524),(970,963850593599782998),(971,1837529677708247086),(972,819735405523927094),(973,227055728476210),(974,1035908187637710950),(975,83572682702980),(976,1008886589873487968),(977,810728206269186100),(978,1121499673590669445),(979,1040435979809554582),(980,210014103625815),(981,3210026233041367990303),(983,12986944728738600427593),(984,15385039458423552778281),(988,3137857),(989,1040455222470844551),(997,73752887527039391577047177),(1002,815235655193903188),(1003,136354073264332),(1008,1819512527936544812),(1011,1153027618216845361),(1017,8523395679379461947524),(1018,1031448023216103557),(1026,990909025943101573),(1028,31133566520765789206003734),(1034,1031430430090764457),(1035,711649014467035166),(1042,1103505618193604761),(1044,990910129817165977),(1046,1031445275242807497),(1048,990909030104211589),(1049,869296994543542434),(1050,31132976098842545098235952),(1052,1116993323170717828),(1054,9445804952208077619345),(1055,1026937826452086931),(1057,959377233696587923),(1059,229254953082957),(1061,1035946125218201747),(1063,262472003526792244406432153644),(1065,6510092350),(1067,53332622712864),(1068,9002875899716178329748),(1069,1031429879932199060),(1070,124825391327875845084078121),(1076,1013429776952729733),(1084,959350843336884357),(1089,7859069664260307075112),(1097,1072075721353374567144484126761),(1100,1441205211435089980),(1101,1603338098971279396),(1108,7121298999746992791705),(1111,59152694578462176571797440854736879652),(1119,67102725513416617487417479),(1121,7261914757906635710466344683380773),(1122,8486403092793753395252),(1124,959366238378991749),(1126,9002835366219214913669),(1128,9482513769128321556613),(1129,15034196175),(1130,389300641935232441916208542080817074192401),(1131,262470492037476332793527459884),(1132,26296424243129542303277076),(1133,11806208975237974073365),(1134,6752319063033396625460),(1135,77378373745326065200660625),(1137,136349240836228),(1144,123615875086332472095555588),(1151,15385048483766427336781),(1156,208913987805229),(1161,210014103412791),(1164,1040455222471213252),(1166,2150158273491421285300415744196626),(1169,8560329705973257527431),(1170,122060220809351),(1171,12618036868861838114889),(1172,29319919527915764756774943),(1173,1540282755446382614),(1174,3416421),(1175,3383639),(1176,31133308234820811101863944),(1177,3383607),(1178,210013230915615),(1179,3416445),(1180,14056855885013754445856),(1181,486442092378890272),(1182,454916894987231264),(1183,423372453524684838),(1184,23019110462),(1185,9150274186628532019249),(1186,8302039248048467902494),(1187,1540282755446104086),(1188,1531277205459083284),(1189,3383679),(1190,3137917),(1191,51683221028924),(1192,414378998635135007),(1193,7822108621017824526366),(1194,64987400661665223802036359),(1195,69521425950599287018160262),(1196,47834460512287),(1197,1013428127551529110),(1198,959382182841196677),(1199,119859049816219),(1200,1013397337601654920),(1201,1612349146651205702),(1202,990909030104211609),(1203,12581143376865792696342),(1204,1116981224716894238),(1205,1715907196182986784),(1206,274854729019115366590001463342),(1207,869283249036984350),(1208,5645379301272462032926),(1209,29319919527919614859722784),(1210,3137889),(1211,1544781406935744532),(1212,140754200363221),(1213,8301750989632757203080),(1214,27716730942),(1215,21542715454),(1216,2941271),(1217,2548021),(1218,16711983297),(1219,1720475674916077662),(1220,3416405),(1221,2892117),(1222,8560329705973257527465),(1223,1391648023146627120),(1224,15827743316089871400992),(1225,1040449725517078678),(1226,869295345343234198),(1227,3449173),(1228,25692699239112873404039188),(1229,1013428127752511638),(1230,29319845709414273399390228),(1231,9003024534998502449353),(1232,999917328266346631),(1233,210013029670967),(1234,1909572975813107748),(1235,391848904930623519),(1236,25637543998),(1237,17181909193),(1238,495449291633631264),(1239,990909029768831124),(1240,56494339979131811446129347818260963334),(1241,959354691828908165),(1242,1153045214430568608),(1243,6198795141428650868776),(1244,136905573867689),(1245,1116976830227316788),(1246,140753864556616),(1247,824256599686299783),(1248,134703596765236),(1249,7933005284632488460420),(1250,134704604430486),(1251,1121523864994103446),(1252,9187523502031896756359),(1253,118210788761747),(1254,869295344739147911),(1255,1098981675319574661),(1256,134702456684694),(1257,711647912471830561),(1258,105015844151461),(1259,3416373),(1260,2793781),(1261,30528992889958886600376340),(1262,968389382095757447),(1263,8265109734401089167510),(1264,6641553030194527731764),(1265,7822144650911939199040),(1266,1044941227764777096),(1267,127554691555464),(1268,8449622213886123122823),(1269,1013428126947205270),(1270,3383655),(1271,1333088032240345093),(1272,1333091880732368901),(1273,1607841698397339686),(1274,57429880105953286979477646),(1275,1121499673590669476),(1276,9445746390018014355616),(1277,968358042658701342),(1278,689133764974657566),(1279,10478187516018376736780),(1280,10939973686),(1281,519992549275512371202573369491),(1282,905329639316308104),(1283,19647332235249081842450464),(1284,3121461),(1285,69218419633349396719222920),(1286,20737392700),(1287,414364154623983636),(1288,414366903872970784),(1289,2398346975800010735636),(1290,25502162997),(1291,9003029042996780351666),(1292,7895855029177391915049),(1293,7416307274094698725521),(1294,13134545706772720951337),(1295,53174312712632994286043690602081034300),(1296,905311496300576913),(1297,3121463),(1298,3394493676527376810022),(1299,19647332235247982129479712),(1300,855784545655709849),(1301,11363487112520941248532),(1302,262466865186185465618499887131),(1303,1585320401457348639),(1304,53332622614559),(1305,2398346975799809458208),(1306,436884901674262566),(1307,414366904007229472),(1308,16711852201),(1309,8228216242957416915008),(1310,6509994015),(1311,8560320698775009566884),(1312,53329871126564),(1313,1540284404713799750),(1314,1535760461839351828),(1315,1387154318989631508),(1316,1724926491542208543),(1317,1031423832416788613),(1318,58337607564905675761115289),(1319,3449175),(1320,3137879),(1321,10920963408737201324040),(1322,28991782972),(1323,255044968012293734397047472136),(1324,900803498021822473),(1325,262468981064678267941168398340),(1326,116560313360519),(1327,3449129),(1328,436899746759016480),(1329,1387141674270367780),(1330,1121496924677243028),(1331,1531277205324841013),(1332,12618036865013211799574),(1333,255046176679795867854066466838),(1334,1396149973036736550),(1335,13134536697924198768681),(1336,23690199102),(1337,549703412597448901392638066830),(1338,3121495),(1339,73751227320063961020416148),(1340,140754200363189),(1341,122060220833927),(1342,386578382959305069783817540949021254909969),(1343,3514711),(1344,16712007861),(1345,436879403780456479),(1346,210013029621815),(1347,1860040527677186103),(1348,999917328065093785),(1349,16711950537),(1350,16712007891),(1351,1531274456545656883),(1352,8412616123095850721344),(1353,140754200363237),(1354,1540282755446382662),(1355,905316444572688532),(1356,19647332235247982129446932),(1357,436900847075950624),(1358,486424497441079328),(1359,26297162157928486757777430),(1360,193520556818497),(1361,12544240884268099321929),(1362,87971199090711),(1363,229254684647484),(1364,11806208974137992675345),(1365,1153027620096827559),(1366,732917933985686871803571765256),(1367,117658348167263),(1368,15385007945872222863386),(1369,8412616116498780954676),(1370,12752183459),(1371,9002875904114224939156),(1372,9003038032051945513128),(1373,1098981675453816996),(1374,9003029036947587162290),(1375,1157562005511995444),(1376,25637544127),(1377,9003042535651304448173),(1378,414364154624098324),(1379,486439342995816468),(1380,12886450351),(1381,176478864769084),(1382,12101455965657785245703),(1383,1720511409311981599),(1384,1098977826827509908),(1385,1585320401457291296),(1386,1531277205324840980),(1387,232759024105042525302038904851),(1388,1540284404713824326),(1389,881516073602648977986883854404),(1390,21542699068),(1391,1531332181376016466),(1392,3579082729299630407712),(1393,1855536379099578400),(1394,436879403981783071),(1395,8560320698775009263749),(1396,33551491928950896100589612),(1397,2150190453584585897409895756611588),(1398,134702926586006),(1399,10920927384338228887560),(1400,118211594076255),(1401,104465886789683),(1402,1031445275242299525),(1403,53330676514847),(1404,64683729892291172672798752),(1405,28723347516),(1406,116558434312327),(1407,62870046267194771252543621),(1408,16712007893),(1409,436900847075967008),(1410,2941225),(1411,716156463458951304),(1412,5704687666),(1413,53332488495135),(1414,6641539488609051615284),(1415,118211594215559),(1416,436900847075950609),(1417,19647073926779507122102294),(1418,9003056068993060806820),(1419,120960573808661),(1420,46734747664449),(1421,1098996520874180756),(1422,869295345343258793),(1423,210012559908895),(1424,855784546461016217),(1425,696373),(1426,22884876348),(1427,47834460553236),(1428,5839167541),(1429,15237506057473788264470),(1430,77378373754332164943773841),(1431,186922815889428),(1432,567608602161261665320271579373110506438662),(1433,46734747598868),(1434,62870636662092569238446216),(1435,186922681647124),(1436,63472786966907651102848931733105393708),(1437,1013420430366113928),(1438,24092983358),(1439,17181909205),(1440,136904298897601),(1441,136905574113505),(1442,105565935476894),(1443,1121523316177813670),(1444,13208364209364596613161),(1445,136904298733749),(1446,23958749244),(1447,123709756727494),(1448,815239503753126021),(1449,118210789040275),(1450,3468402264857574031380),(1451,841868142865338988141386137620),(1452,126037453485803870320500804),(1453,109413689344135),(1454,56628540252207),(1455,25502916693),(1456,130881457447797740938911782),(1457,8781695141208258961583),(1458,136905574113481),(1459,1013410532143866004),(1460,69521019978091384634785926),(1461,91819959591047),(1462,31133234447846165530722324),(1463,9002826357370088792197),(1464,3726625153942800531476),(1465,17181909221),(1466,9445602263832338890911),(1467,1099008066954502340),(1468,9445746393866908729503),(1469,454917444608565289),(1470,968374536138596406),(1471,1153045214095073440),(1472,1121524414547656776),(1473,69520245214845787398537369),(1474,13208332681418627137543),(1475,25637150814),(1476,25637413055),(1477,968373436425642131),(1478,70427862038360383542329497),(1479,100617259638807),(1480,87971199107205),(1481,1008926177124515936),(1482,17181909223),(1483,16711999713),(1484,9445602263833748193440),(1485,106115355779234),(1486,1040435979809603759),(1487,869296994543485073),(1488,103366240837765),(1489,186926976639058),(1490,1044962122310688903),(1491,959382182505652377),(1492,124807187701924),(1493,124806717800596),(1494,968391031027835033),(1495,130303671771268),(1496,8412679160296561352741),(1497,391859900852396063),(1498,9445795929613512597664),(1499,12101424440460393652241),(1500,9445602261084834906272),(1501,1040432131183132807),(1502,1153027619627049120),(1503,255041945254959779763485720598),(1504,1116979574845644855),(1505,1013428127148531847),(1506,616563055420211393316076634262),(1507,118211795796118),(1508,100617462079638),(1509,1612349146651205670),(1510,9187383869000824160409),(1511,169334790332466),(1512,100615380787239),(1513,9003029036947452944562),(1514,47834460594207),(1515,14130498728526183006240),(1516,13208332683068834390054),(1517,391858251920302102),(1518,73751559370474932608876692),(1519,869298093987987519),(1520,6494006103054195196039),(1521,77379554359460933129224351),(1522,104465887043719),(1523,118209782243481),(1524,1153045214430232671),(1525,186922681647157),(1526,12685050031),(1527,1071984270167023814),(1528,9002970490149545255045),(1529,26296534932603932258861087),(1530,3210026235789811384351),(1531,824246703410585748),(1532,7896021713497137275014),(1533,210012559884319),(1534,210013231210558),(1535,13208364209366676987945),(1536,68916630855267512113897604),(1537,1396163717401862163),(1538,869295345343127702),(1539,968380035039117471),(1540,968380035039142047),(1541,1720493269249605694),(1542,13208332681418425950249),(1543,1013416029299310728),(1544,1117015317564457119),(1545,981897982156210240),(1546,71335183682455599869984942),(1547,25502244924),(1548,968387732626989206),(1549,9150553446643297149060),(1550,14094753659933145137199),(1551,116011228913814),(1552,11437229051170506792998),(1553,25502244956),(1554,14020966698481915109408),(1555,1724914395572043808),(1556,208913383825467),(1557,1612345298024325127),(1558,208913383563285),(1559,1603340847884836932),(1560,604183655986723406334272274580),(1561,122060220588179),(1562,8412697195593711812805),(1563,11363649242107862130708),(1564,175926223003680),(1565,108312969494662),(1566,65894390187793823386845316),(1567,58337681405932862709162129),(1568,7932955736241568268447),(1569,118210788769887),(1570,1044931881915957381),(1571,1013429776953188487),(1572,208913383956557),(1573,269902968788186869195566759980),(1574,14020678545081174982748),(1575,999917329071923353),(1576,27985092668),(1577,255035295425001063863829135368),(1578,25502916700),(1579,436900847075991584),(1580,968389382095954055),(1581,130305819279501),(1582,423374103261970464),(1583,7121258459652959781012),(1584,1117010917370028062),(1585,1035941177416278183),(1586,8301904128514842706080),(1587,1387155418836803634),(1588,2150158272886700121074969509773318),(1589,1873554076412198950),(1590,8486502191235465855176),(1591,1040449725382860936),(1592,136354073288905),(1593,73752887671172173986431108),(1594,990909029500002437),(1595,10957829906074121445417),(1596,75264044833085625088704680),(1597,436899745416609823),(1598,89467521238471766490513416),(1599,981897982156111924),(1600,2941239),(1601,50581897461792),(1602,8486358058452854882472),(1603,14942340134597927993410),(1604,134153036538019),(1605,77379074744117759553290256),(1606,19647332235249081641074710),(1607,8560226111637156855941),(1608,70126110207819738898301060),(1609,208913383727149),(1610,1044949476249747589),(1611,70126110207823587592184006),(1612,31132238179530654026563592),(1613,255035295425001063863829135382),(1614,29319919527918515347783700),(1615,7674750867053080666247),(1616,31133455732201210788495382),(1617,16846135482),(1618,999917328065290393),(1619,968389929234120836),(1620,851233662195957792),(1621,495449291633688608),(1622,7674633752569565028492),(1623,869295345343127705),(1624,1387144423049437204),(1625,11437445226701466550279),(1626,1612345298024800335),(1627,16711753909),(1628,7674638256168252850309),(1629,855784546461147305),(1630,208914457567285),(1631,16712007873),(1632,16711753921),(1633,4949482416688578056024804088381572),(1634,1121513419298078868),(1635,905323041642455173),(1636,15827720793143261036564),(1637,968374535937269908),(1638,1035941177416278153),(1639,69521536631063728872407177),(1640,1013428127752511641),(1641,10920927384338698674184),(1642,1044961021390258340),(1643,29319919527919614859411478),(1644,824256598612541575),(1645,25703448636),(1646,51682751266869),(1647,53332622688309),(1648,73753182900152593737392292),(1649,63778253305456582278062212),(1650,16711983305),(1651,1035950523265114246),(1652,69521167673658758919274630),(1653,959370086870941849),(1654,720663361822457991),(1655,87421443252359),(1656,66796730625444760787353622),(1657,87971199090823),(1658,255046176679795867854066491414),(1659,869295345544454297),(1660,968374537145335961),(1661,73752887527039391577047172),(1662,959370086871089300),(1663,9003056068993060610221),(1664,9187550532977523703905),(1665,824256600089026713),(1666,255046176938135870873455444041),(1667,9003074085041173471396),(1668,12618036868861838041110),(1669,31133566511758590756855849),(1670,104465886789671),(1671,1544791303614152742),(1672,981897982156128310),(1673,8560329699926614810820),(1674,1098999269787607236),(1675,31133566480230643780583444),(1676,1035947774888738918),(1677,68009198611779795123699871),(1678,3579082729299831758903),(1679,1855527031841275912),(1680,9445795942809799827632),(1681,968391031162069127),(1682,12544240884268099248148),(1683,1603340847884836900),(1684,1153045214564786336),(1685,87971199082632),(1686,1387141674270367764),(1687,1396151622304153622),(1688,1013420430231675033),(1689,1098999269653364869),(1690,1121517267790217349),(1691,1400676115538296870),(1692,46733606707231),(1693,9187491980684071280793),(1694,16712106177),(1695,70126220825223888821862550),(1696,9002898420463094104198),(1697,122060489285782),(1698,1855518784765788208),(1699,169328482099220),(1700,16712007905),(1701,1153045214564942025),(1702,136905574064329),(1703,1031441426146336915),(1704,46733606764576),(1705,100616455241875),(1706,1031427680908943508),(1707,70126147096801536703266948),(1708,1031445275242733716),(1709,8449599694788474871961),(1710,1044958822098567304),(1711,968373436022988947),(1712,7859218305040390627481),(1713,869282149525799060),(1714,905311496300576903),(1715,136904701288617),(1716,1067452079008948356),(1717,8301994206003068993669),(1718,905316444102901908),(1719,905324141154082951),(1720,1040432131183288470),(1721,959366238378950809),(1722,108312164221061),(1723,1121520017173348560),(1724,3615931166605422510100),(1725,968374535467376775),(1726,2924853),(1727,118211594543254),(1728,1013416029299327124),(1729,6235715653377287422097),(1730,1153058410180960457),(1731,1098995421161300116),(1732,1008928925903593630),(1733,1008928926910234782),(1734,16711950517),(1735,11806208975237504303121),(1736,1121499673456427156),(1737,9445746397715199697049),(1738,16711999669),(1739,1396151622304178198),(1740,17181909173),(1741,16711852225),(1742,16711983317),(1743,227054990139423),(1744,968389381894627481),(1745,968374537145360519),(1746,13134536697925339783204),(1747,3800484172986658979881),(1748,824256599686324359),(1749,1878054926522425394),(1750,1441187619047702559),(1751,436900847075967007),(1752,53332018708511),(1753,8301827550826086908040),(1754,7932924198398115102855),(1755,1098994319703179412),(1756,9445746396615688069265),(1757,1067469673342738564),(1758,12617996332616565317651),(1759,959354691829022867),(1760,9445746381771072995481),(1761,210014103674967),(1762,968391028141875336),(1763,58337644489923968843964578),(1764,123160269398220),(1765,12986944727637813362705),(1766,905324141086974097),(1767,84122707066889),(1768,981897982156013608),(1769,186922681647172),(1770,16711999701),(1771,7932820615056929751176),(1772,1585320401323090000),(1773,98966247743509),(1774,15089914069593136472110),(1775,2150190453584401461496005454520324),(1776,73751559383985732564910244),(1777,1031427681043259561),(1778,107598198429891477224464425),(1779,477901681430002254060400590996),(1780,860288145685758111),(1781,25691666153878105062809606),(1782,1040432130579153043),(1783,869299743725289634),(1784,1040432131384615062),(1785,3914970574274578424721608767750174),(1786,6235720160275651002503),(1787,633893309312749000191349375135),(1788,8264965591174996852832),(1789,8302039248048468779060),(1790,83568588398613),(1791,557128332270357122014387798046),(1792,100616253898804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676382,get4 s2676382 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676382 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f4701c10d14ed 0x37fc48a888b103e 0x26045ec4e059c02 0x125c2f54e0794d2) (w 0x1d745a18822892f 0x72c41080f31032 0x29943028bdd1372 0x3804413880f0cfa)) (q (w 0x1dac703879c8ebb 0x45c0f8820b0ede 0x26e40f080f3023a 0x19f45328a7710b2) (w 0x1d746ed8605100e 0x15e470283931c02 0x1ff426980cf0ad6 0x15e42b580cf1c0a))) (q (q (w 0x26064c08a688ebb 0x1d9405c83431661 0x2b4c66b8a9b0c72 0x10342a184d3135a) (w 0x2f6c4134a77872a 0x24c2598c0f3021a 0x35b447983d31b9e 0x134c5988df1123e)) (q (w 0x1d7440386051236 0x2d7c1804931819e 0x1d4c49b867d05be 0x19f45ee80f31256) (w 0x24c41c980cf1c02 0x4343f649318eba 0x2cc60798bdb101e 0x29dc0c48a970fd9)))) (q (q (q (w 0x2204067888f118a 0x82c69f48c5872a 0xffc59888c50bfa 0x37fa1cac4d3072a) (w 0x23166ed80cf17aa 0x225446283951115 0x110a1cac75d1262 0x37ca3aec4bf07ce)) (q (w 0x27344038a291b8e 0x33c4608827070a 0x8bc5a58858918b 0x8be532867d1502) (w 0x22dc40f8df91329 0xc646e3877290b3 0xb7c08e8de9022e 0x78411788589263))) (q (q (w 0x231433e8a6515a2 0xb7c067856b0af2 0x21660d78c64845f 0x43466b818f104d) (w 0x76c62f48c581e6 0x231416f89951792 0x201c2a88859122a 0x8bc06784d31182)) (q (w 0x2b444ca8bdc90b3 0x24dc5af48c585be 0x2314079892b0ea6 0x8bc42c867d0602) (w 0x8be0678e0105be 0x222c407810d1b01 0x237242cc56b0af2 0x27366c081af037a))))) (q (q (q (q (w 0x43466b818f101d 0x1da429c4a2981e6 0x203c3e18023031e 0x22341b183850d42) (w 0x220433686790636 0xcf458840238a8a 0x360c0d082310f9e 0x262438b89b08463)) (q (w 0x1d940aa80430802 0x165c54d897319ae 0x33c118880f031e 0x134c2a28a291102) (w 0x28a401189b9110a 0x21644e6888b0a8a 0x8bc44a887f1bb6 0x1c12011c0cf09a6))) (q (q (w 0xe540114155963a 0x8be5ea88268047 0x134c118c3531665 0x1dba38bc023072b) (w 0x1e744dc855116da 0xc08880ee90b3 0xb7c6f349cd817a 0x974471833b018a)) (q (w 0x37bc18c82030412 0xbf433381db03c2 0x1d343da8c550e86 0x217c16f8551166e) (w 0x25a64b48d1a8677 0x15445aa856b122a 0x238c072812702be 0x13b407980bd139a)))) (q (q (q (w 0x230419d885f0a0e 0x252c5fd412789a6 0xd8c1c28745104e 0x49c2698307166e) (w 0x26e45ab41279182 0x15e449587531312 0x2b440f089311026 0x134c3028a650602)) (q (w 0xcee079867d05be 0x49c19d86ad0fe1 0x1c146f78cba8677 0x19f416f8d9115a2) (w 0x55616f81548c0b 0x1e9454085fd10b1 0x181405e89cd02aa 0x49c33e84ed0676))) (q (q (w 0xe8c344433b81e6 0xcec41b8ab51912 0x2cca19dc1270cfa 0x9721d1c4d3067a) (w 0x76c2de80c3157a 0x1e944fb8de30ee6 0x37c433e8ab70746 0x8240e28bc9060e)) (q (w 0xe8e16f8127063a 0x5544ca81db13ed 0xcec18e81c50746 0x8c16f8717024e) (w 0x5565248b1e824f 0x18341d98ac10ca9 0x2afc34b833d0592 0x2b1c4a587b50c4a)))))) (q (q (q (q (q (w 0x154459b87450e9a 0x1c5c44a84d310fe 0x1a5a011c023024e 0xd4c2a8812784b6) (w 0xcee26988f304b7 0x8c40678349100d 0x256441384d30676 0x42c471433b9156)) (q (w 0x25a44604349820a 0x24dc616433b8676 0x2d544958cd70ea6 0xe8e269856b0a86) (w 0x3cc1d1833b1229 0x22ac4ac882710be 0x35b4479433b8046 0x8c412d80cf100e))) (q (q (w 0x346a118c33b09a6 0x2f7a302c85f0352 0x1ed43508b5f0592 0x2e8c3a2874d1296) (w 0x15ac40381a1026e 0x8c44608605122a 0x134c4ac88270676 0x372a118c0231156)) (q (w 0x331c1a4433b833a 0x181647988070346 0x17ca32ac4cf0b65 0x1f5a2f9c8f30c0a) (w 0x1a447146058b0a 0x134c4b38aa28d5b 0x101413b88f28e2f 0x8342868059123e)))) (q (q (q (w 0x1d14034892f0482 0x216c0728ba311c6 0xfec0f184d30c06 0x2454403891b0726) (w 0x4cc03888e2841b 0xfec3a482779bea 0x3f441388070346 0x134c48a820d01e6)) (q (w 0x2e8a106c91b1156 0x150c1a9885b164a 0x8c2698393041a 0x26c2106c2311236) (w 0x1ecc4978997067e 0xcf434b8b330f5a 0xcfe2a884d31aaa 0x189448f8ba919c1))) (q (q (w 0x2ccc5638b6d067a 0x15dc2b9833f019e 0x209c2f985510176 0x78c34084d312b2) (w 0x2ec1d189148177 0x8c45580bf100e 0x91205dc2311236 0x39447180690c06)) (q (w 0x201c0d083fb04ee 0x2ec07980fd104e 0x83446088151066 0x78c011885f1156) (w 0x1e6205dc2311236 0x18346a4420d820a 0x9de2a18d1c8463 0xcfe2e98dbb0b9d))))) (q (q (q (q (w 0x113424883fd0891 0x65c3ef43fb9922 0x20564c58aa28be7 0x19f4419c60d0d15) (w 0xd46dd40bb8176 0xc5241bc5d30b9e 0x1c1a18ac40d03fe 0x8c4445470791ae)) (q (w 0x8c43e8277112a 0x2a5a42cc0bb110a 0x256440781a30e92 0x1844269815110fe) (w 0x62462b887e90b7 0x3cc407813b070e 0x150c2b583a312b2 0x225403d885b1116))) (q (q (w 0x216405d802310fa 0x22fa011c0bb0fda 0x37c47140bb80ae 0x18b41f285d08747) (w 0x268c5288a9490b3 0x8a42dc5770802 0xdbc60e48bf9652 0x112424884289263)) (q (w 0x37a40a54959888a 0x1c244eb8c668297 0x259e169836d061e 0x207a106c10b0419) (w 0x29d4495496997b6 0x24ae2a1856b0d2e 0x34124c5cb5b078d 0x276463349b189a6)))) (q (q (q (w 0x27de147821893b3 0x285235bc6b70c55 0x36c278874d0f6a 0x13ca514c54309a6) (w 0x293c2848401123a 0x1ef43df853b1312 0x15e436780f501f6 0x2faa07acbdb163e)) (q (w 0x22aa07dc2d313b2 0x28f441344019782 0x14ee26185b289e7 0x2f6248ec4c10cb9) (w 0x17f434649d98f06 0x293e2b58b549493 0x29460e181c5047d 0x2d24b3c9671155))) (q (q (w 0x27b41ee4a758136 0x137437d83db14ef 0x74c2db8c7705ea 0x7442eb42f585a6) (w 0x175e40a859487b7 0x29da40ac4ad176d 0x171c3bf87750dd6 0x29de16985b703a6)) (q (w 0x85c54ac0bd0639 0x3be57e824b01de 0x31a255ec66113b5 0x2a2c44243bd877a) (w 0x20e44ca4abf9116 0x2c4603588e29583 0x2c961f681e90ba5 0x2cc6420807b13cd))))))) (q (q (q (q (q (q (w 0x1ba43c386f707b9 0x16dc384870d125a 0x29f237bc2d303a6 0x22fa599c15d0106) (w 0xe1441348bf9242 0x5f42bf895e966f 0x151464e4b43830a 0x2cd615c8b3496ab)) (q (w 0x1b22588c0731621 0x1bdc16346c98c7a 0xb1a5abc36d0def 0xdb462e49839306) (w 0x8946f48d0c96db 0x1a741b38ae8976f 0x252c5c34bc18d42 0x30762f68d0697bf))) (q (q (w 0x4ea616cde90f4d 0x1d4c0224c55821a 0x134c5aa40458dca 0xb4c6334b558ad6) (w 0x317e0e682f098af 0xbca634c05f0451 0x32ee169836d131e 0x316a670c06511c5)) (q (w 0xb7c4644c5b8902 0x292e16f8a4a9193 0x2162106c10d0419 0x6b439b48598c02) (w 0x2c963408b248e6f 0x296a364c5f70d91 0x15443914a5b8782 0x27e005809e9a0b)))) (q (q (q (w 0x2f7218ac0ff0629 0x74c1ee4bdd880e 0x23560c588d487bb 0x27a628c35718a1) (w 0x3bc63c409f88ae 0x3be16f87a50602 0xf725f4c18917d1 0x181263cc9ed0dd2)) (q (w 0x35bc1d146058afe 0x4340d18b671722 0x1d3c5b087448747 0x4f427c844296c3) (w 0x341e01883fc89f3 0x4d246dc8db073d 0x1c2c1894d0d80da 0x2efe0fc8bbe9a37))) (q (q (w 0x181268ec0db1109 0x34fe2d985ad0986 0x1d5c3888787064d 0x11c41fb43278eb6) (w 0x12ec2d544398872 0x35560cc87c68eb7 0xc726b7c03309f9 0x2ca6c0c1c7038a)) (q (w 0x36046164dbb973e 0x161404d8184985b 0x257e4af817c9b8f 0x1bca148c29104b9) (w 0xfe21a0c341069e 0xb54179434f88e2 0x3c00983c49b9f 0x376e1fa83ef08be))))) (q (q (q (q (w 0x30d400983c90a05 0x140e22f800f0012 0xefe1df83c10a11 0xb4c0e981cd02e9) (w 0x142a0bac309017e 0x36f21e0c57309b2 0x25c5a1450b89b6 0x2bfc24e85aa9687)) (q (w 0xc41fa88690a06 0x13fc27084fd07e2 0x21a60838dec8a07 0x1ab2057c097015d) (w 0x2c5c17c46ad80e2 0x1bd43cb4b178f62 0x1e9e6f787a68f2f 0x33c11586fd05f1))) (q (q (w 0x1bf609d813700ba 0xe3261ac34b116d 0xb4c1c6498f931e 0x379e27084fa9b7b) (w 0x1e1c61b80d707b9 0x1c2438689d70dd2 0x1ec50243dd85a6 0xf4625483d0940b)) (q (w 0xe426f6c4d90895 0x30da1c8c24b049e 0x1dfc37586c513de 0xb4c0e98a771a4e) (w 0x3cc4044a7783f2 0x30de18c831b03e2 0x2bbe5ec8b0515dd 0x2a7c188865f1a6d)))) (q (q (q (w 0x2c166be82f8953f 0x172269bc1f917b1 0x2f620eac1d507ae 0x24bc4f6850f171e) (w 0x12d42234b8f880a 0x37c605e80ec9afb 0x19623d5c2ad0f55 0x117c1e44df38c82)) (q (w 0x37e63318a689beb 0x37fe12582b90049 0x1672242c3410909 0xe7a2a4c4a90a92) (w 0x12141b4839f854a 0x4d42718ce286d3 0x92242cc7509fe 0x4141e24e058136))) (q (q (w 0x31d424284fd0216 0x250412b86a0890b 0xe7a12bc37b01fa 0x9ec012439f86de) (w 0xd8c53849418166 0xae412e4e098b2e 0x382e06782f88573 0xeda644cc89105d)) (q (w 0x15e412b4e0d834a 0x380e0748e0284af 0x2bce1c2810d15e5 0xefe1df850b11e1) (w 0x2102285c0991bfd 0x29d2478c1c5140a 0x241e444b7896e 0x27c64f88100940b)))))) (q (q (q (q (q (w 0x1ae253ac11d0641 0x36b2206c6f3081a 0x3ac3cf4dad8696 0x383e1b88dac9bff) (w 0x84453a4e119046 0x7a41fa85d494eb 0xd2c0cd8a269c27 0x34dc64086c69c2b)) (q (w 0xdb470a4e1783f2 0x207a70cc1d305a6 0xdb44314e1b821a 0x387e08a89929c3b) (w 0xf4c26e866313b5 0x318c18f49db83a6 0x388e03988789c43 0x1452712c4df0a25))) (q (q (w 0xf4c30d4c1f983e 0x2fbe31e8bee8c37 0x13c2713c66b0a25 0xd8c66f4e29948e) (w 0x152c1ab8a9a9c57 0x182c65f88b29c5b 0x1304320826e9c5f 0x2bda718c24b089a)) (q (w 0x152c5084e338696 0x7da71ac3530336 0x189465e41f783e6 0x1acc29f873a9c6f) (w 0x15542d54e39811a 0x16143ad457f8afe 0x38ee08a83208eb7 0x36cc19982c504b9)))) (q (q (q (w 0x2cd46e3809b02fe 0xc7259ac1ad0972 0x82452e8e3d85be 0x372e6e588e49c7f) (w 0x19ac3b885310025 0xfec0b8816f0cce 0x1ec11c81dd1c62 0x2f34672843b1372)) (q (w 0x152c3da87691b96 0xafc2ad86dd142a 0x4340a588f70c1a 0x2bdc40d819b108a) (w 0x221a0b7c34b11ee 0x4e471f87d519be 0x166a2adc56b021a 0x30143b188b3033a))) (q (q (w 0x1f6c17384ad12fa 0x1dc034877111ca 0x15ac2ad807100f6 0x212c3b8455b821a) (w 0x1b76038807b00d2 0x145428b85890849 0x19b433a89b9179b 0x1f6c443816f0636)) (q (w 0x67c71f87d51166 0x1b7462a8139070e 0x8e447b855b11ea 0x19b44194239821a) (w 0x5bc086831b0ab7 0x1f6c1c388b312c2 0x38fc3ea8887033e 0x5be0868c550272))))) (q (q (q (q (w 0x2c841b182310471 0x1c4034877105ce 0x164109416f82de 0x1a62109c5e90bce) (w 0x36c2a882f31412 0xd6c5cd423986ae 0x2ef45ba8be30d33 0x36c5228bea9067)) (q (w 0x2916208851292c3 0x2912602c3d3185d 0x30f448c4a458b02 0x4c0048d19078a) (w 0x36c17a4c2f801e 0x1e643d1879d0ed6 0x346608481130ec2 0x372e248800f0849))) (q (q (w 0x1aca71fc0db1a59 0x14a42c640f981f2 0xf12294c5190a2e 0x213a720c1230236) (w 0x52721c3510686 0x1e403987c9020a 0x317e1aa8c5e802b 0x391633686751b0d)) (q (w 0x391e1e383c90a25 0x15b45c787631541 0x23da3b1c8f905be 0x1d8e47d87631b1a) (w 0xea40b886851789 0x1f541d5820916d6 0xc74183867d0d12 0x45446282df022a)))) (q (q (q (w 0xeae33e884511ea 0xeac2fa87631701 0x292c5b783af1166 0x434083881b0ee2) (w 0x21146c88cd9118a 0x2a046cc867d05be 0x152c3658ae28ec7 0x23ec0c4856b1702)) (q (w 0xc740f8821116d6 0x2a043b187d5139a 0xeac6c688f705be 0x28544a68dc28757) (w 0x1f5671988b28ec7 0x214a4a6c6bf13a1 0x206c590885386c6 0x19b4459834d15ee))) (q (q (w 0x221c2fa868b197e 0x27465cb88f70756 0xab403183970455 0x1f1438f8dac872f) (w 0xeac4438371163e 0x43440d811511ea 0x18dc51686ec95c7 0x258c2e281f515d6)) (q (w 0x1c044f6877b0bbe 0x16dc1ab838d0df6 0x377c687851083eb 0x37bc12f81f50cc6) (w 0x74c6428ad706c6 0xd5c47c8bed0b6e 0x17fc4368b990cda 0x54411881af0d12)))))))) (q (q (q (q (q (q (q (w 0x3cc42288fd118e 0x41c0888771002e 0x239420288b30d4e 0x274447d8ae31c5e) (w 0x23d42bc83ab110e 0x7d6086881b022a 0x15e40fa8a3111ed 0x45447a83ab110e)) (q (w 0x2e6a0fac10d1036 0x1eb450a451185ca 0x1b2c5e8897c918f 0x7d41d58887118e) (w 0x231e2b589d111f6 0xa5410b8a5d19b1 0x1a24336831b063a 0x2bb2516c6a50462))) (q (q (w 0x231c5c0868b1c56 0x28b447b88870ad6 0x231e1d589d103ea 0x2e4409d8d7b0ee1) (w 0xab44b58a149463 0x28c40c4819f0fb6 0x212c1a68af71036 0x1a2c353860b1166)) (q (w 0x221c43681bf0d12 0x27440fa8a2d11ee 0x1f6e46388f50756 0x5bc65f87d51035) (w 0x28b447b87db0c1a 0x27441d5888703ea 0x30520fac7f902df 0x17aa1d5c44d08e2)))) (q (q (q (w 0x1b02238c1c50392 0x17fc33c85d31ad2 0x1f6e3068a508fab 0x3782463c2c914a1) (w 0x70c0e3824d0cfa 0x38643b0496b84b2 0x27465458b31109a 0x1d843b58b571089)) (q (w 0x1a1c11886790cf6 0x1c0068a810f46 0x2e5c42a46878022 0x38ec42687990d0e) (w 0x71c40b838f15ee 0xd3412c8253038a 0x443b98a810f46 0x802518c00d000e))) (q (q (w 0xa1402080b90042 0x365c53182f3043a 0x1c7c38886c50732 0xb4c51a89a90f8a) (w 0x21341a6883b06da 0x71442a85e9172e 0xa8c41a42018392 0x279c58087db0dba)) (q (w 0x213451a81f91056 0x280410085d90d0e 0x2a043d18a31021e 0x1c00887731076) (w 0x260c5314201801a 0x2df43cc421d86da 0xa1600680070022 0x1dac3b081d30439))))) (q (q (q (q (w 0x1c00885ff0c1a 0x215210ec34d001a 0x20ba10ec21d0bea 0x1dcc100821d12d6) (w 0xa1400680070022 0x8766408d368403 0xd346a24285858e 0x2134151856b12fa)) (q (w 0xa1441582310fb6 0x8341c7468786da 0x443cc8ab51b02 0x964129800d000e) (w 0x1c00889d084a7 0xe3e420860b001a 0x21243b982530d0e 0x344b587a30402))) (q (q (w 0xe3a343c011000e 0x17a431e84230856 0x21542fa82530bd6 0x1dcc0e481c50d0e) (w 0x217c4b587a30402 0xe3e0088007001a 0x18f43218d850845 0x7140068b470bd2)) (q (w 0x19e40e185ff0b9e 0x7fc0ec46878392 0x1b143638c03058e 0x1a543db871f0e22) (w 0x1e74129836d05a6 0x173c312834d0d0e 0xe3c42886790bfe 0x1dcc41d81c90386)))) (q (q (q (w 0x25ac3d182011092 0x44003800d10be 0x3424b41d98fd2 0x35ca100c1c9038a) (w 0x145a129c1c3038e 0x137c08a8c4f19ce 0x32d4201842e871f 0x35406e8000892f)) (q (w 0x1224368468785a6 0xba407881368913 0x440ec880b0342 0x13b43f4800713fa) (w 0x60424c817e81e3 0x10fc21241818a32 0x1d5409d85170b12 0x1b7626f81a11602))) (q (q (w 0x7240e18601147d 0x176436e88e28fb7 0x4400387e903b2 0x27f40788771001a) (w 0x3400380110f2a 0x2852078c80b0fd2 0x4dc1698bcf1412 0xb1c3b046dd8fd2)) (q (w 0x1bec1b1823b1266 0xd845e783b50772 0x1b7442686a902a2 0x93442f81370276) (w 0x96400680070022 0x202c0d082d305d2 0x1dba0a8c1d90fd2 0x182c3b5876119ea)))))) (q (q (q (q (q (w 0x1c00885ff0c1a 0x4447182d3001a 0x544079800d000e 0x32fc42f40f181e2) (w 0x2132078c1d901e2 0x6e40ec4151947a 0x1aa4541884c8dbb 0x8ca405c1d90d12)) (q (w 0x8ce37b8de506e6 0xdce35389ab1081 0x1dac53b86290466 0x1d840fc880b0cf2) (w 0x3400380110dba 0x8ce0ec80f105a6 0x1a240ec86a902a1 0x4411987710cf6))) (q (q (w 0x238c078800d000e 0x3c60068011000e 0x29fc3e18b871569 0x9344ca80f30a1e) (w 0x2f9c4248405038e 0x15e41b987e903b2 0x9344ca820d102e 0x7645f38849038e)) (q (w 0x4400680070f32 0x4407888e30fd2 0x20da078c00d000e 0x265c69288510bfe) (w 0x7240e18b5f0f66 0x10ac06785510cfa 0xc0c6b98c89108a 0x71c3f4885f0cfa)))) (q (q (q (w 0xdcc0e180f1105e 0x2c52078c1d910be 0x1e720a8c1c90386 0x31e438041c781e2) (w 0x2de20e4c2d30df6 0x1c0e3420d8352 0x16b20e3c011001a 0x15542d6423388e6)) (q (w 0x43c4f5424d8afa 0x1b760c6881686e7 0x1bde169834d1919 0x202e1da89d50771) (w 0x185241ac68309f5 0x19b46d446158cf6 0x16140d1809e9077 0x21462c08924813f))) (q (q (w 0x269a4b5c57d1249 0x133c6dc497d8322 0x39c28049838d56 0x37c0728794934f) (w 0x41c08887949357 0x279e0748cfc93a3 0x27ae03680650f29 0x10cc232840914b5)) (q (w 0x325a232c3d3086e 0xbda209c5fb0826 0x2aa2391ca0d0e46 0xd5c4b04a01833a) (w 0x24b408184ee92c3 0x106c5f741039312 0x1ce639c85009463 0x173251fc0371add))))) (q (q (q (q (w 0x161c6a14a518c5a 0x289e1a68a269553 0x2a7e0fc8405153d 0x331255ac4df1989) (w 0x2b5e26f80370066 0x972571c6111601 0x376a58ac99505ca 0x1fcc28b8523092a)) (q (w 0x155c29d4b3189be 0xf8623183e08a77 0x2d1e1a981970741 0x350a5abc6a516e5) (w 0x12e46bb4b5f8afa 0x246620a891896fb 0x27ca4d3c3eb134d 0x27ce2db8a1d03f2))) (q (q (w 0xe344f983d70391 0x123434f49f385a6 0x1044a58e391346 0x154c38c802101a2) (w 0xe6c5138a99191a 0xdb41698a331422 0x33c0dd4a2786a6 0x2e1e0c88d8e9703)) (q (w 0x24725c7c0791ab9 0x42428b491d8c62 0x2f462b58a9a979f 0x300e61e84110011) (w 0x148c249847318fd 0x30f65a0887e982b 0x31fa332c3ef0cc9 0x16c42d684b90aaa)))) (q (q (q (w 0x1a940d1853b1bf6 0x2096412868898f3 0x16b42d984c31289 0x22341858888928b) (w 0x31e44438b57104a 0x57c0d189450a66 0x133c3e780630946 0x8c443084c9110a)) (q (w 0xd4c66d89a28617 0x2234685888e904b 0x22245ab8abf172e 0x221c299830b16f2) (w 0x8c463c894510c2 0xc2e0d1815f0b22 0x1d024a2cb3f110d 0xa7c052470b8e16))) (q (q (w 0x2cf659e8bfe853f 0x6442fa8c53111d 0xdac44282ad00c6 0x4f401680b697ff) (w 0x1f3c0d6806d099e 0xa8c1188861055a 0x2b2e5658b4698a7 0xd4c63cc371146d)) (q (w 0x1f3c0c88c829903 0x203c1b885330b4a 0x1f12641c6a50616 0x320c2b186a102ce) (w 0x1a94185880f06e2 0x2443e7416798a6 0x1c3c05286d715fe 0x11f41898b7b176a))))))) (q (q (q (q (q (q (w 0x31fc0fc837b08fe 0x1a240df858110fa 0x5c00188911102 0x16444f08b9101e6) (w 0x21fc354830b101e 0x223c2db823110c2 0x59c5ab888d172e 0x148c60a85630a66)) (q (w 0x342c61e888695ff 0x30565ab888d1112 0x2dfc57f866b12ad 0x21844478c150d12) (w 0x14cc0018231172e 0x278443f86a9110a 0x3524305859102ce 0x1aa63528b3e82cf))) (q (q (w 0x221444685511a15 0x17d4447823110c2 0x2a2c35488871a92 0x1544640495796ae) (w 0x16cc0c489e115ff 0x16042be8c7f0986 0x1aa444389571112 0xc2c40781670b22)) (q (w 0x329444449578d4a 0x2ffc156887d12fa 0x169443f84250f9e 0xc4ab8d3b16fa) (w 0x35242fa8a8b02ce 0xc2c407823110c2 0x2cfc51641678d4a 0x223c68588848b4b)))) (q (q (q (w 0x21844abc5f50c16 0x2ffe44888870046 0x7e43a0821d157d 0x2cfc5ff421d8b22) (w 0x16842998b57111a 0x4ea3a0c5a10d1a 0x182c68c8bff999e 0x59c18482310bea)) (q (w 0x1a342ab88870b46 0x31fc5ab86890cd6 0x22242d085230b02 0x10ec5ff4c158e82) (w 0x21f408a8b8d0bc6 0x1a24335866d182a 0x168c3a088890d1a 0x6b432a443b8b42))) (q (q (w 0x168e156897c8b43 0x22245cb821d111d 0xaec2618c7f0afa 0x21845ab888d0b66) (w 0x1a94185880f0462 0x1ee45c3421d8876 0xdec10e89e11346 0x8c443085630b22)) (q (w 0x16843e7830b101e 0x169210ec43b0d4a 0x87443e88dd172e 0x379a10ec1670d4a) (w 0x237468c430b8cf6 0x15444ab888916be 0x31fc1fc830b110e 0x22342d48b7d0986))))) (q (q (q (q (w 0x218410e816716ae 0x1a345458b970462 0xfe608487a28617 0x1a243358515124a) (w 0x25120b3c21d02ce 0x14cc0b388891a16 0x2afc5cb888f0616 0x21845ab888d0b22)) (q (w 0x44c1fc41678462 0x59e3528166843b 0x1fb2185c6631545 0x10ee44583f982ce) (w 0x1fcc08f81191c8d 0x169600180ec823f 0x1c922f1c4d115e1 0x1d5232ac7110f0a))) (q (q (w 0x1d9c2ca47258242 0x7da3b3c5430e83 0x18a446b478585b2 0x189c19287068f73) (w 0x1f0434986970c52 0x1e0c3c38711126e 0x19543df43258f16 0xc9232ac69f0f8a)) (q (w 0x1f042a1861f0c3a 0x1e0c3c388871312 0x17fc4468bcb167e 0x1a9c660868d110a) (w 0x7e444a88911102 0xc944c4861e8e0f 0x75437043258f06 0x2a1c3bd862905b6)))) (q (q (q (w 0x1d143a582630f36 0x30123dfc61f09aa 0x1dec18985c50f72 0x16dc3a7874b0e22) (w 0x211c0ea8a5a8f73 0x198c1888709125a 0x3cc3df87b91546 0x177c1ff84090a2e)) (q (w 0x221c3358543064a 0x22444408b3f0d12 0xc462db888503f2 0xc9649383bf1bd9) (w 0x1dd453f81d50b8a 0x34dc36588090f12 0x16dc18888890ad6 0x1a3444285ff111a))) (q (q (w 0x18dc31c86a71982 0x224444081f90e0e 0x19a43454311912a 0x1a9c5ca43bf9a02) (w 0x2254188888f0813 0xe140908c1e8623 0x22240df87ec8e0f 0x223444385431a16)) (q (w 0x2614442888f0cf6 0x21f466084091a7a 0xc4610d88950622 0x225418881b910c1) (w 0x1ee619e8bd08623 0xc4644a83110875 0x19da21dcbd70d41 0x2f406085150a56)))))) (q (q (q (q (q (w 0x2cc406386768a57 0x14ac27f85010a4a 0x14962dd867f09be 0x1efe6ed862d16ed) (w 0x146a292c0050a49 0x127c14f47f38242 0x127e2b88928853f 0x15c41b88a710b31)) (q (w 0x235e0878d429103 0x115c2488e250ab1 0x30ac659449188e6 0x300c6be8c7e8ab3) (w 0x2644a048dd905e 0xe1a0d2c2b5034a 0x43c50d42b5821e 0x25160398ce29253))) (q (q (w 0x28c24abc44d1b11 0x122c217497d8bda 0x27862b784a50d3a 0x103a057c065015d) (w 0x28c62178437007e 0x29c62b784a50b29 0xc7255fc41f0a2d 0x20f2578c2e70236)) (q (w 0x2fc241ec2cd0d56 0x39c4024b3181ce 0x44c4698424900b 0x59c26f8d351baa) (w 0x39c44a8ab507d6 0x37242894b87843a 0x59c69a8d87170e 0x39c26f88950cf6)))) (q (q (q (w 0x2f7c18f4b87843a 0x209434b887d0f5a 0x1a2c6ea860b18c6 0x222c2a583530cf6) (w 0x21fc28b8d7f0ac6 0x2254188875502ce 0xf1a0b3c4df170e 0x389453d8755017a)) (q (w 0x2e364698c6c970f 0x14ea5e5c1670fd9 0x2c2d24bd78d56 0x2f7e33385308b4b) (w 0x16e25f8c67b09f5 0x2e1e26f8d35170e 0x1b1406d8a4714cd 0x291e3b289890eda))) (q (q (w 0xfda199c3330521 0x1c52018c03108f6 0x1a5c2bb87e108de 0x1ea434e869f0d2a) (w 0x1bec362894b0f6e 0xcb4138829087ef 0x145c21f8ccc8523 0x66c42b443f9afe)) (q (w 0x215e0908d708f53 0x285a20cc4191245 0x9f455d44e989d2 0x1a042dd81e70b9e) (w 0x16ec0f3833f0be2 0xcb43a1433f8d02 0x17c406483068be3 0xc1a2f8c6810186))))) (q (q (q (q (w 0xcc419a8743017a 0xb7c2dd85f10cee 0x38c19f43318d02 0x79c2e7827d060a) (w 0xb7c2dd820f04ba 0xcc400880050d02 0xcfc16f8a94867f 0x173c13e83048be3)) (q (w 0x97250bc68103ce 0x17a42f88a17053a 0x16ec0088331067e 0x20dc3a3429d85be) (w 0xcc634081e9164a 0xc1412e84eb17a5 0x108c41b862f08ae 0xc0f48b250b9e))) (q (q (w 0x71410883c70d02 0x16ec2f485e716c6 0xf120e2c29d05be 0x174c01a88370832) (w 0xb7c2dd81e7142e 0x17aa01ac29d0d02 0xb7c2dd821116b6 0x190c53c88e2867f)) (q (w 0xcfc1e285cd09d7 0x71414e86810b76 0xcc616f85bb0662 0x173c3218a7910bd) (w 0x16ec0e283310386 0x1f6c10041c58d02 0xcc63408cfe8403 0x13846ed8a51001d)))) (q (q (q (w 0x15c19083350cee 0x1a0416f85e50846 0x16ec31f833104ba 0xcd631e81c50402) (w 0xcfe2e98ae70789 0xcfc211c1e909d5 0xa7419a85eb0422 0x71410085bb0d02)) (q (w 0x84419f8c3b0b9a 0x1a042dd83350bd6 0xcd60e28201053a 0x8441e381e9067d) (w 0x1a042dd85e90bce 0x8460e28201053a 0xf1c2e686450881 0xcd420c8b2507d2))) (q (q (w 0x16ec0e282010422 0x1e7a0e2c29d0d02 0xcfc0f48c3b175a 0x1a042dd81c5053a) (w 0x328c41487e88403 0x137c33b820104b2 0x1a042dd82df038a 0x84620f89228403)) (q (w 0xf141f9863d0011 0x174c21185cc84b3 0xd412e868f04b2 0x17ac2f38471041e) (w 0x80414e868105be 0x83e2dd81c50422 0x24347863f04b9 0xf1c0f485d307e6))))))))) (q (q (q (q (q (q (q (q (w 0xa7434082df006a 0x106c2dd82110402 0x330a01ac1c5041e 0xd400381c302a2) (w 0x844100820f082a 0x1e34085bb038a 0x1a040f483f30ba9 0x1e2f68006806b)) (q (w 0x1a046f787051585 0x7160888bba82a3 0x207a018c0310ba9 0x2222100c7df0322) (w 0x2582107c8f51612 0x1354558425989a6 0xcd60718dfe853b 0x380a19fc2ad168d))) (q (q (w 0x39c471441f8d06 0x1304224442381c2 0x1b42275c3e308e3 0xe6c34d828708ce) (w 0x119e6128c290742 0x162a2e6c2571035 0x2d4a2c5c44d08a2 0x17566d1811b0efa)) (q (w 0x368c6b884250a2d 0xe6413386948bcb 0xf5c217426786a2 0x186438a84870c56) (w 0x121c01e86b287af 0x136426d86d107ae 0x1e4434e850f0a12 0x1bcc37a86f1109e)))) (q (q (q (w 0x1a7201ec94b125e 0x1f5a1ebc6a1051a 0xe62243c5550aae 0x136e1b6835315ba) (w 0x1c92284c11513a1 0x161c46b45eb8b06 0xcd607483348be3 0x384a31fc1a71b8d)) (q (w 0x12400a46438d02 0x191608a89c6802b 0x25aa33bc5ed17dd 0x139c5e7468f89ca) (w 0x5461c181508d37 0x1242359c1111b69 0x18643cb44918926 0x101e20388c48e4b))) (q (q (w 0x30ba3bec6ab1065 0x11e41d5479188be 0x104e22684128757 0x140a081c3d30205) (w 0x4745a1447998ea 0x1e5e2c28b348a07 0x3ba419c3531595 0x62c59940ef8cfa)) (q (w 0x22060ca8880909f 0x119a343c08d0d0d 0x6bc69444679846 0xa3c10948c58d56) (w 0x26d2109c6570bd2 0xa3e0d788c50a46 0x390c3c648d78d56 0x1e3631c86190df2))))) (q (q (q (q (w 0x1282491c44d0abd 0x36843cc49618972 0x29e24b5c3c70792 0x274630689c78d4e) (w 0x150250bc51f0d2d 0x37bc18c45418952 0x896610822494a3 0x1e8253cc0e50379)) (q (w 0xbf254ac1090226 0x6426e4ab181ca 0x298c11381c90036 0x16dc16981f918ee) (w 0x3634442401b83a6 0x78c21c82128393 0x30742dd85e703d2 0x84e34085ed16ee))) (q (q (w 0x8ce2c1823316f1 0x10ca21cc3230e49 0x29a21f0c43507c2 0x244a26ec4d312ee) (w 0x163a2f3c5e90c6a 0x16c42d985231246 0x248e32f8cc88bd3 0x26624bbc9f91ab9)) (q (w 0xb9c5904999957a 0x2aae5f68aaa93f3 0x10a255dc6a716e9 0x19d45b74abd8bee) (w 0x15544b24ac39662 0xa46db496589c2 0x2b2e34180e91662 0xb7c07280df1315)))) (q (q (q (w 0x2c963358db695cf 0xef2296c52d0299 0x13dc27884d509ae 0x2cce0898d6489e3) (w 0x2a8a59ac6710a2d 0x15362e2854d0cbe 0x221a27cc60109f1 0x12043194b439796)) (q (w 0x15ac1eb448184fe 0x28860d58a20968f 0x2d0a2fdc5fb1a25 0xb646464b438a86) (w 0xfc427e42d98686 0xae616282b88687 0x2842162c55109b5 0x158c58143f18aa2))) (q (q (w 0xc4471a887e96c7 0x2c0a5bbc3f91116 0x21fa5e5c1950ae2 0xfe444583110336) (w 0xfe45a1888a979f 0x215c0908bcc9687 0x1a2c586866d0cd6 0xc4443f83f91116)) (q (w 0x21f4001860d1686 0xd8c5b14bd396ee 0xfe44458aed0a2a 0x2c325b1c66b1686) (w 0xfe44458b630242 0x26e45a1831110fe 0x2d8e5bb887d179e 0x12542ea4bcf97a6)))))) (q (q (q (q (q (w 0x368c3d18b531866 0x156e5b18bcf0ab6 0x156e2ad8b7710f9 0x21fc1fc87a91115) (w 0x323a2eac5630622 0x105c60187a30982 0x14646a184e7128a 0x326a3d1c82f0a2a)) (q (w 0x10543e7888f055a 0x3cc2248445099a 0x222c0ca821d00e6 0x43c407836b07f2) (w 0x182c3d1811510fa 0x21fc2ea855b10c2 0x7e465047cf8622 0xffc20a888f0b6e))) (q (q (w 0xf9c46e84e50a26 0x1cc407836b0f9e 0x45410e810f10fa 0x223430587a301e6) (w 0x2184188887f19ca 0x144e3f685d50ab6 0x203c0fc81951625 0x3cc08a810f10fa)) (q (w 0xc4443f83f91116 0x88424b84648f47 0x40c39987871546 0xc4c384870d1312) (w 0x5c40781f906d6 0x87408787a310fa 0x21fc44880f3022a 0x221c2db8b430622)))) (q (q (q (w 0x2d6c5b4421d82ce 0x1d144f68c0d10fa 0x19d426883ff1546 0x2acc10e85150a32) (w 0x16dc3f68167110e 0x17fc2fa888d111e 0x156c4308b43105e 0x59e28988850baa)) (q (w 0x59c2ea8a8d0a29 0x59c0878b0c82cf 0x2d0c188887f0fda 0x30320b3c3f91116) (w 0x2a7c33086631302 0x59c5e88888843b 0xc4443f83530336 0x59e1fc888b0a96))) (q (q (w 0x1502188c56b0f51 0x2c0a1fcc8470eca 0x19fc60e44658a96 0x106c2c08ca4892f) (w 0x38c469881ea8a27 0x180442c83e50fea 0x166e252859a8ab7 0x1e320b3c1671129)) (q (w 0x18dc35082670ae6 0xd4c233859c84cf 0x31242ca44678a96 0x133403345738a8e) (w 0x1c841ef4067859a 0x9fe13f8bae87bf 0x10c210cc04b0431 0x117c60144318932))))) (q (q (q (q (w 0xeb61d6870488bf 0x1a9c1da8699076d 0x1c4437582248933 0x36c6a341f383e6) (w 0xedc2888b82844b 0x175638281668a23 0x19561b681f90ca9 0x1a663478851001d)) (q (w 0xcc62dd85ed0661 0x312a382c66b17b9 0x1c86350869f091a 0x2afa1a1c5570685) (w 0x4bc561478d8226 0xb6c3c247a38d06 0x1e1616f8d7285b7 0x1f623e7ccc11031))) (q (q (w 0x1bfc1b184cf0126 0xbe428885e901e6 0x28f447481af145a 0x1f3c269857916e2) (w 0xd5c65788e703a6 0x19b40df89c10aa2 0x5bc69e8d991a3a 0x23bc420808d167e)) (q (w 0x23ac306886b0812 0x24e353868d0bfe 0xecc1b183dd14d9 0x369c151801b067a) (w 0x26f20dfc86b03f2 0x102447681bf1382 0x1a342ff88eb0c1a 0x24e049889d0d4e)))) (q (q (q (w 0xb4c0dfc1d31481 0x14461bd8cde87bb 0x1ac67645e98ae2 0x364409583068dff) (w 0x366416f83a9075e 0x24e6608092875f 0x1f3e0498cc10fed 0x324a3ecc98511f1)) (q (w 0x9623f6cc5f1412 0x19a42d3480f85a6 0xa3402186e08b4f 0x3745818355068a) (w 0x2f444d68cd701aa 0x134c2b58b5515c2 0x154450646e18a86 0x155c4d7482f86ae))) (q (q (w 0x2c6a420c0e90aaf 0x35b2428c6831a82 0x31ea430c0df0212 0x2aac58a487d867a) (w 0x21fe6f78307063e 0x22162fb84151929 0x1d72443c2c31239 0xc0398d5d157a)) (q (w 0x59a3aec3e7089a 0x12418f48899772 0xf1c220488b8096 0x2236091811b1c82) (w 0x46c5a98b5f1805 0x22464b5879e911f 0x37ca44ac57d1a95 0x37bc1c18b9b0c62))))))) (q (q (q (q (q (q (w 0x21fa1bfc44d06fe 0x1aac3078887111a 0x2c8c0b3487f8992 0x30b416183b091bb) (w 0x28ba161c385021a 0x23e62a588eb8ae2 0x14da0f2c1e51561 0x18d43b145378a8e)) (q (w 0x2c8c47b45479a02 0xfce1f980088ec7 0x59a2d3c5a716c9 0x72c532491d978a) (w 0x74c4eb8b169303 0x26bc29986e6935f 0x27061c18b9c937b 0x1c043bd85430d99))) (q (q (w 0x2662366c7030e9a 0xf4c06d89db0cbe 0x66471649db83a6 0x1d8a516c56b1413) (w 0x59a517c5f51602 0x28be5178a6d9b2a 0x1dec381892314dd 0xd5c06d89a505f2)) (q (w 0x25da491c55103a6 0x2e5c51749778992 0x14cc3128a1e934b 0x1c6c3db8697197a) (w 0xd3426489d70d8a 0x134c2b585d6943f 0xd3436682f08baf 0x198c540816703a6)))) (q (q (q (w 0x2a040b34a2f914a 0x1ed434b834d14df 0x225c51784ef0e9a 0x150c2fa8b950d4e) (w 0x229444f83d3134a 0x114a517cdd50bde 0x1f4427b8077033e 0x1d943d9833b132e)) (q (w 0x38cc55386971022 0x29bc1e98543069a 0x2922229cb01113e 0x1fbc22988970d4e) (w 0x17bc45289a50bea 0x3442229ca2f10c6 0x2202517c4b50982 0x161c64b88110946))) (q (q (w 0x227c2a1841508a2 0x12408c87989103 0x139c5d287988233 0x163408c85170ce2) (w 0x28bc63788850826 0x16442fa85ef1102 0x10543e78897134a 0x3754229889d1142)) (q (w 0x464713868a8233 0x22742fa88a1082a 0x1ea444b411988a6 0x269408c856b0f9e) (w 0xc2c1c6411988a6 0x265c6e1886f120a 0x1eb43d986c51296 0xd342a186970f6e))))) (q (q (q (q (w 0x192462283c68827 0x17d4680898d0422 0x4645788b95134a 0x1dcc1f385fa88a7) (w 0x8443648c130c8e 0x17d433884e51a02 0x2d4c5ca86a7134a 0xefa108c119082a)) (q (w 0x31643b98c950c8e 0x17d420a8b530422 0x2e543538119134a 0x262456f84408423) (w 0x370c17587bd07fe 0x18d4323816709a6 0x8441df8a81116a 0x5bc2a185f50bb2))) (q (q (w 0x269408c87f11baa 0x1a5a108cb950d4e 0x1a846e183d70872 0x1d143a6894b0f6a) (w 0x12941318aa30c52 0x150c2b585d709a6 0x4544a6864484c7 0x98c45a83bf8d16)) (q (w 0x37540b782111162 0x17bc2ec88b90fe2 0x1a9c08c89a50bea 0x17d41df4211972a) (w 0x20721dfc119134a 0xc6408683631796 0x104a1f3c543063a 0x19bc209c1670c6a)))) (q (q (q (w 0x19b433982df1a02 0x84408c85f50bde 0x17d43454439934a 0x19f42098d008baf) (w 0xf9c10585d70cd2 0x46410885f50bde 0x239c1df8439134a 0x265c18543bf877e)) (q (w 0x1a5c36687b305e2 0x150c0b3834d03a6 0x33c4c085c88617 0x1de45518d250cbe) (w 0xd4c34b87b3132e 0x26942a181190616 0x484183430b87a6 0x31ec51b880d06c6))) (q (q (w 0x84418587ea87cf 0x215c33984528617 0x59c71987e503b2 0x4644d2820b1b2a) (w 0x104e1088b950d4e 0x1fec209830b0ffd 0xefc3fb85ef077e 0x17d458081f48617)) (q (w 0x2694188830b0232 0x10c6f5430b8422 0xefe1a68bd08087 0x142409b8a0313f1) (w 0x104e3fd8795103a 0xbe221cc88d1325 0x104c43480cf1762 0x252c6e187fb0f2a)))))) (q (q (q (q (q (w 0x1a5c3db87ad0d8a 0x17bc719834d0a86 0x59c20c866d0422 0x19ec0fa86350cfa) (w 0x191c35381d90872 0x2e544d286691a02 0x46418585d70cd6 0x43440e44138bea)) (q (w 0x38cc175831d0ff6 0x221464a83ff0d7e 0x4642ec81f50826 0x19ec336830b0422) (w 0x3404323867d02ce 0x17d44d285d70cd2 0x285c2334119972a 0xbae13e86328423))) (q (q (w 0xc1617180e30609 0x59a185c3290da1 0x19ec68a441391a2 0xb661b282d88833) (w 0x2a6401080d10d61 0x252c2f340219c2a 0x1a5c51287ad03e2 0x1a942a588f686cb)) (q (w 0xb4c337866906ca 0x17f41a68b010232 0x59a1b2c5fd0d1a 0x22ca1b2c3651ace) (w 0x17f458083650812 0x106020868686cb 0x59c1698b0906c9 0x365a1b2c1191ace)))) (q (q (q (w 0x1a5c3db87110082 0xd341b68a3515ee 0xc3c020830c8873 0x3e4187404185a6) (w 0x35406e80410e76 0x1da427b861f14e2 0x1f0c3888989108e 0x2fc34f87c50f7a)) (q (w 0xf4c2a182d30612 0x37622e853c8083 0xc4a07ccd9902cd 0xc2405f830f05b6) (w 0xc4e59f88b285b7 0x18aa229c2d31125 0x1e3c12382a5131e 0x11bc246871512da))) (q (q (w 0x1a544d1869f0a3e 0x119e4e78166848f 0x1f1434b8c17048d 0xc2405f84530f6e) (w 0xf12123c34d05a6 0x106469a80e10f1a 0x59a28fc4df0b72 0xb4c520453d90a2)) (q (w 0x173c0e58a8102ce 0x46433c85bb0c5a 0x4622e4c5f5134a 0xd9443289a507ba) (w 0xf7653685c91172 0x172640a81030e5d 0x175e2dd81bf1171 0x59c45a85471349))))) (q (q (q (q (w 0x21942eb85f51502 0x2a040b382d3134a 0x151e08c83650bea 0xd942a383090b4d) (w 0x175c43245a78232 0x17d4540816705a6 0x175e4d2811906ca 0x15cc3498a711895)) (q (w 0x147c45985430082 0x317c07985150a46 0x1b1449b8769061e 0x1f143de87c30e22) (w 0x204c49a857106f6 0x304c28e85f109ca 0x175c68086350c7a 0x59c16985a71162))) (q (q (w 0xf742a385071502 0x76443288bd0bea 0xd9408c8309017e 0x43c60c4041934a) (w 0xf7656d816686cb 0x13962b8837b1b5d 0x2372020c4090081 0x1a9c4bc87f9138e)) (q (w 0x10602085f50fe2 0x4640208e351349 0x2be0cf80ae8083 0x59a08cc36d048d) (w 0xcf455342479b22 0x21b2204c54316b2 0x281228ec86b07a6 0x12ce25f84b3188e)))) (q (q (q (w 0x158228fc0091be9 0x36da137c30504de 0xc1641880eb147e 0x22d22a3c35310c9) (w 0x3c28f456186a6 0x169e71a88b48a3f 0xbca2ebc7cf1161 0xb4c513869702b2)) (q (w 0x18cc69045e786a6 0x9cc34882930496 0x3e2139c4c9192e 0xfac4ac42939646) (w 0x17d615c8cb88bdf 0x1a9c6cd829310d9 0xd3e1a784fa8527 0x291205dc0bb0851))) (q (q (w 0x33ac0b344fb89be 0x17f60878d628bf7 0x1b421b2c41106c9 0x10444aa429d853a) (w 0x21942a383f08c3f 0x18ae1a68a1287e3 0x21ca319c58116f9 0x14dc20c890907de)) (q (w 0x1f1434b869d0a66 0x10443a88670f6e 0x1d542b18c5d06ce 0x203450988630242) (w 0x361c067834d1c66 0xa4c432867b09be 0x2164311842c87df 0xc8410a8c6304aa)))))))) (q (q (q (q (q (q (q (w 0xbe417981cb05a2 0x31741b183ef0d8a 0x4845e387550ac6 0x11340208a1310c6) (w 0x38cc406834d08a2 0x361c067829310ca 0x21940cd867b09be 0x66c43242158526)) (q (w 0x182c63143ef8526 0x19d4345831f0a2e 0xd8c70e8b210cda 0x1fac08783ef146e) (w 0x203410a886d0a86 0x21940208e33069a 0x109210ac44d0526 0xcec28c87cd19de))) (q (q (w 0x10243d487650ac6 0x104436851d0a86 0x21ac226829310ca 0x3a4618442d821e) (w 0x1146228844d09be 0x150c585842d1019 0x17fc439845110da 0xa4c4328a810c16)) (q (w 0x8540b387eb0cfa 0x13b44db87ea842b 0x22646428e1c885b 0x279c1a98ab71592) (w 0x219402087eb1c8a 0x10b40b3867b0526 0x321432d886288a3 0x39144f38ab71592)))) (q (q (q (w 0xa4c43280410fd6 0x10b40b3867b10de 0x114438c894b042a 0x15a4132830a885b) (w 0x27fc0ad82870aca 0x1b0c1cd83a11542 0x1b9c57d871b0eca 0x2192132c34d0a96)) (q (w 0x21bc2a58293077e 0xa4c432842d0336 0x151c5e84287842a 0xa1c43685430526) (w 0x8561f7821510de 0x2a82143c34d0d69 0x102c2a3819b0422 0x1c7c49787650f6a))) (q (q (w 0x1d3c3a289890e9a 0x21d443384d31292 0x33c14988650082 0x1674234815c8423) (w 0x1b9c57d87650d86 0x151c2a5819b04ca 0x21dc4338211136e 0x846067829310ca)) (q (w 0x37442c38e331019 0x220c49281131afe 0x99643689b709be 0xc2e2f883651ba1) (w 0x150c1f383f110c5 0x151c14988650336 0x9942a1828702ce 0xa4c432821110de))))) (q (q (q (q (w 0x59a108c0cf042a 0x8443f54265860e 0x37446018c188423 0x59a183c82b1552) (w 0xc2c4068e33196e 0x8543f5829310ca 0x59c2ff8a808617 0x1d94553834d077f)) (q (w 0x21ac1fc854110e6 0xc2e14988650616 0x29821f3c19f1a19 0xf9c3e684ad0a8e) (w 0x212c2c4841d0ec2 0x1042f8810f1ba2 0x8441f785430526 0x20321f8c86b042a))) (q (q (w 0xa4c43283f11616 0x21921f8c86d0a86 0xfe614985431616 0x244a1f8c3f10fd5) (w 0x1bd457481fd1a36 0x15bc508844b06a2 0xb6470e85350f52 0xc1c079812110c6)) (q (w 0x10443a887710ce 0x150c1f7829310ca 0x7f41fc880c83fb 0x21b41f7830b07e2) (w 0x16246e841fd842a 0x20345c682d98a46 0xa4c43280411616 0x16e429982150b22)))) (q (q (q (w 0x13a2183c21103fa 0x38943b08c03018e 0x19ec415875514f6 0x1d8419e826e818f) (w 0x38cc0248a3702ce 0x124424d844706e2 0x3744601880d1afe 0x182c063852305b2)) (q (w 0xc1c19c83eb0b7a 0x137c55a85b90a66 0x20ac1f781fd0cf6 0x164414988650082) (w 0x59a024c211042a 0xa4405640c785c6 0xd3450841838306 0xa4c2a38af883fb))) (q (q (w 0x126024854b07de 0x1efa108c7a502cd 0x39c1a142158cfe 0x2954369815c84df) (w 0x76c0b342d98aa2 0xb8e17f816683b7 0x59a17fc30302cd 0xd6c0b343018602)) (q (w 0xc1e1ae81668607 0x59a074c0e902cd 0xba407642fd85fa 0x37e06f816681db) (w 0x59a071c0e302cd 0x3ac0b340e581ca 0xc2e33e816681d7 0x59a19cc68302cd)))))) (q (q (q (q (q (w 0x7840b343438d02 0xb7e16f816683c3 0x59a1a8c2e906c1 0x78c0b342e185c2) (w 0x79e0f3816683c7 0x7aa0f4c1e902cd 0xba40f741eb85d2 0xbee17d816683df)) (q (w 0x59a1adca6502cd 0x2ef40b3435d9696 0xfbe5d0816686c3 0x59a1f8cba702cd) (w 0x2b440b343f9975a 0x107655b81668817 0x59a216cbdd02cd 0x2dbc0b344519792))) (q (q (w 0x13a63a381668923 0x59a29acb2d02cd 0x2eac0b345379752 0x15961748bec8a83) (w 0x59a2b4cab902cd 0x2fe40b3462396b2 0x191e3e581668c7b 0x59a334c74302cd)) (q (w 0x210c0b3466f907e 0x19f660481668ce7 0x59a340c95d02cd 0xa840b346839916) (w 0x1a1e5f281668543 0x59a358ccc702cd 0x35040b346b59ab6 0x1b366af81668d7f)))) (q (q (q (w 0x59a39dcd7302cd 0xba46ab46bd8d7a 0x32e06581668e87 0x59a3a3c82902cd) (w 0x2e2c0b34205840a 0x1e3e5a881668ec3 0x297219bc33702cd 0x35840b347a585d2)) (q (w 0x1f2e46481668f7f 0x59a3e6cc0102cd 0x101c0b347eb9496 0x203667b8166880f) (w 0x59a414ca0b02cd 0x31940b3482b9bc6 0xe8e1d181669063 0x59a077c0ef02cd))) (q (q (w 0x190c0b3483f93ce 0x1df63be81668c87 0x59a3eac2e90fa9 0x36340b3425384a6) (w 0x211e1748df09087 0x59a41ac83502cd 0x5440b3485199f6 0x107e20f816682a3)) (q (w 0x59a42bc9d102cd 0xba41074035806a 0xcd619a8166841f 0x59a2d2c2e90b49) (w 0x25940b34007800e 0xba6174855a90c7 0x59a109c21302cd 0x38f40b3455b94f2))))) (q (q (q (q (w 0x21a6592816690cf 0x59a435cab102cd 0x2b9c0b34875919a 0x2206565816690ef) (w 0x59a3c2c78502cd 0x12640b343af875e 0x220e4d581668933 0x59a1d6c3ad02cd)) (q (w 0x7940b347058e0a 0x1e8e3d1816683cb 0x59a430c86102cd 0xcc40b348419082) (w 0x102620481668663 0x23ea0b3c30502cd 0x242a182c9010082 0x1ac441488d8802))) (q (q (w 0x111a449c1370276 0x132435589b509f2 0x1e9467944f9835e 0x23360678d829193) (w 0x532468c55f0575 0x6942ea414d8a4e 0x7dc63486b8834b 0x152c49c8a1483ef)) (q (w 0x24260d786b091bb 0x32f249cc0e715e9 0x26bc635494d926e 0xdfc43d832103e2) (w 0x247c2db86ab10fe 0x12fc05083571236 0x19b41f1883517e2 0x4400284df133e)))) (q (q (q (w 0x272c20a83ff017a 0x31d440340058aae 0x137c62c837f91c6 0x1444748359682) (w 0x201a002c8350022 0xf8c2ab8bf101c2 0x20d626f8011111e 0x31641f18bf106fd)) (q (w 0x2c21bfc83509be 0x16ac22481b30c9e 0x95405284c90b52 0x14c4013802d0292) (w 0x2433384fd0afa 0x17ac63a8d3307d6 0x1426f8a4518b2 0x3532016c37f106a))) (q (q (w 0x76444841498cf6 0x137c62c8309005a 0x247a002c835000a 0x14bc2be8855170e) (w 0x247a016c4fb0f22 0x137c01683e317e2 0xb601683e31232 0x6ce20b8c9f178d)) (q (w 0x31d407080f1078d 0x384078844e84ab 0x2fc4403437f98ea 0xf8c26f81b306fe) (w 0x6ce0168557097e 0x5b46998bdf0011 0x137c5228755108e 0x13242d5416d8366))))))) (q (q (q (q (q (w 0x117c28b416d82da 0x291434c812516be 0x160d9800509be 0x2f44ad8b5f0025) (w 0x2f0c19a40bd8366 0x2f4002858302da 0x2f1c0968b3a800b 0x137c34c8255078a)) (q (w 0x3c40708c750366 0xf12002c005005a 0x13f41f5802d01e2 0x6cc26f80050d32) (w 0x350c0628530805b 0x291401680130afa 0x6cc00284ff0cce 0x288c34b400589be))) (q (q (w 0x52427d8486805b 0xab464c4005800a 0x1324355820c817b 0xc343308c0c818b) (w 0xd4045412593da 0x15040d5830718b6 0x1cc1f682fd0072 0x1f9a01ac1e90d62)) (q (w 0x2a0c00d8da713c6 0x7e43fc80f905a6 0x10447d86a70726 0xe60dc886d0fb2) (w 0x22e12e82e50635 0xbfa096c1ad0f1d 0x28f40034149819e 0x98c48d416d923e)))) (q (q (q (w 0x63c43e416d82da 0x36c0d9c3430cd2 0x1d4c4c48949019e 0x5b468589271236) (w 0x15b42a188bf10f6 0x2ca4418416d89a6 0x5b448a81af10be 0x20c20b6c8ab100e)) (q (w 0x217c6d88915035e 0x201c08a826506c6 0x836455816d1216 0x1f426280891b75) (w 0x35fc05285e50fae 0x217c0d78b5f0276 0x2654127824b09ce 0x29608a88e305ce))) (q (q (w 0x245418d83631b61 0x238c173815f014a 0x2452052c42b022a 0x1acc12ac1af147a) (w 0x4545c840a5814a 0x38a2052c255014a 0x242a12ac9d71312 0x2960b688ab014a)) (q (w 0x23420b6c1cd14a5 0x238a1bfc44d08ae 0x4ec09e811301ca 0x821f6c7610d5a) (w 0x865198c8d03fe 0xe645fe845d115d 0x18741b186c50ef2 0x2c843db87b31262))))) (q (q (w 0x1fec34b871b0f7a 0x2ec42a185b70dce 0x19ec33c88f5120a 0x20741a688cb0cda) (w 0x21bc2d788a11c66 0x37942ff89048733 0x28043ee8dcd11ce 0x1edc3d9871f0ef2)) (w 0xd342a187fb0d2e 0x16bc4508e33103a 0x8bf 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(2,123709488275657),(3,127008962437172),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,7416280251396549492752),(13,3800484175735572308009),(16,1148620421573232170585545595513459014382125086),(17,761166616981053492),(18,62871669684270893737582734),(21,954875284611965065),(22,20871610428),(23,125355601207437),(24,604186074244249553108496318605),(26,69218419633334002146910260),(28,9187433417936868925471),(30,4605550352074855543403194735934915545888309292),(32,2040039),(33,25692293347692855668432917),(34,15348082927576656674823),(36,136900472741928),(39,7600914342913118437519),(45,59847953106111429574983815),(51,7416460400330923974791),(66,14315015698960621871108),(69,7010587002410494083222),(70,67),(72,47522051017481406482645614443572109316),(73,136902150922312),(79,1013423726283399303),(80,1031445275377049801),(82,614076595801431554866893201439),(87,7674561691126296838279),(93,569519521350397852855865434266),(94,31132238179526805131763720),(95,1491011),(98,1013428127148810399),(99,12013690932),(101,1031424930988851252),(110,51177427983607004093961859931406770182),(111,84122639949876),(113,117107988783156),(114,84122639835188),(116,117108257234996),(117,117107988668468),(118,684629066775560245),(119,5050889512643931194787781510627380),(120,1335399),(122,17614035724260245362640981665664901151),(124,17181909044),(125,382851052665757749),(128,1992383480595245744132),(129,15385039471619370197028),(140,459402899811115049),(143,8523395679379462021252),(146,1022632168001088806074351689766),(147,3726656680789795217468),(150,1013394038529761332),(164,1098976176619552789),(165,6752283043033209102486),(166,121508518412443),(168,8449478085502699847732),(170,391858252256124959),(178,118208708272223),(179,1098999269652734004),(182,10920963413135516311560),(183,1121512867729973332),(186,421967749017621098016838501415330152333316),(192,549710363109187388973622886534),(193,36889910659587441266796815693953204360),(210,515044718680813022298518986804),(217,69217755347854575287042079),(219,999917328870596761),(220,16711688361),(221,11363649248705133223956),(222,761196308224704645),(223,454916892235546665),(224,1040449724912705683),(226,1040432131183157383),(227,1884323),(228,1121520015695740980),(231,3726683706234373513257),(234,13134536697924534214661),(236,1573027),(237,95119098552372),(240,92919806599220),(241,125905424130100),(242,846771847970201652),(243,125905692565556),(244,125905155432500),(245,774711505958502453),(246,1026915284316102788),(247,1026915284114505781),(249,15975128093302922223652),(250,136903426236500),(251,4516303814638637300778542113075537608471363588),(254,414366903537410080),(256,8264852992934283845665),(258,8265100717856723771444),(262,74960521642165564843917343),(263,963886874261626930),(264,1121499673590276148),(265,71939794170730649035915316),(266,8523427206229543993549),(267,1035923583082487942),(268,1035927981531652233),(270,31133049917346786107006998),(273,13023617511363596025864),(274,169330495381557),(278,86871083065377),(279,1116979574845644865),(280,16711950505),(281,9445746393866707402911),(284,59379332587570),(291,1121499673254854708),(292,1769972931565568044),(294,9445746396066402181280),(296,210562987049025),(297,117108928356404),(298,15384998935372755279892),(299,5838921759),(300,47834460495922),(301,454910297112125505),(302,102266259734690),(304,14905446628856040955950),(305,3763590707931266064457),(306,104465886789684),(307,520014601475639682666784816821649772388414),(311,1013427027905290373),(313,633895426298181567571205652681),(315,436896998315597879),(319,15905955972),(322,255046176679795871702692831273),(323,414377899324776468),(325,1612345298024652847),(327,9445746396065462493337),(328,105016045478050),(329,136902151045160),(332,981897982155816976),(334,567608602201826483319018039991449652920346),(335,131402243891334),(336,9445602249538486280244),(343,32038895664264827462058000),(344,77379812613877415105822880),(346,968380033428299912),(348,102266460979345),(349,1153045214430617760),(353,69822587372734632724521113),(354,46733606707248),(355,11437445230550093045801),(359,720660063086321799),(364,382838955822972940),(365,767554863178799545422083964932),(366,262462330902642123870004674578),(367,12282388532),(368,12550823988),(369,1098981675118133300),(372,69521684250049566110588981),(373,130307430383805),(374,15385025955320782168085),(378,31133566480215799031472148),(381,134702859329588),(382,103365100077108),(383,1098976176620339252),(384,1098981675118002228),(385,106115557187636),(386,14227914836),(387,106115557072948),(389,16712114228),(392,6510272577),(393,1153058406690095168),(394,3800421137435886804999),(395,1153045214564720785),(402,3813571725788028242769795109485339195553800196),(403,12654930343813439741990),(405,15975159623998677336090),(408,127008962355252),(409,860284847150874779),(410,117107988676660),(411,959376683135295540),(412,16443416628),(413,12986944727637813633041),(415,175926222856209),(416,1819512527936528430),(417,16443547700),(419,25502122043),(420,1116980129031184516),(423,604183656060510382629311807620),(424,103916332482613),(429,1121496923536261172),(430,136904298733620),(432,1153027619090071604),(434,968387732828315801),(436,122113314174702019078856736),(441,1013428126947205273),(447,1153045213893746848),(448,869299742987010207),(451,869282149525799048),(454,11363649245956354228265),(455,69521167687169556727668870),(456,105015575683230),(458,47834460594196),(459,180758893067900761519392292881),(460,5050926646612245691213087102214197),(463,1441187618040913952),(465,74961702756264319216984116),(469,8560325190828690899118),(470,42705668583689964851082303422520688692),(471,9187347844051558932532),(477,80273342496835),(478,262470492295739760873408970758),(479,16711983156),(480,188022595969046),(481,216060880781411),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(488,12101519029247312207942),(491,25636356143),(493,51509734935509093791522631834990166022),(494,881516073602288685068421988404),(495,14647165196274395291652),(496,812186592452325402544458235908),(499,5866753748655930482821),(502,9150553427399293476916),(503,103363288014900),(504,959382182505422900),(505,1031444175261311109),(507,765080193649506005272215650348),(508,968391031027605556),(509,70126110207823037634510980),(510,1026937276964839556),(512,1116992773749923925),(515,1098978924459884596),(516,15385039474368149225524),(517,1098976177224319028),(518,17614360247762339142214889415664353284),(519,12027736550504854511622),(521,9482513769126442344500),(524,1121517267924459716),(526,9002875904114023366708),(527,7859137223203191201844),(528,1035945575865450695),(529,1117009815845118086),(530,1035941177416278150),(531,1035945575462789254),(532,1035945575865442438),(534,9002875899714097807412),(536,126457260597391),(540,240188176088437732185637036053),(541,3468280653922062172192),(542,122060220211335),(543,8597218684474540343433),(549,15053020595190753755202),(551,923326993851793540),(552,100617059221556),(553,130868618329269356340879401),(554,932334193106534532),(556,12544240880419607224340),(557,986377388634980484),(558,169328750534692),(559,41376947700112627616393315420062785577),(562,53332622688288),(563,1098981675117879348),(565,495452590369857609),(568,1044947826982289544),(570,9445804950009255690412),(572,4949465082807465117006901749620869),(576,15906668685),(578,4949452701291009366031830957105300),(579,1117016417478811854),(580,2150170653798176453410861072367660),(583,128452427041132916653998094),(584,9002812836675132104756),(587,1062976521022120100),(588,9187347847899916795956),(591,3579082725449527459871),(599,262470492148165809933201719312),(600,262472305868950137102397882384),(601,68010121084113462272213138),(603,62569327548896197049720968),(621,50581897404464),(622,31133049971391631775154196),(626,53332488413215),(628,1031422181135917108),(629,1044952225297277064),(632,841831266642862133021270769670),(633,136350045839413),(636,8301940165559004110984),(638,120960574849172),(641,557130448407167381873001373831),(642,11437373172956055117855),(644,824242854582845526),(645,7674764365205163204753),(648,436900844592865311),(649,8523409190181364228249),(654,7822320299544079278120),(655,981900731069595794),(656,15827729804191410569242),(658,69823915677937124003561619),(660,8265109732204750291094),(661,73752813911220226362613907),(662,122608030040219),(666,77378373754321719448969268),(667,124807187562548),(668,193520556793888),(669,1153045213960839328),(670,7933059321779763331124),(675,105564391055400),(676,1585320400316342304),(678,13135613059885548806217),(679,1396161518579933222),(683,1013427027905683604),(684,108210298300759652438523911),(685,761196308224581684),(688,117660629778493),(690,12685008949),(692,9003038032051945406516),(697,1711561378957606989),(698,945817322658087977592191025183),(703,8302021238599640678559),(709,123160269340877),(717,12986944728737727979552),(720,1153045214430175377),(721,391848904460853265),(722,83572884037685),(723,963875879883817015),(727,3800466164085841895465),(732,1121517267924459668),(734,15436906723),(738,1603336999258398793),(740,2048763558144870203021163397152785),(742,954849988260298807),(744,1062977070777794724),(746,869298643609600052),(747,136902620020800),(750,487302628465916385529092530473523625476100),(753,118207567093843),(755,14020912662982968139829),(756,53330005368863),(757,1013428127954034847),(759,574473699359210129509103747205),(760,120410952949913),(761,1008885487811174433),(762,62871005538427247334113413),(765,959370085461598260),(766,968380033428299924),(770,1117016417612955807),(777,9150634525732254580777),(778,75263897394257518854242500),(781,1603340297994674249),(782,210013633912911),(783,7933032307332046069895),(784,604183656060510382628976263300),(785,126037453125510951858634804),(789,292764215905878036),(793,1121520017039089871),(797,1648378493358686254),(798,7896012694752540540980),(799,8301967182756440096913),(800,131407076245678),(801,8707894651364685422644),(802,9187523502031695700121),(803,73752887513523093794529332),(808,1540287703517159497),(809,1013410532143865992),(810,495452588222111785),(813,1720428389808480311),(818,1031448024021835924),(823,1026937826451808308),(825,959377232824000564),(827,127008962633926),(830,968380035038961716),(832,959382182840803380),(833,77379074744064431091859472),(834,2040037),(835,104465886666804),(839,123709756727431),(840,131407076188334),(845,118210788794515),(852,16711950549),(855,436896998315573268),(856,905311496300437556),(857,968374535937269895),(858,8449599694788474642484),(859,32947139744644019507281964),(860,1823994134176776196),(861,1842008532686258180),(862,959351393092788276),(863,9002898420460879396916),(864,9187541525778134745284),(865,3514653),(866,3547445),(867,1396151622304178214),(868,127008761307337),(869,15237474527328594370598),(870,968358592548855860),(871,414378998836461599),(872,262470492037476332793191841836),(873,3547421),(874,127008962560166),(875,3514655),(876,3547423),(877,102265185853589),(878,5829828726513952366625),(879,16711983273),(880,32040113279997874037760032),(883,27985150012),(884,3481897),(885,3547433),(886,15237289861050295271450),(887,15384863813639971708954),(888,1783483730447679532),(889,1819512527466643500),(890,1842030525603495980),(891,2398355982999265476630),(892,14352044320389790793794),(894,396187059518215414764439674916),(895,905311496703254663),(898,7785390790849267400756),(899,999917327729746079),(901,1724926489730007071),(904,3547447),(905,14499618272979467206722),(906,14942340130748496445506),(907,31133566511758590756855830),(911,3547457),(912,7748150371563726288815945375268908),(913,3394583748519789887508),(914,4095636594410358423596),(915,886396201694690895436865437737),(920,3449161),(921,3481929),(922,210014103412795),(923,8302034753246343667857),(924,73753072138612911082086548),(925,959364588171894836),(926,229254751731762),(927,17181909161),(928,436900847076114492),(929,70126147096801535897665589),(931,990910129816936500),(932,81919321194561),(934,3514709),(936,968378385771577497),(938,122060220833942),(940,59379332825141),(941,8302025738897511932049),(942,8301998716202987495557),(943,80273342496875),(944,968361891083739188),(945,123159530176565),(947,436900846606352444),(948,3514721),(949,1026900988382969956),(951,900800198816596040),(952,954843394345042004),(953,864771401797632064),(955,1013429776952918153),(956,3449189),(957,3481957),(958,8301904116968561303604),(960,255046176679849920946541740040),(962,959367336950964276),(963,3481959),(966,1040449725516685447),(967,720660062750679092),(970,963850593599782998),(971,557135585567047417109750620296),(972,819735405523927094),(973,227055728476210),(974,1035908187637710950),(975,83572682702980),(976,1008886589873487968),(977,7859002109165579575348),(978,116558232870965),(979,8523265057398753345686),(980,6510329921),(981,26296534901074886106800145),(983,12986944728738600427593),(984,15385039458423552778281),(988,851233662061699104),(989,1040455222470844551),(991,7859218305039585189940),(997,959367337286344756),(998,68916630855260364281511988),(999,16711688264),(1002,75264081897717704300724277),(1003,136354073264332),(1004,1121512868400627796),(1005,125908377215139),(1008,1819512527936544812),(1013,1031424930250530868),(1014,414360306132033577),(1017,8191322758108935544991),(1018,1031448023216103557),(1026,990909026278645893),(1028,31133566520765789206003734),(1029,9445602263833949544608),(1030,869295344068010036),(1031,47834460512309),(1034,12101501001654058950673),(1035,711649014467035166),(1042,51683221053495),(1044,69218419633342799179481140),(1045,1031427681043161140),(1046,1031445275242807497),(1047,20737335349),(1048,8301904128513567621172),(1049,486439341653360657),(1051,604184865318429938479321612437),(1052,1116993323170717828),(1053,1103482525362364551),(1054,1071986468787331217),(1055,959370086669557812),(1056,8301994212603360124980),(1057,16711950388),(1059,684630166488514613),(1061,1035946125218201747),(1063,47189744013587044282383003897085198353),(1064,73752887513523093794488372),(1065,12818587713),(1067,136902151053364),(1068,125907840344228),(1069,3210116318229397250103),(1070,124825391327875845084078121),(1072,7933005268139210072116),(1073,1013430326977044532),(1075,100616455241780),(1076,116009483796532),(1077,846766900167876660),(1082,9002835359620735737908),(1083,7342628389138921070644),(1084,959350843336884357),(1086,851233662061248543),(1088,959350842464444468),(1089,7895895596213285339188),(1090,1040449725382860933),(1091,9445777913566272692397),(1092,9445602261083559821364),(1093,104465886683271),(1094,1117010367547162709),(1097,64684947661160355172368436),(1098,9445746396616426447049),(1100,1441205211435089980),(1101,1603338098971279396),(1108,7121298999746992791705),(1121,7261914757906635710466344683380773),(1122,1013431975439507609),(1123,127556302217379),(1124,954851092201529397),(1126,6235715653377287397397),(1129,15034196175),(1130,47522051017484428944849675546907557905),(1131,1013430326172065945),(1132,26296424243129542303277076),(1133,1441187619047604245),(1134,436900846270586912),(1135,77378373745326065200660625),(1137,136349240836228),(1141,193520556802079),(1144,869287647755051080),(1148,23623114783),(1151,15385048483766427336781),(1156,8301940162807540523060),(1161,210014103412791),(1166,616563055420211386168579899444),(1169,454910296172437545),(1170,122060220809351),(1171,12618036868861838114889),(1172,7933005262641651941521),(1173,436896998315491350),(1174,3416421),(1175,3383639),(1176,1720550983878541359),(1177,3383607),(1178,210013230915615),(1179,3416445),(1180,1031445275242340485),(1181,486442092378890272),(1182,454916894987231264),(1183,423372453524684838),(1184,62871669742819887916654734),(1185,9150274186628532019249),(1186,7785431311701242953865),(1187,1540282755446104086),(1188,1531277205459083284),(1189,3383679),(1190,229255422681141),(1191,51683221028924),(1192,414378998635135007),(1193,7822108621017824526366),(1195,123160269267102),(1196,70126184003803232857030790),(1197,1013428127551529110),(1199,539799287857172058024413675662),(1200,8781663611061588770958),(1201,1612349146651205702),(1203,9150404762425725722646),(1204,67705675501939924488691734),(1205,64985740238497216365363254),(1206,274854729019115366590001463342),(1207,869283249036984350),(1208,5645379301272462032926),(1209,29319919527919614859722784),(1210,3137889),(1211,77379812758006898846072968),(1212,140754200363221),(1213,8301750989632757203080),(1214,127008962699471),(1215,21542715454),(1217,123709823656081),(1218,16711983297),(1219,1720475674916077662),(1220,3416405),(1221,7342628397935618048132),(1224,15827743316089871400992),(1225,1040449725517078678),(1227,3449173),(1228,30528513261094473681895444),(1229,1013428127752511638),(1230,29319845709414273399390228),(1232,999917328266346631),(1235,9002970490153102155909),(1236,25637543998),(1238,495449291633631264),(1239,126038634221539773659914281),(1240,31133566520768538924982345),(1241,959354691828908165),(1242,1153045214430568608),(1244,136905573867689),(1245,1116976830227316788),(1246,15385543879723760132137),(1247,824256599686299783),(1248,1040437629077045423),(1249,7933005284632488460420),(1250,134704604430486),(1252,9187523502031896756359),(1254,954863736451145863),(1257,711647912471830561),(1258,105015844151461),(1259,3416373),(1260,15348154995619142377510),(1261,454910296507981865),(1262,968389382095757447),(1263,8265109734401089167510),(1264,14094789706323491102788),(1266,1044941227764777096),(1268,8449622213886123122823),(1269,7895895594564756512854),(1270,3383655),(1271,1333088032240345093),(1272,732876825526582015389197312006),(1273,255046176163273525740431646761),(1274,57429880105953286979477646),(1275,1035927981732978822),(1277,968358042658701342),(1278,689133764974657566),(1280,11806353092076122742801),(1283,19647332235249081842450464),(1284,53332622614545),(1286,20737392700),(1287,414364154623983636),(1288,414366903872970784),(1290,25502162997),(1292,7895855029177391915049),(1293,7416307274094698725521),(1294,13134545706772720951337),(1295,93398965343154665133973557),(1296,905329638242435217),(1298,3394493676527376810022),(1299,477417298320597024),(1300,53332153114677),(1301,11363487112520941248532),(1302,53332152852497),(1304,812187196989031197201966637124),(1305,2398346975799809458208),(1308,16711852201),(1309,8228216242957416915008),(1310,6509994015),(1312,53329871126564),(1313,1540284404713799750),(1315,1589824000480477237),(1318,58337607564905675761115289),(1319,3579082729299831341076),(1320,7121267469051774681250),(1322,28991782972),(1323,255044968012293734397047472136),(1324,900803498021822473),(1325,32039670540121858879045636),(1327,3449129),(1328,436899746759016480),(1329,1387141674270367780),(1331,1531277205324841013),(1332,12618036865013211799574),(1333,255046176679795867854066466838),(1335,16712007732),(1336,1585320401323024457),(1337,549703412597448901392638066830),(1338,8523251546600273862791),(1339,3984960646211910934569),(1342,386578382959305069783817540949021254909969),(1343,3514711),(1346,210013029621815),(1347,1860040527677186103),(1348,999917328065093785),(1349,16711950537),(1351,1531274456545656883),(1352,8412616123095850721344),(1353,140754200363237),(1354,8265109703064537825376),(1355,905316444572688532),(1357,436900847075950624),(1358,486424497441079328),(1359,31133049917338539434254358),(1361,12544240884268099321929),(1362,87971199090711),(1363,229254684647484),(1364,120410952949910),(1366,732917933985686871803571765256),(1367,117658348167263),(1373,9187347846800405168287),(1376,74960522083576060606357636),(1378,414364154624098324),(1379,486439342995816468),(1380,12886450351),(1382,12101455965657785245703),(1383,1720511409311981599),(1385,1585320401457291296),(1386,1531277205324840980),(1387,1121514519010779269),(1388,1540284404713824326),(1390,21542699068),(1393,136903493492905),(1394,436879403981783071),(1396,33551491928950896100589612),(1397,2150190453584585897409895756611588),(1398,134702926586006),(1399,255046176679795866753950859272),(1400,118209782268051),(1401,869295344068010035),(1403,53330676514847),(1405,28723347516),(1406,116558434312327),(1407,46733606518815),(1408,16712007893),(1409,436900847075967008),(1410,1607818055877165076),(1411,716156463458951304),(1413,53332488495135),(1415,118211594215559),(1416,1117003218775326857),(1420,46734747664449),(1421,1098996520874180756),(1422,869295345343258793),(1423,210012559908895),(1424,855784546461016217),(1425,696373),(1427,47834460553236),(1428,5839167541),(1429,15237506057473788264470),(1431,186922815889428),(1432,9002970490149880799365),(1433,968384431541919879),(1434,124808999780502),(1435,1116998823279255582),(1436,63472786966907651102848931733105393708),(1438,4058747622507218919465),(1439,17181909205),(1442,105565935476894),(1443,210013231177775),(1444,13208364209364596613161),(1446,23958749244),(1447,123709756727494),(1450,436896998315261972),(1451,16711983329),(1454,56628540252207),(1455,123709756727446),(1456,12581143367518601535526),(1459,1013410532143866004),(1460,69521019978091384634785926),(1461,91819959591047),(1462,423374103127711776),(1465,17181909221),(1466,9445602263832338890911),(1468,9445746393866908729503),(1469,454917444608565289),(1471,1153045214095073440),(1472,11363865441279261712425),(1473,69520245214845787398537369),(1474,13208332681418627137543),(1475,9187478468785342161058),(1476,25637413055),(1479,8560302670631463493777),(1480,87971199107205),(1481,1008926177124515936),(1484,9445602263833748193440),(1485,106115355779234),(1487,869296994543485073),(1489,186926976639058),(1497,391859900852396063),(1498,9445795929613512597664),(1499,6004046380725060599332743212769316),(1501,1040432131183132807),(1503,255041945254959779763485745174),(1504,945817323322278858333910212652),(1507,118211795796118),(1510,69521167673658756234920070),(1512,436899747228778528),(1514,47834460594207),(1515,1013427027905618080),(1516,13208332683068834390054),(1517,391858251920302102),(1520,6494006103054195196039),(1521,77379554359460933129224351),(1523,118209782243481),(1524,1153045214429700129),(1525,186922681647157),(1529,26296534932603932258861087),(1530,3210026235789811384351),(1531,824246703410585748),(1533,210012559884319),(1534,210013231210558),(1539,968380035039117471),(1541,1720493269249605694),(1542,13208332681418425950249),(1543,1013416029299310728),(1544,1117015317564457119),(1549,9150553446643297149060),(1550,1099008066954502308),(1555,1724914395572043808),(1560,604183655986723406334272274580),(1562,1008911876090208309),(1563,470472529852196690280275697737),(1564,175926223003680),(1567,58337681405932862709162129),(1568,7932955736241568268447),(1569,118210788769887),(1573,269902968788186869195566759980),(1574,14020678545081174982748),(1575,999917329071923353),(1576,27985092661),(1578,824246703410585736),(1579,1387155418836820021),(1582,423374103261970464),(1583,1387137825644060713),(1584,1117010917370028062),(1585,1035941177416278183),(1587,1387155418836803634),(1590,8486502191235465855176),(1591,1040449725382860936),(1592,136354073288905),(1593,73752887671172173986431108),(1595,10957829906074121445417),(1596,414366903872782367),(1598,89467521238471766490513416),(1602,8486358058452854882472),(1603,14942340134597927993410),(1608,70126110207819738898301060),(1614,29319919527918515347783700),(1619,968389929234120836),(1620,851233662195957792),(1621,495449291633688608),(1622,7674633752569565028492),(1623,869295345343127705),(1624,1387144423049437204),(1628,7674638256168252850309),(1629,2398346975800010866708),(1630,208914457567285),(1632,16711753921),(1637,968374535937269908),(1638,1035941177416278153),(1640,1013428127752511641),(1641,10920927384338698674184),(1642,1044961021390258340),(1643,29319919527919614859411478),(1644,824256598612541575),(1645,25703448636),(1646,51682751266869),(1647,53332622688309),(1648,9150274191577006022788),(1650,16711983305),(1652,69521167673658758919274630),(1655,87421443252359),(1656,66796730625444760787353622),(1657,87971199090823),(1660,968374537145335961),(1665,824256600089026713),(1666,46733271130132),(1667,1026937276964839565),(1668,12618036868861838041110),(1669,31133566511758590756855849),(1671,1544791303614152742),(1675,31133566480230643780583444),(1677,1724912745834659862),(1679,1855527031841275912),(1681,968391031162069127),(1682,12544240884268099248148),(1683,1603340847884836900),(1685,87971199082632),(1686,1387141674270367764),(1687,1396151622304153622),(1690,1121517267790217349),(1691,108202661339699891323461673),(1692,46733606707231),(1695,9445849982156701696159),(1700,16712007905),(1702,136905574064329),(1703,1031441426146336915),(1704,46733606764576),(1705,100616455241875),(1706,83572548182049),(1708,1031445275242733716),(1710,1044958822098567304),(1717,8301994206003068993669),(1722,108312164221061),(1724,3615931166605422510100),(1725,968374535467376775),(1727,118211594543254),(1731,1098995421161300116),(1733,1008928926910234782),(1737,9445746397715199697049),(1741,16711852225),(1742,16711983317),(1743,227054990139423),(1746,13134536697925339783204),(1747,3800484172986658979881),(1749,1878054926522425394),(1752,53332018708511),(1753,8301827550826086908040),(1758,11363649245956488470569),(1759,959354691829022867),(1760,9445746381771072995481),(1761,210014103674967),(1762,968391028141875336),(1764,123160269398220),(1765,8486484173537817460935),(1767,1387141674538803220),(1769,186922681647172),(1771,7932820615056929751176),(1772,1585320401323090000),(1773,1031444175731146949),(1774,15089914069593136472110),(1778,107598198429891477224464425),(1780,860288145685758111),(1781,25691666153878105062809606),(1783,869299743725289634),(1787,633893309312749000191349375135),(1788,12618036865012607639574),(1790,83568588398613),(1792,100616253898804),(1794,515045625780947561594479698065),(1795,31133566489237843035340822),(1796,860240861450698784),(1797,1387190602873348132),(1798,9445602264932790034577),(1799,175926222954527),(1800,11806952121956672479285),(1803,255046176679795873351960272937),(1805,8264965587876461674526),(1807,8523364151435908800665),(1808,69520835587228885514117270),(1809,959377231817392261),(1814,53332622614560),(1816,8560325190828959309989),(1817,53330676457503),(1818,6510092343),(1819,208923114610741),(1823,1387155418501275701),(1826,117111747141780),(1827,8191322731717166416004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676382 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc62a80e113d5 0x1c6c50087dd033e 0x4342ff8905137a 0x117c47a87fb069a) (w 0x38cc40e83990d16 0x242c43785af1142 0x241c020890a8733 0x7e457243998732)) (q (w 0x2cfc4ed88f488bf 0x2a2c352884311ce 0x179a25fc23110de 0x131638489d7126e) (w 0x242c25f8b571209 0x150c21c8286897f 0xe7656e839c8873 0x13ee25f85a71205))) (q (q (w 0xff2297c4e318e5 0x52c6ba82bf0756 0x38cc40e810d1a06 0x29bc336883b12b2) (w 0x18444dc8ae300f6 0x10442488e719ca 0x228445a84bf1206 0x1f720a5c90b09f6)) (q (w 0x265c19d8d25119a 0x1b9c3d9810d0eca 0x38cc2a18697103a 0x24140a58a3911ea) (w 0x13ec450890b0dbe 0x22d41a684bf1206 0x14c60e587228297 0x3944418509137d)))) (q (q (q (w 0x1424216454185be 0x52c185854110ea 0x52e48584fb1142 0x52a27dc77b1135) (w 0x242c39f890b0d4e 0x15061a68a068297 0x23742d3c4ad0f9d 0xe6445a81ab0fba)) (q (w 0x2abc0c4814b1216 0x179625f890302be 0xbc21d80b11431 0x8441ad808f067a) (w 0x1424095812f02d6 0x1934327891d01e6 0x1b6407c8a6f0bfe 0x22d41b886a10f8a))) (q (q (w 0x6240a5886f075e 0x12fc481815f155e 0x1662047c90b0bca 0x6ac3ee854b0b4e) (w 0x57c55781891216 0x228449a87c30ed2 0x2c625f8903011e 0x2c445a856116d9)) (q (w 0x57c557808f1142 0x23e0c484bf1206 0xe6413283630739 0x67c3ee82ad0312) (w 0x22d42b0814b10de 0x12fc481854b0342 0x2c6047881d021a 0x152c2b081891421))))) (q (q (q (q (w 0x68445a80b11142 0x12fc481808f103a 0x12fc1cc8902811f 0x72c0a440b18296) (w 0x12fc2a589028257 0x22840fc8a32825f 0x21bc05882d105be 0x242c02089070296)) (q (w 0x240c0cd83930ac2 0x4ac6d24149897e 0x12443e6412b9a4a 0x265c3bc812b11ea) (w 0x24142db86970f66 0x2c4097830b011e 0x242c02089070296 0x1584058890b077e))) (q (q (w 0x2282095c1490726 0x15840cd812b1422 0x4bc1c984bf1206 0x24d40fc8d1a8257) (w 0x14244fe88a106e2 0x239c44986b101e6 0x240c02089070256 0x23c0a5886f097e)) (q (w 0x242a047c90b0162 0x23c45a86a701f2 0x336c49a40b19216 0x22d46cd88f48257) (w 0x83a047c90b011e 0x36c27683571a0a 0xc02047c0b1011e 0x6a43be40b1818e)))) (q (q (q (w 0xfa43008448825f 0x5266a787db128a 0xfa407386010e85 0x5ae239855c8297) (w 0x12cc0b5814b1ab1 0x1f6c6a784e10292 0x19fc4dc8c708297 0x52e0a5814909c2)) (q (w 0x12cc0a5816b0d69 0x353c3ed84e10292 0x110403583c68293 0x1ec3ea414b8892) (w 0xf1c47183cb088a 0xfa41f88d4f0fb6 0x180433f8149134e 0x180433f868a82d7))) (q (q (w 0x209c2b688dc8353 0x83e48a87e30332 0xe1c0c388531181 0x6a40478915041e) (w 0x149c20b805700a6 0x1ac00784450a46 0x11cc25183f102d6 0x12d426684c9105a)) (q (w 0x5244d386010296 0x1f6c1f48d4f0cfe 0x52467288068293 0x5ae0a488068297) (w 0x6a627184e10a3d 0x16aa107c94b1b85 0xfc35d4211834e 0xdac07e86f6807f)))))) (q (q (q (q (q (w 0x2c7c1b88c2686d7 0x21c21cec18d0733 0x2cfc43d43bf8092 0x21ec02488710d4a) (w 0x1245ab887087d3 0xec653443b90f6 0x141c1ff840f0a36 0x1a3c212440f8bb2)) (q (w 0x123439a4425969e 0x1092220cc4b0d6e 0x319a212c04108ae 0x1d3427a8663105e) (w 0x151c421844995f6 0x1474149886510da 0x154421d887307d2 0x3e2149c3e910da))) (q (q (w 0x21b4352829301b6 0x21c2149c3bf07d2 0x21ec14980491516 0x23cc684890a8093) (w 0xefe2be87d68527 0x245a1f4cdfd0ff1 0x1bca21dc8ef0c36 0x2fe18480bf03ee)) (q (w 0x1d2a0fbc18d06d5 0xdae69283d309f6 0x115e08989a111e5 0xcaa220c4411781) (w 0x2cfc403432b85aa 0x11cc353880688e7 0x1236020880688e7 0x1fe43f48b2302a1)))) (q (q (q (w 0x248c02444b388e6 0x3ba25fc3d30462 0x1f3c25f85d510ae 0x1ffc3fc87e90082) (w 0x36c43fe40ef900e 0x11cc3fc84b301de 0xd8c1c183850fca 0xe0e415804881df)) (q (w 0x10dc2178019007d 0x241f98cd48033 0x6f60d781bc807f 0x3d6269834d01e9) (w 0x38321f9c08f0ff5 0x36c224442f973e 0x15ec04a8168886f 0x2a5420b8bc682d3))) (q (q (w 0x19cc3408005078a 0x137c1fc82530f7e 0x303c59f8914882f 0xce46398b310826) (w 0x105c1fc84df01d2 0x5343664413811e 0x94c35f83c50606 0x17f41fc87470672)) (q (w 0x372421e414d81d2 0x44c6798139035e 0x1d1c1fc847701d2 0x5341fa8412882f) (w 0x104e04783f9082e 0x2454224c6a701f1 0x916122804888e7 0x19845bd84e91235))))) (q (q (q (q (w 0x5c18782db05a2 0xdec2a8802d1242 0x1241ae88271156 0x3cc48083ef067a) (w 0x332c09b813d0bfa 0x11cc1ae81bd035e 0xb6209808f01ca 0x6bc0dec76111c5)) (q (w 0x1d843d042db86ba 0xc3e047802d05b6 0xc3c0d084e713bd 0xb6c3d08a950d9a) (w 0xff2016c08f005a 0x124c30f84470b96 0x1ac08985190006 0x78e0f1804885b7))) (q (q (w 0x1ddc2d9847d1769 0xee2187c5d50d56 0x2e8a15bc6ab056e 0x2624499830d0cc6) (w 0x7e411586e50dc6 0x1b54171891f0396 0x27142b4422b8686 0x97415182e10456)) (q (w 0x1aac15b83610772 0x2404455882706f6 0x13402e8b6b06ba 0x1604007830f0092) (w 0x1a421e85830afa 0x33cc089813b0d66 0xb4239800d035e 0xbfa006c08f0826)))) (q (q (q (w 0x792016c0df018e 0x6846eb40c7860e 0x8ae6f7826483cb 0x99215bc1e910d5) (w 0x105c29e415182a2 0x270c648430d81d2 0x23c44f2882903c2 0x10ac430807b0c1e)) (q (w 0x14dc0188280861f 0xf4c20487bc8063 0x832140c20d126a 0xfb2106c54509ca) (w 0x240410688270342 0x215c4798591040a 0x1644102808f061e 0xb844ea4205801a))) (q (q (w 0x542187c3b9076a 0x24dc6264151822a 0x23cc3de84a30c02 0x209c1068935093e) (w 0x150c0c481a1074a 0x238c59988f2874b 0xccc41386cd041a 0xe941b08b750772)) (q (w 0xadc42f81511156 0x6f2199c30d1202 0x37c05843a59666 0x79c31780308163) (w 0x23cc10688270702 0xccc1d483a7074a 0xd0c186890110be 0x7e41114031856e))))))) (q (q (q (q (q (q (w 0xb8c48f859d0396 0x84c03184ad0332 0x192432587e305c2 0x23cc15182cd1736) (w 0x22ac1a183a50762 0xc3415b885f02a2 0x18044e1844683cf 0x83424f88f30946)) (q (w 0x6240d08131104e 0x150c42f81511156 0x4c40f383b48263 0xc344808543056e) (w 0x4c601883430162 0x834479806b0271 0xb845cd88a9104e 0xc408981310602))) (q (q (w 0xadc48080b111c6 0x124006808f061a 0x246c1a1885f040a 0x68409588268063) (w 0x4ae20b814c8163 0x6140be8587029d 0xe040de800b013a 0x2404106882713f6)) (q (w 0xc1c1d288f30256 0x152c05885d50606 0x217c0a888ab067a 0x6642568a608017) (w 0x152c0f2806d0fc6 0x2742728826813b 0x23ca058c0e50a96 0x2c07280b1006a)))) (q (q (q (w 0x5444558031067a 0x217c006808f1236 0x209c08a8ace8017 0xc603985fd0272) (w 0x22ac01ac11508a1 0x23cc04e8827126a 0x1a5c3d6894b0062 0x217c19e85d50a96)) (q (w 0xd6446a409d81ca 0x22ac34b84ab06f6 0x24dc3b485990fc6 0x6ac07981150db2) (w 0x1f143de87c30312 0x23cc01886b10272 0x150c41385710502 0xc341f7890103ca))) (q (q (w 0x34047808d013a 0x145a018c0e51242 0x44c42f88f31386 0x12b44ce409d91c6) (w 0x19d417140b187a6 0x664058809d0cd6 0xbf406780df0a8a 0x23c0958901001a)) (q (w 0x255c16d85288263 0x23cc22b89c3056a 0x15140cc81130162 0x164406780df11c6) (w 0x4ac480885f001a 0x2c01887e3011e 0x42408988e28163 0x5340588138829b))))) (q (q (q (q (w 0xc43f18131011e 0xf4c2e440b18016 0x17f42968514829f 0x5440d086da82a3) (w 0x1ac47184e70d9a 0x2c40a788f3074a 0x4c40e581ed049e 0x24042a2814d0092)) (q (w 0x16fc04780310256 0x1f8c00682050016 0x23cc1e9881480d7 0x24d441381a1074a) (w 0x1eb43d9894b0e62 0xc1c11586971156 0x1243f1806b067a 0x24042a2814d10be))) (q (q (w 0x2c04780310256 0x2a12035c00d040a 0x17140c286d10ac6 0xe0404c89e116f6) (w 0x1ef432f84d50ef2 0x22ac3d988270e5e 0x1a5c1408aa7024e 0xc1c2ea822b0506)) (q (w 0x217c490808d067a 0x2932058c3d30356 0x1de41ee4131859a 0x25c4714151932e) (w 0x1740f280b501be 0x28c420784a30866 0x23cc0a6885f123e 0x5f604781ab074a)))) (q (q (q (w 0x1cac0be834715d1 0x158c34986270e26 0x248404686a10d3e 0x1ecc3b28a710e5e) (w 0x2ff4160825f02a2 0x4c41278c3f06c6 0x2c431187bd10be 0xf4c2a28049029a)) (q (w 0x1ac0d583a511e6 0xc40958901001a 0x2c604782050016 0x23cc0588281104d) (w 0x240403581ab074a 0x23c00580310256 0xb3a005c449001a 0x624552400d8356))) (q (q (w 0xc62a18b55149e 0x58c245828d0539 0x209c3b2826b06ee 0x335c4b98bd1127a) (w 0x2b4c49d8b031956 0x238449081890342 0x1ae2b584d30a86 0x122c146840d0e49)) (q (w 0x25cc5e8826b0646 0x150c49d8b031956 0xeb2058c56b09a6 0x23cc0988137002a) (w 0x1d9c09382a10946 0x6640ab88270fc6 0x248403580b1031e 0x134c2a188e110be)))))) (q (q (q (q (q (w 0xc406980d90ad6 0x162c1a48184802b 0x2c28381a50bea 0x217c2ea80990606) (w 0x152c3dc40318342 0x2c600581990133 0x1f8c01884a30e81 0xc1c1c0854b0162)) (q (w 0x15ac2c8885f067a 0xd2409b40318016 0x33c4a489ba8163 0x1a843de89890162) (w 0x29341d880c706c6 0x2c2b581a1059a 0x17ea069c03110be 0x68405840d98342))) (q (q (w 0xadc00a891a8163 0x364480800b018e 0x12200ac0b1122a 0x173444f40b18dbe) (w 0x3664468900818f 0x20fc005812b8a0e 0x2aec00a4131848e 0x228a00ac2fd0386)) (q (w 0x3620a8c81f04ae 0x33cc09b88e3020e 0x5400585070bf6 0xc3a00ac2fd0052) (w 0x4f2014c2470d4e 0x5617e8029002a 0x22ac413854b09c9 0x540d081510053)))) (q (q (q (w 0x246a06cc2df0016 0x1ae48a890100d6 0x36441f83010686 0x119200ac00b002a) (w 0x112400a40d9955e 0x5460a8800a802b 0x4bc40582e10261 0x540d786ab1062)) (q (w 0x163a00ac2fd0386 0x141c094867306fe 0xa3c46281af0016 0x242466083490d56) (w 0x6bc54b8cf3026e 0x376c25d89408263 0xbec0f685011b0e 0x4b609688630e76))) (q (q (w 0x31e44680c70015 0x2e7c29a829b025a 0x18f400880c90baa 0xc1c00585070252) (w 0x33cc1ae80150606 0xeda008c1af026e 0x4418b82cd02f6 0x1f2008c1af026e)) (q (w 0x6bc607888119e6 0x141c1ae80c68193 0x4c400880c90016 0x4442f812e8023) (w 0x37da008c6ab06ba 0xc0c183840110be 0xcdc48040c78016 0x70c11b8be30252))))) (q (q (q (q (w 0x1752064c3070a0e 0x4aa096c8c70562 0x2c2838129066e 0xe0412989528253) (w 0x8ec1db812902be 0x4dc2ad80c9025a 0xc1c0058cf3027a 0x1aac07c80c7035e)) (q (w 0x4600a81310022 0x1f7a063c2531089 0x326116881f0316 0x141c2a18aaf129d) (w 0x228c5d9881e81f3 0x63c06c40f981f2 0xa206cc5070d06 0x5441b180d9167e))) (q (q (w 0x2c06382a10a6a 0x29e0d580a70022 0xb341db836301f1 0x6ac0088015067a) (w 0x217a053c00b014e 0x31e07888550082 0x29e05380d98542 0x1262018c0311229)) (q (w 0xc402081c70702 0x6840088015060e 0x54404c800a81f3 0x4405380f90192) (w 0x440a84099802a 0x26435380288023 0x1f3a008c0f90022 0x1e843f5890d0e2e)))) (q (q (q (w 0x99434380f3020e 0x15444e0890f122a 0x213447b85d51bde 0xb7c00a83070016) (w 0xebc24c40998022 0x2b40648bd0814f 0x2e0c0178297075e 0x32bc1ad864714a2)) (q (w 0x37bc2a5833d0616 0xb7c2ea89c1060e 0x26400580150022 0x209c0c78bd0805f) (w 0x4419e8133021a 0x1cc03580150016 0x247c48d8d0b11e6 0x2642a5800b005e))) (q (q (w 0x5470085d51382 0xbe024801105be 0xbc428830b1581 0x4416f8015060e) (w 0x6cc0188826805f 0x5404c854b0022 0x38046f7802f014e 0xbe0088015060e)) (q (w 0xba035c1f51201 0x38042ea806b163a 0xbe00882df002a 0x1da401888eb104d) (w 0x152c19e86970f6a 0x37bc0534031802a 0x54183802f04a6 0x245401880158022)))))))) (q (q (q (q (q (q (q (w 0x38044184015802a 0x460088015035e 0x26ec09788310801 0x3c4008800b06ba) (w 0x63c5aa4015835e 0xc60d086fe805f 0x63c3f180d3104d 0x24544dd8b550332)) (q (w 0x24c00880cf0016 0x4204cc0150856 0x382424c40a79376 0x206c34181a10332) (w 0x15ac353854b09ca 0x2c00a88f701e2 0x3a4053816f113e 0xd841c040a78022))) (q (q (w 0x15e440f896f0932 0x2cbc3a2892f124e 0x3c400880cf0d5e 0x101400a80a709a6) (w 0x2b6353800b0126 0x33c357840511e5 0x2c04c80a70022 0x540568915015a)) (q (w 0x1a60348048802b 0x15cc1a383590d6d 0x2d1c1318ac70d2e 0x248426980150ad6) (w 0x1d943a2894b0aa2 0x2cbc3a687b51312 0x2c00880cf11e6 0x29e16f81c48133)))) (q (q (q (w 0x217c283812f1119 0x238c00a891f014e 0x245400880df01ca 0x1f8a04cc00b0132) (w 0xa40c4819900ce 0x33c3dd891516aa 0x238c00a891f014e 0x26400880df01ca)) (q (w 0x4407483050016 0x19e6608029802a 0x208a04cc35d0051 0x9dc47588a7101a) (w 0x2cbc4c487650aa2 0x23ec067806711da 0x243c005801101d2 0xa402080150132))) (q (q (w 0x460e9814e8017 0x5602081091095 0xad2014cb230015 0x19e020810f087e) (w 0x1bac0f982af017d 0x3dc0308063068a 0x29ac57789f30f16 0x7e416984051a6e)) (q (w 0x26653b862903a6 0x1a3440d866b00cd 0x227c04780390d12 0xe6353802902de) (w 0xe4c0dc80990091 0x227c18288fd0016 0xa401c809302de 0xa66cd80290fb2))))) (q (q (q (q (w 0x237201cc62f0cb1 0x2743f18915095a 0xa400589250ac6 0x4ec0c481af001a) (w 0x37140e3896b0226 0x1e645f3896a801b 0x19c3c6800c80cf 0x904024400d9b8a)) (q (w 0x209c2f4891480cf 0x3415a80290016 0x36089813b035e 0x24e2c485871725) (w 0xe841b382a90de9 0x2661cf8ddd0736 0x1a8204ec5e90015 0x1b4c4a58a7d06fa))) (q (q (w 0x1edc3d684ab094e 0x64c50a835711ba 0x242c08a8a210fc6 0x22ac05288f3005e) (w 0x24840468543013a 0x2c06785710052 0x119c5648c84805f 0x6343e4409d85be)) (q (w 0x6343f240a7832e 0x2fe0cd87a0815b 0x1b72064c19b0ff9 0x1f22069c0e501be) (w 0x63440b819700da 0x4dc679813d020e 0x19405340f18312 0x3a406989cd0276)))) (q (q (q (w 0x1f8a053c18901e2 0x12c18e40d3832e 0x4ec053810d05be 0x12e053810d0312) (w 0x115422d88430fad 0x76407280df089e 0x72c6f48c7c81e3 0xb7c1a180cb0816)) (q (w 0x12c0788b6681f3 0x205a025c393014e 0x802053c7a1032a 0x41c053878f13a6) (w 0x12c0c4810d0222 0x1b40cd85f2814f 0x12c0c480e50266 0xc2c20340f1814e))) (q (q (w 0x12c05389150213 0x23dc1ca8902814f 0x37c67780be8227 0x207c0cb87df014e) (w 0x6340cd80f10096 0x4243548afc8097 0x2b408e80c9100e 0x8c45b440a78096)) (q (w 0xe4c0ec81211336 0x8c0fa40bf8082 0xc742288335042e 0x10440182df0212) (w 0x7d40678b2681e3 0xcf43fd87cb10ea 0x42616f830b08ce 0x5dc04380270305)))))) (q (q (q (q (q (w 0x37a420e817b02e6 0x1e7c2338109013a 0x2fc3fd80f1022e 0xb7c0ec81970f8e) (w 0x32405681890726 0x201c1858041014e 0x1040e340278096 0x122025c8e3078a)) (q (w 0x160c049409d8c1e 0x29e0208c6c8127 0x852056c00b0e09 0x69c3ad40bf889a) (w 0x3c619c81668193 0xb0a084c2df14a1 0x185c35b41178342 0x4a60d68478823b))) (q (q (w 0x14aa096c1a70a05 0x18644b640c38186 0x4c630b8c4a825f 0x5d20a7cba31375) (w 0xd5c21b415183a2 0x8c2db82ec82af 0x1e1c39988c30092 0x10ac2df843b0eae)) (q (w 0x1d4c496889b09ba 0x8e1e984d314d2 0x1220b1c60d0091 0xafc0244167857a) (w 0x5d60ee804882e7 0x1220bbc1db0091 0x181c024417b8592 0x60e308804882fb)))) (q (q (q (w 0x1220c9c6030091 0x17e402441958c12 0x69e1658048834b 0x1220d9c2b30091) (w 0x1ec024407780ee 0x1c6038804880f7 0x122037c06f0091 0x8d402441b983c2)) (q (w 0x70e1018048837b 0x1220e2c2070091 0x77c02441d98416 0x1d603a804883b7) (w 0x1220eec2090091 0x8f402441df847e 0x126121804883c3 0x7b20f2c21b042d))) (q (q (w 0x86c0f541e78436 0x1f610d807c83d7 0x174a0f6c6170e41 0x7aa0f9c34303c6) (w 0x19e436085d304f2 0x1ec04e84448403 0x81616f883e8407 0x34920f9c19303e5)) (q (w 0x26240818aa705de 0x58c6a441038a86 0x9140678530840f 0x69c03b819f027a) (w 0x1ed43b4833b0532 0x29bc2a1834d0d2e 0x80c3b78b0b102e 0x11541e380290ee6))))) (q (q (q (q (w 0x18543b8854302c6 0x116c02583c9089e 0x81c3d08041038e 0x3744a4420391c6) (w 0x265c49884d3008a 0x1ef43ca81cf0d8a 0x16dc3db87b30e36 0x1a5c373896b03a6)) (q (w 0x8041a685af0ed6 0x1dcc1e5875f0776 0x150c3ce82030052 0xf2422786150ee2) (w 0x1040e3845b0096 0x238c34686a50f42 0x163206ec8e314de 0x210c7238517021e))) (q (q (w 0x115422d83c70792 0x8064718041038e 0x342c42185430f41 0xfc43b882010f2a) (w 0x71c1e4879d0096 0x17fc3b582030082 0x238c06e860b0ede 0x26640228dea8403)) (q (w 0x134c01180f50f62 0xd3400d81d307a6 0x1dc43548614808b 0x6c4b58795008a) (w 0x1e74025875f0776 0x71c22d844f0792 0x1dac305876f0082 0x8041a680dd0bfe)))) (q (q (q (w 0x238c01487730406 0xeda025c79f008b 0x334c0bd40dd82f6 0x1ec02441c78546) (w 0x80e03d80668403 0x21c0b3806f016d 0x59e0ee804a810f 0x10440080291175)) (q (w 0x5cc0d9825c8413 0x83600185ee8417 0x84e03d809d088d 0x1a40de8d530095) (w 0x16041df41bd80e2 0x3c004804a842b 0xf7c37840098026 0x206a009ca2b0376))) (q (q (w 0x197210bc8f50b06 0x18b40bd86ab0326 0x11c059421b8986 0x1c46b54047816e) (w 0x4ec088804a8447 0x41c6df422b9a56 0x8ac445804a8463 0x8de034804a846b)) (q (w 0x8ee11182310456 0x8f60ee8123063d 0x137c5e38d7f1c41 0x90603b813a847f) (w 0x42e08581050095 0x8fa121c20b0cad 0x3364025423f822a 0xc62123c67509c6))))))) (q (q (q (q (q (q (w 0x6e43c2424f83ca 0x98e038887884a7 0x2f1a13bc1a70489 0x60c345427999d2) (w 0xa0e1fa8b1a8503 0x32146c06912e1 0x3626f80031af6 0x82a147ce3103d5)) (q (w 0xa6667c804905ca 0xa6e1f2860108e1 0x8aa14ec3f507f1 0x58c346422b9366) (w 0x191424a8c628543 0xac602081b719f2 0x3a43c282470e71 0x12a123ca6f0616))) (q (q (w 0xd6a159c98b1a46 0x9e215bc0eb15ae 0x1345e3427989be 0x13602084df179a) (w 0x79215ec339080d 0x2bc418d8295852a 0x23da15fc2e70236 0xc7458081f10f02)) (q (w 0x1e8408382e7037a 0x101402e806900e2 0x19a0dec041121e 0x27b45ec81f102c6) (w 0x345c22c81cb0e8a 0x134c0798139019e 0x6f4020890f0046 0x2c02011c0b1121a)))) (q (q (q (w 0x8c47b81bd82c6 0x44e06781128047 0x134c07d816314dd 0x8c45181bd11ee) (w 0x8e4748029116e 0x3ee12289f700cd 0x3cc07d810d12d1 0x23dc6ba803709a6)) (q (w 0x141c001820d12b2 0x1ec0208029116e 0x8a01bc0230306 0x44c09c420d99ca) (w 0x32441fd842900ae 0x1ec01488b70082 0x60c1068b010306 0x8e2838023006e))) (q (q (w 0x2c045378b2911ed 0x41c02540378c16 0x13445ed40578222 0xaf440f873901e6) (w 0x2c04074841f0f0a 0xdc01488b7109a 0x55470d41118616 0x23dc08984d3085a)) (q (w 0xa445b85070222 0x243c01b88e9080a 0x374a088c30b0082 0x2efc18a80f7077a) (w 0x19445b084d310b6 0x7e4202836d064e 0x17405e87de8227 0x4dc09c8189033e))))) (q (q (q (q (w 0x3cc6fc8a9e817b 0x3a412b881f017a 0xdb4193811311ee 0x244408888a303f2) (w 0x10140118029116e 0x104487803711d2 0x298c11083e0817b 0x1aec130872911b6)) (q (w 0x18e465889ef0d72 0x1ccc3c387191692 0x3fc07b89d70dd2 0x2a7c384870d1266) (w 0xdb416986c71652 0x244446781f91c2e 0x446020890f080a 0x19e42ff8e370b9d))) (q (q (w 0xa445b80bd0b6a 0x2c046d588f68227 0x44e49b81130bfe 0x10cc47b80d50779) (w 0x7ec10f86371602 0x24442ef85db0bfe 0x23a4020890f080a 0x35605e8023006e)) (q (w 0x10d415684630961 0x7ec02f8acd0452 0x249c2bc85770202 0x194406a865f0a1a) (w 0x1b9439787530f06 0x24340e581d10226 0x2444467838d05e2 0x444020890f080a)))) (q (q (q (w 0x8c01b88e9017a 0x30d202fc029116e 0x2f402f80d58052 0x2c0406d88f680bf) (w 0x402089c0bd0bfe 0x381c577803b00c2 0x340c18e81f103ca 0x104487881f021a)) (q (w 0x23a405e81111146 0xa445b8023006e 0x44c486866305a2 0x243c202866302aa) (w 0xa445b88e90082 0x7ec4f84061806e 0xfdc2f08b2b0552 0x1c0437486fb13da))) (q (q (w 0x112c0ac80988203 0x32f423781010c6e 0x1edc3288d9f0d2e 0x275c362892f0e36) (w 0x354030805f0df6 0x243c2028911119e 0x23a405e81110082 0xa445b8023006e)) (q (w 0x1a7c237826680bf 0x24dc4a686e70f82 0x1e0c3c383630e3e 0x207c2ef8b210f16) (w 0x74c0e8815515d6 0x198433182d705aa 0x28ac17982f905a2 0x243c2028911119e)))))) (q (q (q (q (q (w 0x23a408888a30082 0xd3402f8023006e 0x17e05e8029116e 0x1f8416a81530dd9) (w 0x11bc38a8405007a 0x194465e834d0d2e 0xaa45db4061925e 0x30e206ac25f039a)) (q (w 0xfdc01e863700c2 0x32f4086846f01aa 0x1edc40f89310d2e 0x367c37487330e36) (w 0x1c044eb86c51296 0x233c1a6805f0df6 0x243c2028911109a 0x2f408888a30082))) (q (q (w 0x22dc011803711d2 0x1f409c40238052 0x12c11881070356 0xf60f180ca806f) (w 0x4ca011c0231229 0xd146e7405f80ee 0x2f60c18b0080c3 0x1a7a037c06f04ed)) (q (w 0x1222065c36f0c72 0x1a7c4b1869d0516 0x171a06ac5b715d2 0x18a45a6862903ae) (w 0x70c084410186aa 0xee2084c3070baa 0x12e40044111835e 0x54e29d80088227)))) (q (q (q (w 0x16b425c85550011 0x5560d78d930a76 0x2e6c00182e5049d 0x8c41db823502f6) (w 0x60e0d7823a82b3 0x54e5bf824d02a5 0x6ae03480710095 0x48e0ee812310cd)) (q (w 0x240a02fc0cf00bd 0x16407d41cd8046 0x25dc27c405980ce 0x7ee04e807b035e) (w 0x83645881031171 0x6aa10fc1cd0ff9 0xa5c0f24105820a 0x8a608783e68443))) (q (q (w 0x88211acb910469 0x2c3f7405180a2 0x4541324221912e 0x9361698c5e8477) (w 0x93e45c800b0ffd 0x270a130c34d08a5 0x1ec71185171b8a 0xa0a132c4df022a)) (q (w 0x39c02242678cfe 0x137c0748d86808b 0x63c40942778672 0xe1411e418f8336) (w 0xa6457881aa847b 0x7ba141c1a503b2 0x4843f2428b8326 0x164c04c844a852f))))) (q (q (q (q (w 0xa5a04cc5670952 0x31c1414297822a 0xa2614487248507 0x30e00485bd0185) (w 0x22e0638de90115 0x130431886910485 0x241c583891bd2 0x145c6bf8aa90636)) (q (w 0xa04090866b0cda 0x90e06381630082 0xa064be80bf0fad 0xb060e98b051439) (w 0xb0e35288950849 0x35fc05083e30185 0x169442380ed04f2 0x10642dc8d350cf6))) (q (q (w 0x15443fc804109be 0x367448640a18a66 0xd2c020890f0582 0x16e406781bd079a) (w 0x85a061c8f70832 0x62462e8371167e 0x130c2d485b30ac6 0x18cc35282c30012)) (q (w 0x1544061834b0a0e 0x201c061c54b0a66 0x3cc08a896681db 0x9060d68240842f) (w 0x209c0c6837118b9 0x152c48a85630b06 0x1f8a161c0c30696 0x6240cb85ab099e)))) (q (q (q (w 0xb0c62788ab144e 0x245407689210a66 0x30c2a889010a96 0x3b62a188b68187) (w 0x22ca150c6a70541 0x70c18f40ed81da 0x28605088068587 0x54a164c54b1229)) (q (w 0x6bc2a889010d56 0xb2406188c10142 0xa42a588b68593 0xb2e06180a10592) (w 0xa435285510625 0x30c05082c90596 0x1d603a82448143 0x12b437c808502b9))) (q (q (w 0x159c2b786d30952 0x285471687b714c2 0x284479808586ae 0x1d2061c8e11242) (w 0x5d412f80c3013a 0x70c025825d002e 0x301c18f82e705ca 0x5ec090823d070a)) (q (w 0x213c2574017818e 0x57430e814508d2 0x1b4c4a5837d02b6 0x1edc3d688dd19be) (w 0x1d61ab8a150ae2 0x4843aa85631c59 0x262061ce33104e 0x2a6c3db84a50e3e))))))))) (q (q (q (q (q (q (q (q (w 0x4861a6869714c2 0xc82164caa90011 0x10c43f9867500a2 0xb2e591890080a3) (w 0x22167c5830e0d 0x97216ac95b16be 0x31c1c0425d818e 0xb6e063888885af)) (q (w 0x237a171c0c71731 0x31c1e442ed818e 0xbee0638b9a85df 0x37a2181c0c71bdd) (w 0x31c2424305818e 0xc3606387a6860f 0x47a187c0c70f2d 0x31c292411f818e))) (q (q (w 0xc5e06389448627 0x2e1a148c0c70521 0x31c15c4319818e 0xc8e06388768573) (w 0x3e2199c0c7085d 0x31c0ac40f9818e 0xace06382b282b3 0x82a14cc0c70531)) (q (w 0x31c084420b818e 0x31e06382648213 0x11c059829f1079 0xe14181827b04fa) (w 0x133c0d882ed076e 0xac12240478d56 0x7c2ee40b38ba2 0x7e50e85b715d2)))) (q (q (q (w 0x6120d8c3130095 0x3840d5405180a2 0x43c1c385fd030b 0x99e073826684cb) (w 0x1f8a019c03303dd 0x2a24413429f9442 0x12a176c5630ae2 0x43c0d080311722)) (q (w 0xcde523859c866b 0xcee0cd8921144d 0x3344413818d03f9 0x33320fec0a109be) (w 0x13fc09a8c1b11a6 0x33c133867f1b0e 0x99400d8d2d1236 0x24d4413810f0342))) (q (q (w 0x1edc3d686c51296 0x240426f8357142a 0x22ac48a88c1100e 0x7fc5c24347923e) (w 0x29c453384f10cbe 0x1ecc3b28783132e 0x2841ab8a15154e 0xd5648a80db1242)) (q (w 0x15642ef840314b5 0x299c1ea83cf0cbe 0x1e0c381874d09ee 0xb4c12a8e3f0e12) (w 0xd660fc835701b6 0x22ac4798355068d 0x30440c34347923e 0x28c12e814705ae))))) (q (q (q (q (w 0x1dc0d5862f0c5a 0x25f42e8803b038a 0xf341de81df048a 0x72c26b84d51236) (w 0x2b5469284f714e2 0x99448080db0e46 0x1da449a8827021e 0x1ecc3da894b132e)) (q (w 0x6941ab8a150f5a 0x201c49080a102f6 0x6c201dc9151182 0x137c3c6828104ce) (w 0x28c0df891a8147 0xb2c1698915100e 0x23cc45583470076 0x61e006838e8077))) (q (q (w 0x5d4043864d00dd 0x66402583510fc6 0x8f400b83b1076e 0xe140d080db02f6) (w 0x209c60382e505ce 0x5e4038309014a 0x1f8c0f2827b17c1 0xec4504856506a2)) (q (w 0x5c02882fb0ac6 0xe14603875105ca 0x240405288270342 0x45418488f3030e) (w 0xb444c34017900e 0x4e46c5880480a3 0xbdc06780370bfa 0x1eb4362894b00a2)))) (q (q (q (w 0x3448a8a150f6e 0x158c08a84df1afe 0x74c1ab8807189e 0x5c14180a31236) (w 0x1c8a01bc807122a 0x19b460e891b03a6 0x301c19e827d04ea 0x36c0528827022e)) (q (w 0xa0c18680371202 0xec1848115002e 0x23cc40380a1122a 0x20bc71f40179182) (w 0x54c48083571156 0x201c00b81af0d56 0x29441340379182 0x201c18482cf0077))) (q (q (w 0x1aac0a98901006e 0x201c4608017035e 0x66c315401791e6 0x34406b8000806f) (w 0xdb4010400185a6 0xd2c47085071c66 0x32c2010c19b05a6 0x7fc38886c50002)) (q (w 0x1a5c512818d0f6e 0xb4c1a5836d144e 0x248405085070003 0x14648f801711c2) (w 0x1f8c620819f12bd 0x337c2568aa906c6 0x23cc71988dd104e 0x14c58780170336)))))) (q (q (q (q (q (w 0x45426f8563178e 0x22ac403838f189e 0x262029c91500a2 0xcdc2cb8a710e36) (w 0x66c1a58a4704aa 0x74042406f81b6 0x248416c872304d2 0x36c0cd834b11c2)) (q (w 0x245402988f31202 0x209a00ec0a1002e 0x14e05085eb18f2 0x2161b881430ae9) (w 0x160c0d188c90301 0x2040418085104e 0x252c0ad815d027e 0x1a5c3db87ad0da6))) (q (q (w 0x201c1a588e10142 0x240406d87e3032e 0x9043f1819700a6 0x45448f80170696) (w 0x201c00e80511156 0x5c19d891480a7 0x20414188aa8103 0x48200ec01d100e)) (q (w 0x23cc49088e10142 0x245400b801d0336 0x22ac0fe8016803b 0x7402988070506) (w 0x24045068c568103 0x14c14188ab0102 0x5c1a588070142 0x209c0c68c7880a7)))) (q (q (q (w 0x741a580a10bd6 0x22ac1658081802e 0x17b466a405180a2 0x283c48d83cd0396) (w 0x1f5c06d89db02ae 0x2042898b5f1202 0x28408c88ab022a 0x201c00e834b11e6)) (q (w 0x1442ec801700a6 0x7628888aa802f 0x1ec15a88270ae2 0x2402028c807002e) (w 0x4540638139005e 0x1ec15a882700a2 0xbe4608807002e 0x1b140a58e3f1201))) (q (q (w 0x285400d87b71236 0x247c00b88ab06ae 0x238a028c915005e 0x4540068e23057e) (w 0x50c0a0801e801b 0x56c0ae826d028a 0x27b43bd86c31a4e 0x1bec380870307b2)) (q (w 0x74c06d82f90582 0xcd406085fc803f 0x36c03a8827180e 0x1f8c0cc800d1202) (w 0x28402881151442 0x5c215892111c2 0xbc460891f100e 0x5cc32b400d922a))))) (q (q (q (q (w 0x70c04586410c62 0x43c04e807b0532 0x66c061402f86ca 0x2164039828e80a3) (w 0x6ea029c6010536 0x36c029891b141a 0x1f5c01780511202 0x844558aa918e2)) (q (w 0x2bdc413810f06ca 0x247c40380170142 0x3648a800d0696 0x264c638831718dd) (w 0x860e0810f1552 0xbb4010801d104d 0x5c0068915082a 0x19c4364401d900e))) (q (q (w 0x105408a8e1f0a52 0x5c0068021003a 0x45414f400d900e 0xbd400f88ab0316) (w 0x7ec17483571236 0x1aac5bf88270fae 0x2840d780c511ae 0x36c403892111c2)) (q (w 0x5c00680051202 0xf340ab401d923e 0x28404e807b1aba 0x340028901100e) (w 0xba448d401f802e 0x1b1400f81bb05aa 0xd2c10b86970f6e 0x201c050801d1182)))) (q (q (q (w 0x34002890101b6 0x2214471401d802e 0x132400e81c10f76 0x364038017001a) (w 0x29c200bc03b1201 0x84a00ec61d12ea 0x2a4a00fc4b50822 0x17ac410402182fa)) (q (w 0xee0b7889e805f 0xdcc5bc82331b95 0xd341308a5480a3 0x68c028407586da) (w 0xde1f4803680a3 0x9142e883ab0055 0x92c0b9862f03b6 0x3415087f08057))) (q (q (w 0x77c10c82448103 0x2166cd800c8107 0x74c3fc8dfd06d5 0x214043c2090ffe) (w 0x1f3c04080a10bfe 0x26140434085801a 0x204050808512f2 0x1fc400686a70f9e)) (q (w 0x2d5c01b87fc8103 0x22c18282c2806f 0xdc3f782970056 0x1ff46ce8b0b0fca) (w 0xae2ff8b570082 0x1ff46ce806f0ff1 0xac04688030fee 0x164c00c402b96ae))))))) (q (q (q (q (q (q (w 0x35459c844b1872 0x1de406584f70a9a 0x1cbc3c187bd132e 0x1ecc26a84d70e36) (w 0x49c0808103003a 0x1fe41e9834d0d2e 0x16dc401808d037a 0x6602088010fee)) (q (w 0x1ffc00c8d490ff9 0x243200cc02b02c6 0x35fc618401d805e 0x1f9414b80cf1552) (w 0x16bc71987ef141e 0x74c0208801069a 0x20401587ff0032 0x3433d84df0142))) (q (q (w 0xbc35487fc805f 0xfa40dd402f801a 0x1fe46f2877f0d8a 0x20043fb87ff005e) (w 0x104050802b0032 0x2c0200cc081001a 0x11b4009402b8c16 0x1840ab815d03a2)) (q (w 0x90c1f4819b05f2 0xac3fc84390fde 0x200c2838e330fca 0x32c3db86d30d8a) (w 0xd3434b87ad1296 0x1f3c3f880411002 0x2a2c3fe40138856 0x3400c80a10026)))) (q (q (q (w 0x2f343d281388027 0x24d44098019821e 0xac410688970f7a 0x1a2c459866b0cda) (w 0x2c40b181ab1602 0xbe0148041002a 0xde16983571589 0x18662a8171047d)) (q (w 0x361c0678037112e 0x19ec3aa804d1476 0x43c014804109be 0xbc45e8358806f) (w 0xdc45980411176 0x2fda037c0291162 0xdac3e980cf033e 0x1a1445c81d30022))) (q (q (w 0xdc459806f112e 0xa402088bb1162 0x117c45d4011805e 0x362c310402f8082) (w 0x313c6bf800312ae 0x10426f867b071e 0x28f44094003822a 0x2042008c0290022)) (q (w 0xde719881b0872 0x19ac33682b10032 0x58c0d58b010d16 0x4400a80410a0e) (w 0x131c03f80ae80df 0x20943e8819b02ba 0x2bec38d86c31402 0x33c030834b0dce))))) (q (q (q (q (w 0x35fc2b1800f1b0e 0x19ec3aa8279009a 0x1bc008804109be 0x24fa007c5f1021e) (w 0x7e416985150ac6 0x1862d78118809b 0x227c03fc0db050d 0x3c008806f00c2)) (q (w 0x1fe03f816e80c3 0x3e008800f00c2 0x2042030c119114d 0x18603085af1c66) (w 0x184001c6850005 0x1bc00885910082 0x1fc0304081801e 0x3c03780110082))) (q (q (w 0x1a94028400f8102 0x62008c5f10082 0x6ac580868b0cd6 0x6600a804102c6) (w 0x283c34281d30039 0x361c06788251146 0x1d541a585630126 0x43c0af84df0cf6)) (q (w 0x3c00888b70032 0x3c00887630052 0xac400088a28023 0x2444345866b0cda) (w 0x81c0b1890f116e 0x23401480410a0e 0x2a540264019801e 0x275c6de890d04ce)))) (q (q (q (w 0xd2c45182c70e12 0x207c45b800306e2 0x10426f86a9121e 0x248c45c40038052) (w 0x22dc4598b571522 0x104708401d8052 0xd3434b87b70e3e 0x20646f28820809b)) (q (w 0xec02686851c1e 0x1ecc03a871f0ef2 0x741a686970f6e 0x6400780110006) (w 0x204c4ee80fa8007 0x252c17b89350396 0x28543db87ad0d8a 0xb4c184835701b6))) (q (q (w 0x158c66e400f80f6 0x45457681b706c6 0x104459800f112e 0x1a2c33580bd0052) (w 0xca007c0030c16 0x4e400480fb1c62 0xdc08785f113ba 0x2c403d80410a0e)) (q (w 0x1a2c33580bd003e 0x2e240db40118c16 0x252c008811515da 0x1a2c33586970f5a) (w 0x3c001834d0c16 0x1e246438990801f 0x1c9c37980a90156 0x31dc1a282af044e)))))) (q (q (q (q (q (w 0x22e40e9801b1b4e 0x17c4004846100a6 0x2d743f6881306ca 0x234169802f03f2) (w 0x22f402088bb001e 0xc72008c0030052 0x27243368aed052a 0x182c02081150d16)) (q (w 0xa400888968033 0x46001800f0032 0x382a00dc00f00ea 0x1f44452892903a6) (w 0x1b140048a0100a6 0x1edc1b285f10e3e 0x38cc1a686971022 0x3c00c80110036))) (q (q (w 0x22da007c0030082 0x2f02008c0291516 0xf640db81d70ac6 0x13dc451872309aa) (w 0x265c00080db17d6 0x1a5c3d687b31296 0x244448688f70cd6 0x81c05e868b121e)) (q (w 0x23402085070162 0x3c008834d0c16 0x1d400840018006 0x6e0008003001e) (w 0x11740e783710ae9 0x74c2db87bd1022 0x287c373846119a2 0x1a94139866b114a)))) (q (q (q (w 0x229c0028d4d16ae 0x400c801b1146 0x1040078011069a 0x4c001860b011a) (w 0x842000c0a1001a 0x127424340038c0a 0x24bc4a3838c801b 0x39c1a4400f93ae)) (q (w 0x460d08387027a 0xf5c24587af025d 0x1da4149850f0782 0x1ed4497894b041e) (w 0x23842a58a150f5a 0x4485856b11e6 0x6600889008027 0x1f8c0008a2d1215))) (q (q (w 0x242c495801900f2 0x13cc00988070002 0xd246df88e28027 0x684008803100e6) (w 0x4e00988c08023 0x1f8a00dc4230265 0x165425682f300be 0x1edc3da86c50ed2)) (q (w 0x23cc169856b0d2e 0x152c0d080011216 0x230400980f3100e 0x1f8c03b801a803b) (w 0x15ac5148a091202 0x22ac1c2831f03ba 0x3cc46081a1003a 0x448588070026))))) (q (q (q (q (w 0x33c391401b89e6 0x68400c854b0266 0x9140e584f3100e 0x6c03d817b013a) (w 0x4c07988c1100e 0x19403682ee8033 0xb4c0fc893e8037 0x101442e8d1e803b)) (q (w 0xf6a00fc4ad00c6 0x1b144a58a63150a 0x1a5c3db87ad0e22 0x2484470856b0a96) (w 0x448580ff01ee 0x97c1948248805f 0xc3426c85210f26 0x1b2c48f812f0c76))) (q (q (w 0xd8c254831f03e2 0x1a741eb8dd914e2 0x1ed44a587690d42 0x15ac2a586970f5a) (w 0x23cc079892111c2 0xbc45580011216 0xbe46080130032 0x3dc542815105e1)) (q (w 0x8b45e8403185a6 0x3cc2a58a210022 0x46000890b100e 0x252456c81610085) (w 0xc400889010dc2 0x252c4cb86a107ae 0x1ecc38886c5125e 0x152c34b87b70f5a)))) (q (q (q (w 0x242c49088e10ad6 0x6400988c10002 0x2c441154011805e 0xd5c00840138462) (w 0x15ac4bf88988023 0xbe07080448033 0x2d40998031812e 0xde2568a568067)) (q (w 0x66c716404380c6 0x44000890b0ad6 0x1160368ce08023 0x3812021c19d0085) (w 0x67c019404d897a 0xbc09b4033821a 0x6bc0af8349051a 0x14646089150446))) (q (q (w 0x246c10d81930165 0x1b143cd82f70b86 0x1d645f5874f0e8a 0x14448084d301b6) (w 0xb4c000890b0722 0x9f419e81fb1156 0x3704196835104ea 0x201c355817b0222)) (q (w 0x1464608011122a 0x4da029cb291201 0x69c03b8db30062 0x121c2d540318346) (w 0x36cc01881790136 0x1f8c26781a700ee 0x24840d18a27032e 0x4448a80511156)))))))) (q (q (q (q (q (w 0x7dc4134031900e 0x144000890b0062 0x448580531156 0x1462a881568063) (w 0x68c5b381850455 0x3740528b3680bf 0x6bc0c186ab1202 0xc240088915100e)) (q (w 0xa2c02440618062 0x2d145fa82a303c2 0x209c46080011216 0x4e401781dd063e) (w 0xd2c0c4805f04c6 0x4448a80310456 0x12603088c1100e 0x154c15586d911a9))) (q (q (w 0x15e43678bf50f8a 0x1240798371163e 0x6240d687e30696 0x242c49088e10456) (w 0x23cc03088c10002 0x2454018805f104e 0x1b42024c8070022 0xaac36c81690dde)) (q (w 0x1ef429f8553054e 0x2c7c3678bf50f8a 0x4fc1a6819106e2 0x41c17387e3019a) (w 0x6ac03b80e109c6 0x238402f88270092 0x2454000890b1242 0x230440380310022)))) (q (q (q (w 0x242c02988f300c2 0x1aac0fd40498002 0xc7c5a281ee80a7 0x52c01781dd0406) (w 0x44858bd51202 0x14c4608653104e 0x35740188d750272 0x4448a880700f6)) (q (w 0x240202fc049013a 0x17c41c83eb17aa 0x357441380531182 0x12403d809d0ca6) (w 0x201c000890b0062 0x92018c011122a 0x133c4c18039001a 0x246c3f18635059a))) (q (q (w 0x36f412680910d46 0x35c4eb86d70f8a 0x2364384870f0e22 0x209c07e837b0a0a) (w 0x5541ab85630c0a 0x23840d786ab17ae 0xc4000890b1242 0x364038011122a)) (q (w 0x6b441387ab0fc5 0x201c000890b0346 0x960188011122a 0x33c01789431975) (w 0xd2c012813b026e 0x201c455800d1182 0x23042628d2e804b 0x3cc1698921001a))))) (q (q (q (q (w 0xef2012c8ab004a 0x2d8419384ef0ca2 0x22aa01cc40509a6 0x242c0128901101e) (w 0x3d446040258002 0x201c49088e1014a 0x242c012830911e6 0xab45f940498002)) (q (w 0x209c3f1834b06e2 0x6bc0d181ad1182 0x201c000890b0312 0x14e00889150062) (w 0x4c404a8637091d 0x26bc2d986950946 0x14cc29f8553126e 0x254412f87bd0f82))) (q (q (w 0x5641b183030d42 0x158c3028565104e 0x1aac0aa8bd705c6 0xd5c202802511c2) (w 0x242c0188b291202 0x23cc48f80530002 0x17e4038011122a 0x5b429f85530881)) (q (w 0x26f452f80cb0d2e 0x1c6c38e894b126e 0x65c19f8a9d0e32 0xd5c02f88c1055a) (w 0x24844708b291202 0x18c48f80011216 0x17e3f188f30062 0x2762023c2cd008d)))) (q (q (w 0x7ac2e8891b135e 0x22423d81f10c9e 0x2bc02d803304fe 0x242c070802f008a) (w 0x23cc01880250002 0x133c001826f0b42 0x16e0088915100e 0x138c06681470571)) (q (w 0x184c0228cad0756 0x199409a8e4508f6 0xc210805b09fa 0x133c01880010192) (w 0x247c029835700be 0x14e4038011122a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,74961702841846459052318865),(2,123709488275657),(3,127008962437172),(4,14631420108),(5,12953264180),(6,1117009818528702517),(7,8458787373724041615894471007084566),(8,16643792949),(9,9150544437793768341657),(10,1121514518138265747),(11,614082339675143057006775418933),(12,436896996973330492),(13,950343643813781641),(14,3800452651637692342313),(15,255044968012293730547548889105),(16,140754200338472),(17,123155570753623),(18,16644489269),(19,100609676443681),(20,16711688345),(21,16711852233),(22,1098968479300739124),(23,117108257235078),(24,16643432488),(25,527425327630493009757667991688),(26,968374536943902772),(27,255044968012293730546005188616),(28,1182079707145181184783773638010309831775371270),(29,1121512865716142134),(30,1031424929914322984),(31,8560320694376492990597),(32,2040039),(33,255044968012293730548219977745),(34,1116976830026489993),(35,123708011634833),(36,1117002664455348255),(37,9798992004),(38,62569438229367236444020881),(39,7600914342913118437519),(40,46733808115765),(41,614087780837703226642178162741),(43,100615582834820),(44,70126183936238790938525736),(47,1117019164848029749),(51,1044926384022028328),(52,84121834545192),(53,14228578388),(56,84121834528808),(62,7379346223155702169641),(65,70126183859674299409661992),(70,67),(71,14362550358),(78,15638011944),(79,1013423726283399303),(83,9187478466036428816584),(86,7785350241959946649652),(88,16711983144),(93,569519521350397852855865434266),(95,1040457422635442381),(105,136349106053153),(108,1153027618150424628),(111,84122639949876),(113,117107988783156),(114,84122639835188),(116,117108257234996),(117,117107988668468),(118,1008922877649199168),(119,106115691372696),(120,120960574332980),(124,6004160274533110137260326015803400),(125,70126183859667699789512744),(130,716156463525994536),(132,869298644212678696),(133,87421443301508),(137,123709689569484),(142,4021840609816753848364),(143,1040453574142976132),(145,968374534258720808),(146,1022632168001088806074351689766),(147,3726656680789795217468),(148,604182749366145640317255295109),(149,1117009268035534935),(150,68009087940328049477820551),(164,125908377215129),(165,15369674953),(166,1117010915356762244),(167,12544902946952722399284),(170,9445746397715535241369),(177,16712015912),(178,118208708272223),(179,824250550828695592),(181,136354811519177),(187,95118829191208),(189,12953460776),(190,136904835899432),(199,105563720261665),(201,15638241320),(202,128108474212392),(210,15638257704),(212,117112150016204),(217,11879702568),(220,90718635196456),(225,100617059360808),(227,10921341783677694550024),(228,1121520015695740980),(230,123159664861280),(234,13134536697924534214661),(236,127005875298344),(238,100616522227752),(239,1044931881714614312),(240,792724804889280552),(241,125905154768936),(242,1035923583015108649),(243,1026915284114505769),(244,125905155432500),(245,774709854475821097),(246,945819136932369209162186866732),(249,1031448572635545640),(250,136903426236500),(256,8560194570494497988648),(258,959370087005102132),(259,16711950376),(260,16710942784),(261,12483698728),(266,1117016417613045964),(270,31133049917346786107006998),(271,15034138720),(272,100059853537332),(274,169330495381557),(276,7932816108158431928453),(277,959367336682528904),(279,1116979574845644865),(282,7010586994712637522066),(283,689131016531509288),(284,59379332587570),(285,968378385771470900),(290,1044931881580167208),(291,75263491484806607451226164),(295,125351036977204),(296,210562987049025),(297,7859137218253643218984),(299,5838921759),(300,47834460495922),(301,454910297112125505),(302,12483674284),(315,968391031631585332),(322,255046176679795871702692831273),(324,4095636594410358448172),(328,12819341489),(331,118209782145054),(333,125907840344200),(334,8449577176787116400692),(343,32038895664264827462058000),(345,7933059319032997625988),(347,9187446939737511731252),(349,1153045214430617760),(350,959367336011399220),(354,46733606707248),(356,968387183273828502),(365,1153027619761160244),(366,262462330902642123870004674578),(367,12282388532),(368,12550823988),(369,1153027620096893088),(373,130307430383805),(382,103365100077108),(383,1098976176620339252),(384,1098981675118002228),(386,105015642783903),(387,604181237950562665652353704084),(389,16712114228),(390,1040437629076996246),(391,68009715021525870290542728),(392,6510272577),(393,8523427206779434082451),(394,3800421137435886804999),(396,1121518367771648213),(401,896316941429547060),(402,3813571725788028242769795109485339195553800196),(405,15975159623998677360666),(408,127008962355252),(409,9445602264933461123217),(412,16443416628),(415,175926222856209),(416,1819512527936528430),(417,16443547700),(420,1116980129031184516),(423,604183656060510382629311807620),(429,1121496923536261172),(430,136904298733620),(434,968387732828315801),(436,122113314174702019078856736),(441,1013428126947205273),(447,1153045213893746848),(449,1031427681042202664),(458,47834460594196),(459,180758893067900761519392292881),(460,391848905735929887),(462,47833118375967),(465,74961702756264319216984116),(481,216060880781411),(488,12101519029247312207942),(504,959382182505422900),(505,1753174),(508,968391031027605556),(515,1098978924459884596),(516,15385039474368149225524),(517,1098976177224319028),(526,9002875904114023366708),(531,1035945575462789254),(534,9002875899714097807412),(536,126457260597391),(543,8597218684474540343433),(552,100617059221556),(558,169328750534692),(565,495452590369857609),(570,9445804950009255690412),(576,15906668685),(579,1117016417478811854),(582,1892504),(584,9002812836675132104756),(587,1062976521022120100),(603,62569327548896197049720968),(621,50581897404464),(626,53332488413215),(629,1044952225297277064),(645,7674764365205163204753),(663,73752887671166672938623108),(668,193520556793888),(672,2398355982999265525792),(676,1585320400316342304),(679,1396161518579933222),(683,1013427027905683604),(703,8302021238599640678559),(717,12986944728737727979552),(721,391848904460853265),(727,3800466164085841895465),(747,136902620020800),(753,118207567093843),(770,1117016417612955807),(785,126037453125510951858634804),(797,1648378493358686254),(799,8301967182756440096913),(801,8707894651364685422644),(810,495452588222111785),(813,1720428389808480311),(818,1031448024021835924),(823,1026937826451808308),(827,127008962633926),(830,968380035038961716),(834,2040037),(845,118210788794515),(852,16711950549),(856,905311496300437556),(862,959351393092788276),(869,15237474527328594370598),(883,27985150012),(894,396187059518215414764439674916),(895,905311496703254663),(901,1724926489730007071),(904,3547447),(906,14942340130748496445506),(911,3547457),(914,4095636594410358423596),(923,8302034753246343667857),(924,73753072138612911082086548),(926,229254751731762),(931,990910129816936500),(932,81919321194561),(934,3514709),(942,8301998716202987495557),(944,968361891083739188),(966,1040449725516685447),(977,7859002109165579575348),(980,6510329921),(999,16711688264),(1013,1031424930250530868),(1018,1031448023216103557),(1026,990909026278645893),(1028,31133566520765789206003734),(1034,12101501001654058950673),(1049,486439341653360657),(1051,604184865318429938479321612437),(1052,1116993323170717828),(1056,8301994212603360124980),(1057,16711950388),(1065,12818587713),(1068,125907840344228),(1069,3210116318229397250103),(1070,124825391327875845084078121),(1073,1013430326977044532),(1075,100616455241780),(1076,116009483796532),(1086,851233662061248543),(1091,9445777913566272692397),(1093,104465886683271),(1122,1013431975439507609),(1129,15034196175),(1131,1013430326172065945),(1148,23623114783),(1151,15385048483766427336781),(1161,210014103412791),(1176,1720550983878541359),(1177,3383607),(1179,3416445),(1180,1031445275242340485),(1181,486442092378890272),(1189,3383679),(1200,8781663611061588770958),(1213,8301750989632757203080),(1214,127008962699471),(1218,16711983297),(1220,3416405),(1227,3449173),(1236,25637543998),(1238,495449291633631264),(1240,31133566520768538924982345),(1242,1153045214430568608),(1245,1116976830227316788),(1246,15385543879723760132137),(1259,3416373),(1268,8449622213886123122823),(1270,3383655),(1273,255046176163273525740431646761),(1274,57429880105953286979477646),(1287,414364154623983636),(1288,414366903872970784),(1293,7416307274094698725521),(1298,3394493676527376810022),(1299,477417298320597024),(1305,2398346975799809458208),(1310,6509994015),(1312,53329871126564),(1313,1540284404713799750),(1324,900803498021822473),(1335,16712007732),(1337,549703412597448901392638066830),(1338,8523251546600273862791),(1339,3984960646211910934569),(1343,3514711),(1347,1860040527677186103),(1351,1531274456545656883),(1358,486424497441079328),(1361,12544240884268099321929),(1364,120410952949910),(1366,732917933985686871803571765256),(1380,12886450351),(1385,1585320401457291296),(1390,21542699068),(1401,869295344068010035),(1406,116558434312327),(1407,46733606518815),(1408,16712007893),(1409,436900847075967008),(1411,716156463458951304),(1413,53332488495135),(1420,46734747664449),(1428,5839167541),(1432,9002970490149880799365),(1434,124808999780502),(1438,4058747622507218919465),(1450,436896998315261972),(1451,16711983329),(1459,1013410532143866004),(1465,17181909221),(1472,11363865441279261712425),(1479,8560302670631463493777),(1480,87971199107205),(1501,1040432131183132807),(1514,47834460594207),(1515,1013427027905618080),(1524,1153045214429700129),(1533,210012559884319),(1541,1720493269249605694),(1542,13208332681418425950249),(1550,1099008066954502308),(1563,470472529852196690280275697737),(1569,118210788769887),(1576,27985092661),(1582,423374103261970464),(1584,1117010917370028062),(1593,73752887671172173986431108),(1603,14942340134597927993410),(1614,29319919527918515347783700),(1620,851233662195957792),(1628,7674638256168252850309),(1643,29319919527919614859411478),(1647,53332622688309),(1656,66796730625444760787353622),(1657,87971199090823),(1667,1026937276964839565),(1671,1544791303614152742),(1691,108202661339699891323461673),(1692,46733606707231),(1695,9445849982156701696159),(1704,46733606764576),(1706,83572548182049),(1722,108312164221061),(1724,3615931166605422510100),(1733,1008928926910234782),(1741,16711852225),(1747,3800484172986658979881),(1765,8486484173537817460935),(1773,1031444175731146949),(1818,6510092343),(1826,117111747141780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676382 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd8c4a589a90941 0x18fc04d87ad084e 0x121c34b809f0b0a 0x209c08680530a66) (w 0x2ca44808357073a 0x230426780011216 0x2454012805f008e 0xd3a029c8070022)) (q (w 0x9d413e866d092e 0x20e403e830d1776 0xaec2d988050352 0x1aac171822b17ae) (w 0xc469f8017035e 0x6bc012830911e6 0x4448a86ab100e 0x1b8c079800e802f))) (q (q (w 0xa8c0e386fd0dca 0x246c17581d30cb2 0x167c24d84950cee 0x5545eb84870ac6) (w 0xb8c01880011216 0x201c0d780250d56 0x209a007c011122a 0x2404024825915e6)) (q (w 0x944038017001e 0x18c000890b06ae 0x3e47980310fc6 0x97c08e836f03d9) (w 0x125c0e581eb08ba 0x14cc29f85531272 0x24dc4de86971236 0x1894480894b13ae)))) (q (q (q (w 0x2a7459487190e36 0x23041568197067e 0x201c47087e3001e 0x448583570062) (w 0x5e0968a74801f 0x4d4722805d1559 0x1a841b18017005e 0x74c4de86e50f7a)) (q (w 0x16ac05f85631236 0x209c2bf810d0006 0x24042678357073a 0x9402388c11652) (w 0x6b4000890b0062 0x4448a8053001e 0xcac3924017900e 0x1a7c12f813f1262))) (q (q (w 0xc140bf871f1296 0x26c3db87ad06c6 0x1a5c24185850c7e 0x43400b8533090e) (w 0xe7459488271202 0x3c0d680471182 0x242c02985d906ae 0x4448a88070002)) (q (w 0x27d411a400f804a 0x4341c28137009e 0xbe5c0891a802f 0x7aa024c197144d) (w 0x246c3008859110e 0x1c0c3a684f50b82 0x36c11282391af2 0x24043ae853309a6))))) (q (q (q (q (w 0x1aac0068605136a 0xb4c02488c1118a 0x242c00780311242 0x24540d183570fc6) (w 0x12600088070022 0x23042998add067d 0x13e26488c50b56 0x24040a5802f0aad)) (q (w 0xe8438d89d718a2 0x5c46082ad032e 0x22ac02786050b0a 0xc40d183570092) (w 0x4448a8807001e 0x168c46040178fc6 0x22aa017c90b118a 0x163c1bf8013001a))) (q (q (w 0x23040d788d70d56 0x5c413802f0b46 0x2454403800f0062 0x1f8c000890b0022) (w 0xf343008b8e801b 0x24040e980511236 0xc3c2998487141e 0x209c0868135019e)) (q (w 0xd5c02388c1073a 0x94000890b0062 0x340d6800f00f2 0x4e4038011122a) (w 0x2404275864f0065 0x246c0e98a0f0aa2 0x4c2d980030536 0x209c0868135019e)))) (q (q (q (w 0x9402388c1073a 0x132c018890b06ae 0x340d6800f00f2 0x44038011122a) (w 0x200c01488bc8007 0x1ffc01488b8801b 0x1fe401488b2801f 0x204c01487e48023)) (q (w 0x5e01d87f88027 0xc8452181f11a1d 0x9616886610cc6 0xbe000831107e5) (w 0xc0b18b010021 0xde41574031805e 0xa146d3826b06ea 0x344f9801f14ee))) (q (q (w 0x15ac0018209080a 0x1f1a00fc00107e6 0xccc6aa8a59006e 0x1fbc0778c3705ca) (w 0x15ac104842b003e 0x1fc4353800107e6 0x261400740338006 0xce00187f10066)) (q (w 0x290466f83630049 0x7c44b810d0ad6 0xfcc104840503a6 0x7e00180290002) (w 0xcc00f8685001d 0x28f4009400f8006 0xc440188003001e 0x12a007c00107e6)))))) (q (q (q (q (q (w 0xac2eb40138a5e 0x7e0078003005e 0x10447d85af002d 0xc400f88b30006) (w 0x3e001800f0f9e 0x742998be90a81 0xd34169836d144a 0x1aa4001401d83f2)) (q (w 0x7e000800f043e 0x5c00886a50039 0xc103804111f6 0x4007821f003e) (w 0x600083f31652 0x1c52001c4c30225 0x152429c8c870b36 0xd94164400f8336))) (q (q (w 0x142c5394011821e 0x106c34d804a803b 0x45415e401f8f1a 0x1b8c02e80f8804b) (w 0x7c40cf86cb0266 0xd8c1b8831f104e 0x1f8c3f588390032 0x15ac003891f0086)) (q (w 0x190c1a440198002 0x78402a81388053 0xfd4138804b00d2 0xb41f882e106be) (w 0x3a417e886905fe 0x201c00081e30686 0xc60058806805f 0x2302017c001005e)))) (q (q (q (w 0x7c6ed40339c6a 0x137c3c6804b0626 0x7e000829d07f2 0x6343f1801d104d) (w 0xd4c5088189032e 0x218c28c8dcb0862 0x7c48a8215029a 0x1d1c13b829d0a66)) (q (w 0x23c00081490612 0x196a00ec8c10066 0x230400fc56b04a2 0x284404d80d28067) (w 0x16ac213853312c2 0x209c0d18605013e 0x195431a8353073a 0x2425c8507123e))) (q (q (w 0x307201bc00110c6 0xe5c41981cb0c4a 0xd4c1a18197055a 0x192c014403b8002) (w 0x26c026850b14e6 0x16ac299803b0fc6 0x209c0d186050b62 0x16ec1988353073a)) (q (w 0x23cc1b68309006e 0x218c00484b90292 0xcc01180e90cca 0xbc00e88c10002) (w 0x760008031100e 0x92011c9330249 0x222a012c00101d2 0x7740ef80670522))))) (q (q (q (q (w 0x5ac00c88f28053 0x242c102833d007a 0x2c46080e9004a 0x66000801d1156) (w 0x209c00c8b67043d 0x9c102833d0732 0x94485800b1182 0x201c00e88ab01d2)) (q (w 0xffc60640198002 0x663428018803b 0x3ea017c4050439 0x22aa018c04b00e2) (w 0x2c46040339c6a 0xde0008033100e 0x1c6c5198989151d 0xde34280368077))) (q (q (w 0x1f4c09d801b087d 0x2c0c78199021e 0x29bc00a80010312 0x2402021c0010082) (w 0xdc00c88f716ae 0x12600082fe808f 0x37a026c0010601 0x407140518002)) (q (w 0x16e00080e480a7 0xc2a02ec00101d5 0x419c405f8002 0x18e000834280c3) (w 0xb82032c00105bd 0x40f4406d8002 0x1ce00089ba80df 0x29ba03ac00106b5)))) (q (q (q (w 0x41ae40778002 0x1f600083f880f7 0x102a03fc00105b5 0x40a740818002) (w 0x21e0008450810b 0x188a044c0010921 0x4337408b8002 0x24600082dc811f)) (q (w 0x1af2049c0010d61 0x43a340958002 0x2660008760812f 0x101a050c0010fd5) (w 0x420e40a38002 0x2a600083a2814b 0x10b2055c0011085 0x400340af8002))) (q (q (w 0x2ce00081c8800f 0xc8a05ac00110cd 0x405640bd8002 0x2fe00087a2815b) (w 0x218a060c0011081 0x420440c38002 0x31e000867c818b 0x3a2064c00101b1)) (q (w 0x407840cb8002 0x34600081e2819b 0x6e2005c0010015 0x401340d38002) (w 0x3560008176804f 0xd206bc001048d 0x401640358002 0x3660008382805b))))))) (q (q (q (q (q (q (w 0x81201ec0010079 0x40f940db8002 0x37e000812281bb 0xada070c0010211) (w 0x412940e38002 0x39e000824e81cb 0x9da074c0010441 0x411d40eb8002)) (q (w 0x6544f480308003 0x3c60688063005a 0x20da07ac0b11229 0x16400c80f1166a) (w 0xc4034806700aa 0x1560688063005a 0x1541f983951181 0x12406780f5040e))) (q (q (w 0x1a4122820b00da 0x18c005802d0062 0x64c06885d9006e 0x201c35280208063) (w 0x11c01b80310ffa 0xdc34289148043 0x27b400e83728063 0x63433087ad104e)) (q (w 0xd4c5088a250d2e 0x2c46081f90aa2 0x1c2c5fd401d8156 0x265c0428a1a80ab) (w 0x1a5c15687b30fc6 0x42c2a88353058a 0x134c3fa8b57104e 0xe202ac36d00aa)))) (q (q (q (w 0x1544017831501ee 0x2d5c49088f310b6 0x134c0fc836d00aa 0x7e4011402f87e6) (w 0xc400e802e8047 0x230200ec0470042 0x2c018801d16ae 0x1ff45ab8806803b)) (q (w 0x4da00ec037003a 0x24c085804b00a2 0x10448a40218dfe 0xbe00e8037121e) (w 0x2aa408f806f007d 0x25f42f6810f0b06 0xc469c88268063 0x2c5ab891f1182))) (q (q (w 0x3741e68b188063 0x2a1a01cc5bb09a6 0x18ec14487930786 0x252c350869f0aee) (w 0x1a5c15282a90f5a 0xe42a88353058a 0xfcc26985bf06da 0x7448f80470062)) (q (w 0x2d5c460802f16ae 0x2002017c02f0016 0x7600e802f091a 0x744518b571155) (w 0x1344605401d806e 0xc605988f2805f 0xde403807b0fe1 0x230401cc00b100d))))) (q (q (q (q (w 0x640588900807f 0x47c02d8228808f 0x284016804a80a3 0xb600e80d100c6) (w 0x2c400e80df100e 0x1661ca83f280ab 0x3182016c02d0fe1 0x16e1b1831b06e2)) (q (w 0x162034c0191201 0x11c02a803d019e 0xfe01f803d803a 0x5f407080290059) (w 0x34406c803d007e 0x7d40344029803a 0x354200cc01d0032 0x64013800106c6))) (q (q (w 0xb63428807003a 0xf60438afd03c9 0x32740678ca90099 0xe6201fc4d30a86) (w 0xb41f9802706a6 0xb41f94047803a 0x18c2b5803e80ab 0x79201fc01d00ca)) (q (w 0xc14445831f1592 0x1d2402680810266 0x73441388390346 0x1c0328063007e) (w 0xb401383930052 0x7405084d3008e 0x1e02a8019100e 0x2dcc352803f043d)))) (q (q (q (w 0x74003802d004e 0x2302003c0550032 0x1a1440380070016 0x35d40088c72800f) (w 0x32c03e80eb021e 0x4600384df00c2 0x18402e80d30091 0x14c08d80ae8033)) (q (w 0x19406f80190096 0xcf4045401980c2 0x15141b68b02803b 0x23fc388854e8053) (w 0x3c643876d0eca 0xda41a0803a801f 0x7e431c8029001e 0x15141e9836d167a))) (q (q (w 0x23040198914801f 0x201c42980008053 0x19402d402d9182 0xa401689148067) (w 0x35404140299216 0xee00587fc805b 0x1da014c0390051 0x11e014803f82c6)) (q (w 0x2c1a00ec01d0dcd 0xdc45814049821e 0x234c053404b8ae2 0x38d43f7404d8632) (w 0xac01440538fe2 0x9471a889c80ab 0x1f3c02a88b10fee 0x234c6c540558052)))))) (q (q (q (q (q (w 0xaca008c011012e 0x44029806501c6 0x1c014808f009a 0xa46cd80550856) (w 0x17c305868a80a7 0x28a02cc02900ab 0x5940f2405b822a 0x252c05a83630d42)) (q (w 0x1eb408a8001006a 0xd4c71a8697113a 0x22c447287f70a86 0xa4023804100b2) (w 0x43c2f1403580a6 0x229440881270f52 0x2c0a02cc00706a6 0x16c1b180bd1886))) (q (q (w 0x16401381150002 0xd8c01740599616 0x608a80010f7a 0x17c71a8059002d) (w 0x6c28a40178a96 0x204c2b1810f0092 0x205447c85970fa6 0xf4c062872f0eca)) (q (w 0x5c45c80431166 0x1c21580150a96 0x2d401e80a2802b 0x3c3f7804b052e) (w 0x1ffc40188010a8a 0x1c0cd808d0ff2 0x10401a80150fe2 0x14c014804700be)))) (q (q (q (w 0x205406487c6801f 0x314272872f0fca 0x151400587ff07a6 0x21f41d94015800e) (w 0x1f940da8189059a 0x1fbc06380ef00fe 0x1fe43538545002a 0x14c007800b0f9e)) (q (w 0x49a007c029008e 0x13200aca250cc6 0x7e400a40118022 0x49c00088a2802b) (w 0x15441e98015003a 0xd4c474801111ee 0x243c48680770c16 0x22dc02380290082))) (q (q (w 0x3c3fe8007001e 0x61f9800f0076 0x802007c8c1003e 0x70c0d98c73013a) (w 0x32c05680e500c2 0x2540b34011800e 0x974052832f063e 0x36c04080570022)) (q (w 0x19403080cb01ca 0x18a4048873c8023 0x335c05c87650c72 0x2b4c4d6893b1606) (w 0x2404269854316aa 0x24842b585b70022 0x22ac013891b100e 0x19a008c0071182))))) (q (q (q (q (w 0xc7441c80d300e2 0x4448f81d9034a 0x440388ab00ca 0xc44000400f801e) (w 0x3e01f800e8023 0x33200ac0111181 0x79c07984d119e2 0x1d404080a30e72)) (q (w 0x1c03b806500be 0xf440ea8324802f 0x1cb43ba880914fe 0x34dc42e81f90f12) (w 0x6e20285b70ad6 0x35c00b81890111 0x18dc00d889700ca 0x32c01588b108d6))) (q (q (w 0x22f4456805f0ad6 0x1c45c80411176 0x3c00080110fe2 0x1542eb400f802a) (w 0x22cc07688bb1362 0x10400780111172 0x1c000856b002a 0xb2008c039001f)) (q (w 0x5ec0b184750496 0x11ac31a86370036 0x3404680410612 0x1a9c1c980e70412) (w 0x3bc61b400d800e 0x39c00680e900ca 0x2c1c9856b0412 0x4400080070f9e)))) (q (q (q (w 0x4283821f001e 0x4055891a8003 0x41409e400d800e 0x2ac000400f826e) (w 0x4ec5c882368023 0x560d1810f0132 0x24045088533012d 0x5e69c8353031a)) (q (w 0x2ac0008015104e 0x2bfc035401b8002 0x209c4558019004e 0x2ac00080150726) (w 0x5a00ac0010036 0x31ca00bc0010156 0x137c00281351662 0x1c480807300c2))) (q (q (w 0x8c028891e800b 0xab434b87e30f5a 0xd4c00282c50aa2 0x68c087837307fe) (w 0x2ac00b88270b06 0x161b680150002 0x940198d511201 0x1405588ab004e)) (q (w 0x4440340058002 0x2302002c3f3000a 0x1401b800b0156 0x32c00740058002) (w 0xd4c1ce400f8346 0x40078015904e 0x3e403800b1182 0x201c005822f1181)))))))) (q (q (q (q (w 0x844794017800a 0x1ecc4cb8aa3100e 0x68c2a883530d2e 0x2c4608001002e) (w 0x3c48084d3100e 0x4a007c00d000a 0x33cc0108137017e 0x18406581a3027a)) (q (w 0x32c4bd4017800e 0x6e12b80048033 0xa8c3f18079096d 0x14cc1a984db009e) (w 0x30418386050012 0x32c030800b1182 0x2600081a30186 0x14cc00c81290691))) (q (q (w 0x24dc3f18697008a 0x1a8462e87bd032e 0xd4c06580610002 0x32e200cc00b1182) (w 0xab400987e30136 0x121c26d809f0546 0x642b185ab0a66 0x68c004808f0006)) (q (w 0x32c061801b104e 0xdb4007800100c2 0x1c403800b1182 0x2ec68384428007) (w 0x157c32b85270bee 0x2dc25b847f0902 0x68c47980790e6e 0x49c00384cf100e)))) (q (q (w 0x1a8448985630c6a 0xab43d687e31296 0x154416286970546 0x2404269812b06a6) (w 0x4455836d0006 0x14007800d0a0e 0xe403800b1182 0x230400080170029)) (q (w 0x2f5446040078016 0x201c00389010016 0x96c0184009800a 0x134c00488270152) (w 0x230400180071202 0x3400088070016 0x11000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h60 h62 h63 h64 h92 h108 h120 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676382 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3933 u12 12),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z959,Z1770,(R u120 Z2685 120)⟩,⟨⟨(R u14 Z261 14),Z4036,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1128,(R u101 Z1941 101),(R u121 Z2981 121)⟩,⟨⟨(R Z533 u12 12),(R Z4121 u60 60),(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1337 u92 92),(R Z2167 u108 108),Z3568⟩,⟨Z773,Z1582,Z2413,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,Z1812,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z348 u69 69),Z4055,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1180,Z2009,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z557,(R Z4156 u60 60),Z557,Z557⟩,(R Z1393 u123 123),(R Z2299 u61 61),Z3620⟩,⟨Z809,(R (R Z1632 u28 28) u64 64),Z2464,Z3840⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3994,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1039 u92 92),(R Z1865 u108 108),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z440 65),(R Z4076 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1222,(R u120 Z2049 120),Z3333⟩,⟨(R u14 Z619 14),(R u14 Z1503 14),Z2340,Z3684⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),Z2547,Z3884⟩⟩,⟨⟨⟨Z157,Z4017,Z157,Z157⟩,(R u21 Z1077 21),Z1905,(R u57 Z2927 57)⟩,⟨⟨Z489,(R Z4097 u60 60),Z489,Z489⟩,(R u121 Z1268 121),(R u121 Z2096 121),Z3505⟩,⟨Z730,(R (R Z1551 u78 78) u126 126),(R (R Z2381 u78 78) u126 126),Z3756⟩,⟨Z923,Z1737,(R (R Z2619 u52 52) u59 59),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3961,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,Z1775,Z2689⟩,⟨⟨Z289,Z4040,Z289,Z289⟩,(R u21 Z1133 21),(R u37 Z1969 37),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨Z542,Z4128,Z542,Z542⟩,Z1341,(R (R Z2191 u44 44) u59 59),Z3574⟩,⟨Z777,Z1591,Z2426,Z3791⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1014 u28 28) u52 52),Z1817,(R u62 Z2771 62)⟩,⟨⟨Z370,Z4060,Z370,Z370⟩,Z1193,Z2022,Z3309⟩,⟨Z564,(R u21 Z1461 21),(R u101 Z2313 101),Z3641⟩,⟨Z813,Z1642,(R Z2482 u108 108),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1870 u108 108),(R u120 Z2894 120)⟩,⟨⟨(R u65 Z447 65),Z4082,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1226 120),(R u120 Z2054 120),Z3372⟩,⟨(R (R Z665 u69 69) u78 78),Z1511,(R u14 Z2344 14),Z3710⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u52 52) u58 58),Z3897⟩⟩,⟨⟨⟨Z175,Z4021,Z175,Z175⟩,(R u21 Z1082 21),(R u37 Z1909 37),(R u121 Z2932 121)⟩,⟨⟨Z501,Z4105,Z501,Z501⟩,Z1288,(R u121 Z2109 121),Z3512⟩,⟨Z748,Z1558,Z2387,Z3762⟩,⟨Z929,Z1752,(R Z2642 u123 123),(R Z3921 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3965,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,Z1796,Z2693⟩,⟨⟨Z305,Z4044,Z305,Z305⟩,(R u85 Z1157 85),(R u101 Z1985 101),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,(R (R Z1365 u28 28) u59 59),(R Z2196 u59 59),Z3579⟩,⟨Z785,(R Z1605 u127 127),Z2435,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3985,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,(R Z1841 u52 52),(R u120 Z2795 120)⟩,⟨⟨Z402,Z4067,Z402,Z402⟩,Z1213,(R Z2035 u56 56),Z3319⟩,⟨Z602,(R u85 Z1482 85),Z2325,Z3654⟩,⟨Z823,(R Z1653 u92 92),(R Z2486 u108 108),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R u120 Z2904 120)⟩,⟨⟨(R u14 Z465 14),Z4086,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1235,Z2064,Z3456⟩,⟨(R Z670 u69 69),(R u62 Z1515 62),(R u62 (R u14 Z2348 14) 62),Z3716⟩,⟨Z897,Z1724,Z2590,Z3902⟩⟩,⟨⟨⟨Z181,Z4025,Z181,Z181⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨(R Z510 u78 78),Z4109,(R Z510 u78 78),(R Z510 u78 78)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),Z3521⟩,⟨Z760,(R u63 Z1563 63),(R u63 Z2392 63),Z3769⟩,⟨Z936,Z1756,Z2676,(R Z3925 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,Z988,Z1801,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,(R (R Z1389 u92 92) u123 123),(R (R Z2221 u108 108) u123 123),Z3614⟩,⟨(R u14 Z792 14),(R (R Z1628 u28 28) u64 64),(R Z2459 u64 64),Z3830⟩⟩,⟨⟨⟨Z87,Z3990,Z87,Z87⟩,Z1031,Z1845,(R u63 Z2824 63)⟩,⟨⟨(R u1 Z408 1),Z4071,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1218 120),(R u120 Z2045 120),Z3325⟩,⟨(R (R Z615 u92 92) u108 108),(R u85 Z1493 85),(R u14 Z2333 14),Z3663⟩,⟨Z830,(R Z1658 u92 92),Z2511,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),(R u101 Z1896 101),(R u120 Z2909 120)⟩,⟨⟨(R u14 Z477 14),Z4090,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u57 Z1248 57),(R u57 Z2076 57),Z3467⟩,⟨(R u14 Z684 14),(R u62 (R u14 Z1520 14) 62),(R Z2376 u126 126),Z3722⟩,⟨Z906,Z1729,Z2594,Z3906⟩⟩,⟨⟨⟨Z185,Z4029,Z185,Z185⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u121 Z2974 121)⟩,⟨⟨Z529,Z4116,Z529,Z529⟩,(R (R Z1314 u28 28) u58 58),Z2161,Z3557⟩,⟨Z768,(R u63 Z1571 63),(R u63 Z2401 63),Z3778⟩,⟨Z945,Z1761,(R u120 Z2680 120),(R Z3929 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3934 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,Z1771,(R u120 Z2686 120)⟩,⟨⟨(R u14 Z262 14),Z4037,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1129,Z1958,(R u121 Z2982 121)⟩,⟨⟨(R Z534 u12 12),Z4124,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1338 u92 92),Z2168,Z3569⟩,⟨Z774,Z1584,Z2415,Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1010 u28 28),Z1813,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4056,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,Z2011,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z558,(R Z4157 u60 60),Z558,Z558⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3632⟩,⟨Z810,Z1636,Z2465,Z3841⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1040 u92 92),(R Z1866 u108 108),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z441 65),Z4079,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1223 120),(R u120 Z2051 120),Z3337⟩,⟨(R u14 Z621 14),(R u62 Z1504 62),(R u62 Z2341 62),Z3689⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1678 1) 37),Z2548,Z3885⟩⟩,⟨⟨⟨Z160,Z4018,Z160,Z160⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R u57 Z2928 57)⟩,⟨⟨Z495,(R Z4098 u60 60),Z495,Z495⟩,(R u121 Z1271 121),(R u121 Z2100 121),Z3508⟩,⟨Z736,Z1553,Z2382,Z3758⟩,⟨Z924,Z1749,Z2630,(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3962,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,Z1782,(R u120 Z2690 120)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4041,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨Z543,(R Z4130 u60 60),Z543,Z543⟩,Z1353,(R (R Z2193 u44 44) u59 59),Z3575⟩,⟨(R u14 Z779 14),Z1596,(R Z2429 u127 127),Z3792⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1015 u28 28) u52 52),Z1818,(R Z2776 u56 56)⟩,⟨⟨Z372,(R Z4062 u60 60),Z372,Z372⟩,Z1196,Z2026,(R u120 Z3310 120)⟩,⟨Z592,(R Z1470 u61 61),(R u101 Z2316 101),Z3644⟩,⟨Z820,Z1646,(R Z2483 u108 108),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2900 120)⟩,⟨⟨(R u65 Z450 65),Z4083,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1227 120),Z2055,Z3424⟩,⟨(R (R Z666 u69 69) u78 78),(R u14 Z1512 14),(R u62 (R u14 Z2345 14) 62),Z3712⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),Z2583,Z3899⟩⟩,⟨⟨⟨Z176,Z4022,Z176,Z176⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u121 Z2933 121)⟩,⟨⟨Z505,Z4106,Z505,Z505⟩,Z1294,Z2112,Z3515⟩,⟨Z749,Z1559,(R u63 Z2388 63),Z3763⟩,⟨Z930,Z1753,(R Z2644 u123 123),(R Z3922 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3966,(R u65 Z32 65),(R u65 Z32 65)⟩,Z983,Z1797,Z2697⟩,⟨⟨Z308,Z4045,Z308,Z308⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2217 u108 108) u123 123),Z3589⟩,⟨Z786,Z1606,Z2444,Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1022,(R (R Z1842 u44 44) u52 52),(R Z2804 u126 126)⟩,⟨⟨Z403,Z4068,Z403,Z403⟩,(R u120 Z1215 120),Z2042,Z3321⟩,⟨(R Z612 u92 92),(R u85 Z1487 85),Z2329,Z3656⟩,⟨(R Z824 u78 78),(R Z1654 u92 92),(R Z2487 u108 108),Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4003,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1065 85),(R u101 Z1892 101),(R u120 Z2906 120)⟩,⟨⟨(R u14 Z466 14),Z4087,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u57 Z1239 57),(R u57 Z2067 57),Z3458⟩,⟨(R u14 Z675 14),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z2349 14) 62),Z3718⟩,⟨Z898,Z1726,Z2591,Z3903⟩⟩,⟨⟨⟨Z182,Z4026,Z182,Z182⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨Z512,(R Z4111 u60 60),Z512,Z512⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z3524⟩,⟨Z762,Z1565,(R u63 Z2394 63),Z3774⟩,⟨Z941,Z1757,Z2677,(R Z3926 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3970,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,Z1808,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z335,Z4052,Z335,Z335⟩,(R u85 Z1169 85),(R u101 Z1998 101),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z554,(R Z4145 u60 60),Z554,Z554⟩,(R (R Z1390 u92 92) u123 123),(R Z2222 u123 123),Z3615⟩,⟨(R u14 Z793 14),(R (R Z1629 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3833⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,Z1034,Z1847,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z411 1),Z4072,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1219,Z2046,Z3327⟩,⟨(R (R Z616 u92 92) u108 108),Z1496,(R u62 Z2335 62),Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,(R u121 Z2516 121),Z3881⟩⟩,⟨⟨⟨Z139,Z4008,Z139,Z139⟩,(R u85 Z1073 85),(R u101 Z1898 101),(R u120 Z2910 120)⟩,⟨⟨(R u14 Z478 14),Z4092,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u57 Z1251 57),(R u57 Z2080 57),Z3488⟩,⟨(R u14 Z694 14),Z1527,(R (R Z2378 u78 78) u126 126),Z3724⟩,⟨Z920,Z1732,(R (R Z2615 u52 52) u59 59),Z3907⟩⟩,⟨⟨⟨Z187,(R Z4031 u60 60),Z187,Z187⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u121 Z2975 121)⟩,⟨⟨Z530,Z4117,Z530,Z530⟩,Z1332,(R Z2164 u108 108),Z3563⟩,⟨Z769,(R u63 Z1572 63),(R u63 Z2402 63),Z3780⟩,⟨Z946,Z1762,Z2681,(R Z3930 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3935 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,Z1773,Z2687⟩,⟨⟨(R Z270 u5 5),Z4038,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z539,Z4125,Z539,Z539⟩,Z1339,(R Z2169 u108 108),Z3570⟩,⟨Z775,Z1585,Z2417,Z3787⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1011 u28 28) u52 52),Z1814,Z2753⟩,⟨⟨(R Z352 u69 69),Z4057,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1187,Z2016,(R u120 Z3307 120)⟩,⟨Z559,(R u21 Z1452 21),(R u101 Z2310 101),Z3635⟩,⟨Z811,Z1640,Z2469,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3996,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1041 u92 92),(R Z1868 u108 108),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z443 65),Z4080,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1224 120),Z2052,Z3339⟩,⟨(R u14 Z622 14),(R u62 Z1507 62),(R u14 Z2342 14),Z3707⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u52 52) u58 58),Z3886⟩⟩,⟨⟨⟨Z172,Z4019,Z172,Z172⟩,(R u21 Z1079 21),(R u37 Z1907 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z499,Z4103,Z499,Z499⟩,(R u121 Z1274 121),(R u121 Z2102 121),Z3509⟩,⟨Z737,Z1554,Z2383,Z3759⟩,⟨Z926,Z1750,Z2639,(R Z3919 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3963,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,Z1785,(R u120 Z2691 120)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4042,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z544,Z4133,Z544,Z544⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3577⟩,⟨(R u14 Z780 14),(R Z1601 u127 127),(R Z2432 u127 127),Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3983,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1018,Z1822,(R u120 Z2791 120)⟩,⟨⟨Z400,Z4065,Z400,Z400⟩,Z1199,Z2029,Z3317⟩,⟨Z593,(R u85 Z1475 85),(R u101 Z2317 101),Z3652⟩,⟨Z821,Z1647,(R Z2484 u108 108),Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1061 85),(R u101 Z1889 101),(R u120 Z2902 120)⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,(R u120 Z1228 120),(R u120 Z2056 120),Z3427⟩,⟨(R (R Z668 u69 69) u78 78),(R u62 Z1513 62),(R u62 Z2346 62),Z3713⟩,⟨Z894,Z1712,Z2588,Z3900⟩⟩,⟨⟨⟨Z178,Z4023,Z178,Z178⟩,(R u21 Z1086 21),(R u37 Z1912 37),(R u121 Z2934 121)⟩,⟨⟨(R Z506 u78 78),Z4107,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1296,Z2117,Z3517⟩,⟨Z751,(R u63 Z1560 63),Z2389,Z3764⟩,⟨Z932,Z1754,(R u120 Z2674 120),(R Z3923 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3967,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z984,Z1799,Z2700⟩,⟨⟨Z309,(R Z4047 u60 60),Z309,Z309⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z548,(R Z4138 u60 60),Z548,Z548⟩,(R Z1367 u59 59),(R (R Z2219 u108 108) u123 123),Z3591⟩,⟨Z787,Z1609,(R (R Z2456 u44 44) u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,(R (R Z1843 u44 44) u52 52),Z2806⟩,⟨⟨Z404,Z4069,Z404,Z404⟩,Z1216,(R u120 Z2043 120),Z3322⟩,⟨(R Z613 u108 108),(R u85 Z1488 85),Z2330,Z3658⟩,⟨(R Z825 u78 78),(R Z1655 u92 92),Z2488,Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u101 Z1894 101),(R u120 Z2907 120)⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,(R u57 Z1242 57),(R u57 Z2070 57),Z3463⟩,⟨(R u14 Z677 14),(R u62 Z1518 62),Z2356,Z3719⟩,⟨Z899,Z1727,Z2592,Z3904⟩⟩,⟨⟨⟨Z183,Z4027,Z183,Z183⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,(R (R Z1312 u28 28) u58 58),(R Z2142 u58 58),Z3525⟩,⟨Z763,(R u63 Z1566 63),(R u63 Z2398 63),Z3775⟩,⟨Z943,Z1758,(R u120 Z2678 120),(R Z3927 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3971,(R u1 Z41 1),(R u1 Z41 1)⟩,Z990,Z1809,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z343,Z4053,Z343,Z343⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z555,Z4149,Z555,Z555⟩,(R (R Z1391 u92 92) u123 123),Z2276,Z3616⟩,⟨Z797,(R Z1630 u64 64),(R (R Z2461 u44 44) u64 64),Z3835⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1036 u92 92),Z1848,(R u120 Z2838 120)⟩,⟨⟨(R u65 Z434 65),Z4073,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1220,(R u120 Z2047 120),Z3328⟩,⟨(R (R Z617 u92 92) u108 108),Z1500,(R u14 Z2336 14),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),Z2537,Z3882⟩⟩,⟨⟨⟨Z141,(R Z4011 u60 60),Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1901 101),(R u120 Z2911 120)⟩,⟨⟨Z479,Z4093,Z479,Z479⟩,Z1256,(R u57 Z2083 57),Z3491⟩,⟨(R u14 Z697 14),Z1537,(R (R Z2379 u78 78) u126 126),Z3735⟩,⟨Z921,Z1734,(R (R Z2616 u52 52) u59 59),Z3908⟩⟩,⟨⟨⟨Z190,Z4034,Z190,Z190⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u121 Z2976 121)⟩,⟨⟨Z531,Z4118,Z531,Z531⟩,(R Z1335 u92 92),(R Z2165 u108 108),Z3564⟩,⟨Z771,(R u63 Z1573 63),Z2409,Z3782⟩,⟨Z954,Z1763,Z2682,(R Z3931 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3937 u12 12) u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,Z1774,Z2688⟩,⟨⟨Z285,Z4039,Z285,Z285⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z541,Z4126,Z541,Z541⟩,(R Z1340 u92 92),Z2170,Z3572⟩,⟨Z776,Z1587,Z2421,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3978 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1013 u28 28) u52 52),Z1815,(R u62 Z2770 62)⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,Z1190,Z2020,(R u120 Z3308 120)⟩,⟨Z560,(R u21 Z1458 21),(R u101 Z2311 101),Z3639⟩,⟨Z812,Z1641,Z2475,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1044 21),(R Z1869 u108 108),(R u120 Z2893 120)⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,(R u120 Z2053 120),Z3341⟩,⟨Z656,(R u62 (R u14 Z1510 14) 62),(R u62 Z2343 62),Z3708⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u52 52) u58 58),(R Z3895 u12 12)⟩⟩,⟨⟨⟨Z174,Z4020,Z174,Z174⟩,(R u21 Z1080 21),(R u37 Z1908 37),(R u121 Z2931 121)⟩,⟨⟨Z500,Z4104,Z500,Z500⟩,(R u121 Z1277 121),(R u121 Z2106 121),Z3510⟩,⟨Z747,(R u63 Z1557 63),(R u63 Z2385 63),Z3760⟩,⟨Z927,Z1751,(R Z2641 u123 123),(R Z3920 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3964,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,Z1791,(R u120 Z2692 120)⟩,⟨⟨Z300,Z4043,Z300,Z300⟩,(R u85 Z1156 85),Z1983,(R u121 Z3150 121)⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3578⟩,⟨(R u14 Z781 14),(R Z1603 u127 127),(R Z2434 u127 127),Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,(R (R Z1839 u44 44) u52 52),(R u120 Z2792 120)⟩,⟨⟨Z401,Z4066,Z401,Z401⟩,(R Z1206 u56 56),(R Z2034 u56 56),Z3318⟩,⟨Z596,(R u85 Z1481 85),(R u101 Z2320 101),Z3653⟩,⟨Z822,Z1648,Z2485,Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4001,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R u120 Z2903 120)⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,Z1229,(R u120 Z2057 120),Z3454⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1514 14),(R u14 Z2347 14),Z3715⟩,⟨Z896,Z1723,Z2589,Z3901⟩⟩,⟨⟨⟨Z179,Z4024,Z179,Z179⟩,(R u85 Z1103 85),(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨(R Z507 u78 78),Z4108,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1305,(R (R Z2138 u44 44) u58 58),Z3519⟩,⟨Z753,(R u63 Z1562 63),(R u63 Z2390 63),Z3767⟩,⟨Z934,Z1755,Z2675,(R Z3924 u12 12)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3968,Z35,Z35⟩,Z985,Z1800,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z331,Z4050,Z331,Z331⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z550,Z4142,Z550,Z550⟩,Z1378,(R (R Z2220 u108 108) u123 123),Z3596⟩,⟨(R u14 Z791 14),(R Z1627 u28 28),(R (R Z2458 u44 44) u64 64),Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1027,(R (R Z1844 u44 44) u52 52),(R u63 Z2823 63)⟩,⟨⟨Z405,Z4070,Z405,Z405⟩,(R u120 Z1217 120),Z2044,Z3323⟩,⟨(R (R Z614 u92 92) u108 108),(R u85 Z1490 85),(R u62 Z2332 62),Z3661⟩,⟨(R Z827 u78 78),(R Z1657 u92 92),(R u57 Z2490 57),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),(R u101 Z1895 101),(R u120 Z2908 120)⟩,⟨⟨(R u14 Z476 14),Z4089,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u57 Z1245 57),(R u57 Z2074 57),Z3465⟩,⟨(R u14 Z683 14),(R u62 (R u14 Z1519 14) 62),Z2366,Z3721⟩,⟨Z901,Z1728,Z2593,Z3905⟩⟩,⟨⟨⟨Z184,Z4028,Z184,Z184⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z528,Z4115,Z528,Z528⟩,(R Z1313 u58 58),(R (R Z2143 u44 44) u58 58),Z3545⟩,⟨Z767,(R u63 Z1569 63),(R u63 Z2399 63),Z3776⟩,⟨Z944,Z1760,(R u120 Z2679 120),(R Z3928 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3972,(R u1 Z42 1),(R u1 Z42 1)⟩,Z992,Z1811,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z344,Z4054,Z344,Z344⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z556,(R Z4151 u60 60),Z556,Z556⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2278 37),Z3619⟩,⟨Z808,(R (R Z1631 u28 28) u64 64),Z2463,Z3837⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3993,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1037 u92 92),Z1854,(R u120 Z2839 120)⟩,⟨⟨(R u65 Z437 65),Z4074,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1221 120),Z2048,Z3331⟩,⟨Z618,Z1501,(R u62 (R u14 Z2339 14) 62),Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),Z2541,Z3883⟩⟩,⟨⟨⟨Z151,(R Z4012 u60 60),Z151,Z151⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨⟨Z488,Z4094,Z488,Z488⟩,(R u121 Z1265 121),(R u121 Z2093 121),Z3495⟩,⟨Z724,(R (R Z1550 u78 78) u126 126),(R (R Z2380 u78 78) u126 126),Z3739⟩,⟨Z922,Z1735,(R (R Z2618 u52 52) u59 59),Z3909⟩⟩,⟨⟨⟨Z247,Z4035,Z247,Z247⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R u121 Z2980 121)⟩,⟨⟨Z532,Z4119,Z532,Z532⟩,(R Z1336 u92 92),(R Z2166 u108 108),Z3566⟩,⟨Z772,Z1580,Z2412,Z3783⟩,⟨Z956,Z1765,(R u120 Z2684 120),(R Z3932 u12 12)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
