import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2613238 : Store4 := (node (node (node (node (node (lf 57349) (lf 11216124826914795126800) (lf 123709622509781) (lf 9445854496202495295672)) (node (lf 927837190414786694) (lf 136901614297269) (lf 123710025162959) (lf 141304224686305)) (node (lf 2147663880) (lf 56630687883271) (lf 62129454243881) (lf 3195235)) (node (lf 22542605918217) (lf 7584096337) (lf 508966138500743216) (lf 139652339056726))) (node (node (lf 11074084997) (lf 12550840499) (lf 14832853203) (lf 68727664902236)) (node (lf 12013723795) (lf 12550824091) (lf 53332622934096) (lf 3277079)) (node (lf 999903581619568782) (lf 57179973910536) (lf 16712016041) (lf 92368640737296)) (node (lf 483375) (lf 5704933395) (lf 811059) (lf 483375))) (node (node (lf 10134560903) (lf 103916265447573) (lf 6510321749) (lf 9445872513899808129212)) (node (lf 5704425477) (lf 69823216705591) (lf 23757373539) (lf 3326251)) (node (lf 11611218085) (lf 14027432077) (lf 15906480301) (lf 116560312827956)) (node (lf 12684992677) (lf 46734747664404) (lf 1859763) (lf 12684992677))) (node (node (lf 2751602697) (lf 105015777091763) (lf 1135030266232520908) (lf 140204578824383)) (node (lf 47832446984211) (lf 5704884293) (lf 468430992672604198) (lf 3293511)) (node (lf 10846928735012546469894) (lf 4058707078566841466894) (lf 140203907735727) (lf 1835104)) (node (lf 4058562945784431820814) (lf 51682885648454) (lf 16712130743) (lf 4058562945784431820814)))) (node (node (node (lf 1204357) (lf 132503030833321) (lf 123159866687700) (lf 8389615675)) (node (lf 7674638247921714299016) (lf 136351858475188) (lf 15101321423) (lf 1157564758855909600)) (node (lf 119859250946194) (lf 127007486173319) (lf 8121098345) (lf 3178861)) (node (lf 468400752277356552) (lf 101553901350691461298487312) (lf 132507191877809) (lf 139653010145376))) (node (node (lf 13221601413) (lf 12550824083) (lf 14698569883) (lf 141304224768237)) (node (lf 7748434236364146507923) (lf 4094124085) (lf 141302345490649) (lf 3309861)) (node (lf 270353) (lf 1794255) (lf 68727060930637) (lf 123154966773776)) (node (lf 1532079) (lf 14430150867) (lf 2056437) (lf 1532079))) (node (node (lf 13355835527) (lf 9002857885867424759972) (lf 68725718556749) (lf 69827243663455)) (node (lf 5704687637) (lf 1432213954964701238) (lf 15906414757) (lf 3162431)) (node (lf 12148121765) (lf 15906611405) (lf 62129856897103) (lf 138550545711156)) (node (lf 15906349229) (lf 117112149942421) (lf 2040053) (lf 15906349229))) (node (node (lf 92368171745412) (lf 101717107859607) (lf 69825498701915) (lf 9445881521099733975230)) (node (lf 14429642899) (lf 1459212463857246212) (lf 128108608413863) (lf 3244363)) (node (lf 127005338443943) (lf 14966972615) (lf 131407143362735) (lf 2064508)) (node (lf 16040468655) (lf 122610110882003) (lf 16577781975) (lf 16040468655)))) (node (node (node (lf 1409359877) (lf 1466419) (lf 1794139) (lf 16980599003)) (node (lf 1204243) (lf 4228358203) (lf 17114587355) (lf 3195139)) (node (lf 4093911061) (lf 5436399685) (lf 16175145191) (lf 3211631)) (node (lf 6789194545579406164104) (lf 132506252353741) (lf 8892402629997261095088) (lf 136355548954736))) (node (node (lf 7231862348606289805445) (lf 32988906012708) (lf 53332555817045) (lf 139105067180221)) (node (lf 5704425491) (lf 68723570810925) (lf 141302345441441) (lf 3227943)) (node (lf 15100813457) (lf 6241787981) (lf 16980517101) (lf 123156577386536)) (node (lf 4094042157) (lf 14430134419) (lf 2056439) (lf 4094042157))) (node (node (lf 1122313) (lf 9002857885867424645268) (lf 123709890978005) (lf 69827176415294)) (node (lf 98966046916740) (lf 140200551866551) (lf 1099005867595432100) (lf 3309887)) (node (lf 1368103) (lf 5436465223) (lf 69826438291535) (lf 117659958689846)) (node (lf 3288719399) (lf 9003002018649834406084) (lf 16980549845) (lf 3288719399))) (node (node (lf 112711552868493) (lf 105015642742935) (lf 69825364451415) (lf 141304359002361)) (node (lf 14429905047) (lf 116561924366468) (lf 9076870068535266394278) (lf 3178833)) (node (lf 100617059360903) (lf 16040714383) (lf 1144045712428351662) (lf 131955623329876)) (node (lf 16040583343) (lf 119311441649815) (lf 141303956299961) (lf 16040583343)))) (node (node (node (lf 4630683653) (lf 3959873587) (lf 6376087635) (lf 16846119099)) (node (lf 3025491222364862709779) (lf 16845873339) (lf 17114587343) (lf 3293443)) (node (lf 14966595727) (lf 5436383241) (lf 132506789404841) (lf 3342703)) (node (lf 8560118009301034123400) (lf 1080978823360118928) (lf 1007715) (lf 139654620758136))) (node (node (lf 4764803079) (lf 103916265447603) (lf 6241869909) (lf 139104127525053)) (node (lf 172037) (lf 139100905971885) (lf 9445746397716005126304) (lf 3195179)) (node (lf 29139809902597) (lf 7315628109) (lf 139104396091565) (lf 138549740404776)) (node (lf 7315365933) (lf 51132995624981) (lf 2056419) (lf 7315365933))) (node (node (lf 2751537157) (lf 34088551858214) (lf 139103322218709) (lf 141304358953199)) (node (lf 5838659603) (lf 17114325175) (lf 57731273252903) (lf 3227973)) (node (lf 56628540153895) (lf 7449731143) (lf 140203907735783) (lf 138550679928886)) (node (lf 3154436111) (lf 9003002017000365523092) (lf 16443416757) (lf 3154436111))) (node (node (lf 11745239183) (lf 9076626847213796245654) (lf 12913288357382577635406) (lf 141304358969569)) (node (lf 2214780937) (lf 6912925767) (lf 9076870067985174806694) (lf 3293535)) (node (lf 819750800968704134) (lf 62128917192783) (lf 62129722499121) (lf 123159664394326)) (node (lf 62125695688745) (lf 9076798002144061571222) (lf 9445854497302812360888) (lf 62125695688745))))) (node (node (node (node (lf 155655) (lf 97318524493969) (lf 136903762043093) (lf 2056315)) (node (lf 44533509529617) (lf 136901614297257) (lf 140202833862871) (lf 141303956250849)) (node (lf 2147647496) (lf 12027736550504854511622) (lf 8121032807) (lf 3228003)) (node (lf 468400752277372964) (lf 6510223377) (lf 141303419363565) (lf 126458870415456))) (node (node (lf 13221568645) (lf 12148170899) (lf 16846135515) (lf 68727664902204)) (node (lf 14161207443) (lf 16845856923) (lf 53332622934048) (lf 3178789)) (node (lf 999903581619536014) (lf 181425459019852) (lf 136905372803241) (lf 98965710602256)) (node (lf 163831125229612) (lf 6107619411) (lf 679987) (lf 163831125229612))) (node (node (lf 11208302727) (lf 101716973625493) (lf 68725987057741) (lf 9335178535360133824700)) (node (lf 5704687637) (lf 69823216672815) (lf 1892579) (lf 3178801)) (node (lf 99517145063557) (lf 14832738501) (lf 1135039063399170220) (lf 123157382692916)) (node (lf 11611185293) (lf 50583239688212) (lf 1728691) (lf 11611185293))) (node (node (lf 335881) (lf 101717107957927) (lf 1135028616763703500) (lf 140203773386943)) (node (lf 47832446984199) (lf 5167947781) (lf 495453140528185382) (lf 3342663)) (node (lf 10847144907794660253702) (lf 14027448519) (lf 132507191861423) (lf 1884262)) (node (lf 11879702695) (lf 51682885648406) (lf 17114783975) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 132503030833297) (lf 136354006221012) (lf 8523833435)) (node (lf 7674638256168252850316) (lf 136351858475176) (lf 17114603743) (lf 1157563659344281824)) (node (lf 2214813717) (lf 127008023044231) (lf 66528037642281) (lf 3244397)) (node (lf 101716168335525) (lf 132506252353743) (lf 141303419347121) (lf 131956831289446))) (node (node (lf 11074183301) (lf 837769598330101906) (lf 16846119067) (lf 141304224768221)) (node (lf 1220629) (lf 68723570860085) (lf 141302345474265) (lf 3326245)) (node (lf 794657) (lf 14631420108) (lf 68727060930605) (lf 98967321215016)) (node (lf 12483674284) (lf 14698586323) (lf 2007267) (lf 12483674284))) (node (node (lf 11208417415) (lf 9002857885867424759956) (lf 6241820749) (lf 69826438225983)) (node (lf 46732801122309) (lf 1432213954964701230) (lf 1099008067021586628) (lf 3211583)) (node (lf 11611185285) (lf 15906480269) (lf 62129856897071) (lf 139650057355316)) (node (lf 15906218125) (lf 121510599237829) (lf 16712114389) (lf 15906218125))) (node (node (lf 92368641532038) (lf 135802102669479) (lf 53332690001999) (lf 9445881521099197104318)) (node (lf 118209782145171) (lf 14295867589) (lf 127008828350631) (lf 3260747)) (node (lf 100616656707719) (lf 16040714439) (lf 140203773255855) (lf 2080894)) (node (lf 12819226791) (lf 119311441748167) (lf 16577781943) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 3691421747) (lf 6376104027) (lf 16980598971)) (node (lf 1543675923) (lf 4501284810151336230938) (lf 140202699579599) (lf 3227907)) (node (lf 6241394709) (lf 7047012421) (lf 16712016103) (lf 3244399)) (node (lf 8560118009301034123428) (lf 123709085556881) (lf 9445818464107209818288) (lf 138554572243056))) (node (node (lf 1105927) (lf 32988906012692) (lf 68725987057755) (lf 141304224653533)) (node (lf 3556941843) (lf 8389107765) (lf 9445746397716005191888) (lf 3309863)) (node (lf 15033704592) (lf 7315529805) (lf 16175177933) (lf 126455112319016)) (node (lf 7315267629) (lf 14698569875) (lf 2023651) (lf 7315267629))) (node (node (lf 2751537159) (lf 1499191) (lf 139103322218715) (lf 69826371108926)) (node (lf 116558232961156) (lf 17114325179) (lf 1099008066618687652) (lf 3326271)) (node (lf 30239724216359) (lf 6376005711) (lf 69826438291503) (lf 123157516910646)) (node (lf 4228259887) (lf 8117540287063797563540) (lf 16980549813) (lf 4228259887))) (node (node (lf 112161729912964) (lf 7010591510958326464662) (lf 69825364418639) (lf 141304359002353)) (node (lf 118209782145159) (lf 1630279) (lf 8781695141208057757862) (lf 3162451)) (node (lf 127005875364007) (lf 1712209) (lf 1974385) (lf 136353669906516)) (node (lf 16040452239) (lf 118211661586583) (lf 141303956283609) (lf 16040452239)))) (node (node (node (lf 4630814725) (lf 3691405331) (lf 8255168603) (lf 1144052860663316666)) (node (lf 10134659219) (lf 12819325107) (lf 1843297) (lf 3326211)) (node (lf 855771900466610318) (lf 57179973926980) (lf 136904835915945) (lf 3252619)) (node (lf 8560118009301034107016) (lf 1728595) (lf 1007699) (lf 139654889193596))) (node (node (lf 2617434119) (lf 101716973740197) (lf 8389369947) (lf 9445872513900345131228)) (node (lf 434197) (lf 103916332548268) (lf 9445746397715736690848) (lf 3244331)) (node (lf 1315075283132653572) (lf 14027432133) (lf 132507057627309) (lf 139649252048936)) (node (lf 11879686309) (lf 51132995510293) (lf 2056403) (lf 11879686309))) (node (node (lf 73733) (lf 34088551858198) (lf 139103322218701) (lf 141304358887647)) (node (lf 3691175943) (lf 17114325167) (lf 61029808136231) (lf 3293509)) (node (lf 56627600613383) (lf 5302181903) (lf 132507192058063) (lf 139650191573046)) (node (lf 7449468967) (lf 9003002018649834291348) (lf 17114800375) (lf 7449468967))) (node (node (lf 13892722831) (lf 9076653869361651826838) (lf 123710025195735) (lf 141304358904033)) (node (lf 2214764553) (lf 5839052807) (lf 1908841) (lf 3318163)) (node (lf 1035923583082487942) (lf 6510223437) (lf 508967238281003088) (lf 126458199326806)) (node (lf 62125695672361) (lf 9076770979996205891734) (lf 9445854497302812229816) (lf 62125695672361))))) (node (node (node (node (lf 141838207991812) (lf 132503030849705) (lf 136904298930391) (lf 8523849851)) (node (lf 6493974569610265067656) (lf 136901614280873) (lf 15101321431) (lf 1157564759124410608)) (node (lf 12550627475) (lf 127008023109831) (lf 66527500754985) (lf 3309923)) (node (lf 468396903785332744) (lf 7583965201) (lf 132507192107217) (lf 131956428636256))) (node (node (lf 10000375941) (lf 12550856883) (lf 14967070931) (lf 68727664771132)) (node (lf 12013756563) (lf 9224227824150620029082) (lf 53332622835744) (lf 3195173)) (node (lf 999903581216882830) (lf 1695949) (lf 1117024664621465768) (lf 1179664)) (node (lf 1433773) (lf 5839151123) (lf 67076786634802) (lf 1433773))) (node (node (lf 13355786375) (lf 103915996881045) (lf 6510321741) (lf 9445872510601273245884)) (node (lf 3556941829) (lf 1432179320012849198) (lf 15906709701) (lf 3244337)) (node (lf 12148088997) (lf 15906480325) (lf 1957999) (lf 126455917625396)) (node (lf 15906218149) (lf 119311307530437) (lf 9224480056518695862450) (lf 15906218149))) (node (node (lf 92918464454791) (lf 105015777091751) (lf 1826911) (lf 9445881521099734106334)) (node (lf 10256777044238822162438) (lf 5704818693) (lf 131407277777095) (lf 3162443)) (node (lf 10847144912193109417990) (lf 14966989007) (lf 140203773452495) (lf 1966192)) (node (lf 12819243183) (lf 47834259308566) (lf 17114783959) (lf 12819243183)))) (node (node (node (lf 9798992004) (lf 132503030800529) (lf 136354476007638) (lf 8523833403)) (node (lf 7674638256168252850312) (lf 136351858458792) (lf 140202699612375) (lf 3162371)) (node (lf 6241394715) (lf 117661570228358) (lf 7584161833) (lf 3309933)) (node (lf 101716705222823) (lf 123709085573265) (lf 9445818464107210014928) (lf 138553901154406))) (node (node (lf 13221666949) (lf 1482805) (lf 9224371956933029675162) (lf 141304224768189)) (node (lf 172051) (lf 8389107771) (lf 141302345474209) (lf 3162407)) (node (lf 6509830161) (lf 1679437) (lf 1639371844329504812) (lf 1376296)) (node (lf 1417261) (lf 14295916691) (lf 2007251) (lf 1417261))) (node (node (lf 13355901063) (lf 9002839869819446395028) (lf 8389369941) (lf 69827176546398)) (node (lf 117110136283283) (lf 1432213954964668462) (lf 1099008067021586596) (lf 3244351)) (node (lf 12148056197) (lf 8707854109071898083468) (lf 69826572574799) (lf 1490998)) (node (lf 8707709976289488437388) (lf 119311307415701) (lf 16712114357) (lf 8707709976289488437388))) (node (node (lf 92368641532036) (lf 105015642841255) (lf 69825498701911) (lf 9445881518900173848766)) (node (lf 12282159239) (lf 13758931077) (lf 131407143297191) (lf 3293515)) (node (lf 127005875314855) (lf 13893165199) (lf 1080995317645164718) (lf 123159530176596)) (node (lf 11745419407) (lf 119311441748119) (lf 16577650871) (lf 11745419407)))) (node (node (node (lf 4630585349) (lf 3959857203) (lf 6241869907) (lf 17114816731)) (node (lf 5570207763) (lf 12819341499) (lf 14967038159) (lf 3252619)) (node (lf 6241624097) (lf 4765294601) (lf 15638257833) (lf 3260783)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 9445818464106941382832) (lf 139654083887216))) (node (node (lf 1543577607) (lf 29140413874196) (lf 6510321755) (lf 141304224653501)) (node (lf 5704425491) (lf 8389107757) (lf 8302034753247350751392) (lf 3326247)) (node (lf 1351717) (lf 6241755205) (lf 16175177901) (lf 131952670539816)) (node (lf 4094009381) (lf 981902380739747986) (lf 2023635) (lf 4094009381))) (node (node (lf 73735) (lf 30239992635415) (lf 139103053766869) (lf 141304358985967)) (node (lf 1237015) (lf 12819292335) (lf 1099008067021340836) (lf 3350935)) (node (lf 56628003282983) (lf 7449747535) (lf 13503521126143398363182) (lf 126456051843126)) (node (lf 7449485359) (lf 9003002018649834406036) (lf 2007253) (lf 7449485359))) (node (node (lf 9731956871) (lf 9076653869361651925158) (lf 12913153249393756520526) (lf 141304359002337)) (node (lf 2214780949) (lf 5839118407) (lf 9076843046387410583718) (lf 3277139)) (node (lf 127005338427527) (lf 6510223439) (lf 62129856946257) (lf 138552693194836)) (node (lf 8781505959783715618958) (lf 9076798002144061571270) (lf 141303956054201) (lf 8781505959783715618958)))) (node (node (node (lf 9463472261) (lf 11289668611578937106450) (lf 4501428942933745877018) (lf 2072701)) (node (lf 12013707411) (lf 12819325083) (lf 53332690051105) (lf 3350935)) (node (lf 999887088542466190) (lf 57179302821896) (lf 16712081641) (lf 3187075)) (node (lf 385069) (lf 5839167571) (lf 1007667) (lf 385069))) (node (node (lf 4764917767) (lf 101716973740181) (lf 53332555767885) (lf 9445872513900345131196)) (node (lf 696341) (lf 138551150198956) (lf 9445746396616225063072) (lf 3260715)) (node (lf 1315079681447600132) (lf 14832771277) (lf 16980484301) (lf 100067638165556)) (node (lf 12685025453) (lf 50583239802948) (lf 2056371) (lf 12685025453))) (node (node (lf 2751602697) (lf 30239925518358) (lf 139103053717709) (lf 141304358887615)) (node (lf 5838659591) (lf 1144019321196298414) (lf 495453140528414790) (lf 3342661)) (node (lf 56628540203047) (lf 7449862223) (lf 132507192058031) (lf 1736788)) (node (lf 4228243471) (lf 1761367) (lf 16712130791) (lf 4228243471))) (node (node (lf 11745222791) (lf 9076653868811560468630) (lf 140202833862875) (lf 141304224751857)) (node (lf 2147663892) (lf 6912794631) (lf 66528037642343) (lf 3342687)) (node (lf 1035927981531652230) (lf 7583965261) (lf 508967238281003056) (lf 131955757547606)) (node (lf 62125695639569) (lf 9076798002144061472918) (lf 9187586568371679461560) (lf 62125695639569))))) (node (node (node (node (lf 1106053) (lf 132503030849681) (lf 136904298930389) (lf 8389615707)) (node (lf 7674566190327676371080) (lf 101717040857256) (lf 140202833862863) (lf 1157564759124345056)) (node (lf 14698373275) (lf 118211393151111) (lf 7047274537) (lf 3342691)) (node (lf 468400752277372936) (lf 62128917192721) (lf 132507192107185) (lf 138553498501216))) (node (node (lf 11074117765) (lf 12282388627) (lf 16846151899) (lf 68726725247036)) (node (lf 14161240211) (lf 1548349) (lf 53332488618016) (lf 3227941)) (node (lf 1318945) (lf 1794253) (lf 1941613) (lf 117657408552976)) (node (lf 1532077) (lf 12470404365078758055954) (lf 2023669) (lf 1532077))) (node (node (lf 11208351879) (lf 6936804533563976614036) (lf 8389402717) (lf 2089087)) (node (lf 5704425477) (lf 11732696719070832541742) (lf 15906709669) (lf 3309875)) (node (lf 11342749829) (lf 13758931085) (lf 69826572574823) (lf 131953475846196)) (node (lf 12684992653) (lf 121510330785989) (lf 16980582645) (lf 12684992653))) (node (node (lf 92918464454789) (lf 105015777091735) (lf 53332690034775) (lf 9445881521099734106302)) (node (lf 12282159251) (lf 46734412128261) (lf 131407277777063) (lf 3195211)) (node (lf 100617059377319) (lf 16040730831) (lf 140203773452463) (lf 2031736)) (node (lf 11879702671) (lf 51682885550102) (lf 17114783927) (lf 11879702671)))) (node (node (node (lf 1089541) (lf 1080961229026328744) (lf 136354476007636) (lf 17114833147)) (node (lf 7674638256168252833928) (lf 1531963) (lf 14967070935) (lf 3187075)) (node (lf 6241624091) (lf 126457663250566) (lf 8121032745) (lf 3342701)) (node (lf 128105521160359) (lf 132505178595473) (lf 9445818464107210014896) (lf 139653412798566))) (node (node (lf 13221798021) (lf 33538661720085) (lf 1810525) (lf 139105067180253)) (node (lf 3556941843) (lf 4094074925) (lf 141302345441489) (lf 3211559)) (node (lf 6509830161) (lf 5436448837) (lf 1639378441399271468) (lf 116559507521576)) (node (lf 3288703013) (lf 14698602707) (lf 2007219) (lf 3288703013))) (node (node (lf 13356032135) (lf 9002857884217955877012) (lf 8389369933) (lf 69827176546366)) (node (lf 117110136283269) (lf 12819325111) (lf 1062977070576468132) (lf 3277119)) (node (lf 810742502202318980) (lf 1695823) (lf 69826572574767) (lf 116560447045686)) (node (lf 1433647) (lf 121510330671253) (lf 2072821) (lf 1433647))) (node (node (lf 95117487743109) (lf 100617327796375) (lf 69825498701903) (lf 9408965512754617893054)) (node (lf 14429642887) (lf 14295801989) (lf 9076870068535266394310) (lf 3342667)) (node (lf 127004935774343) (lf 16040845519) (lf 1144046262788145326) (lf 126458065109076)) (node (lf 16040452263) (lf 122610110881991) (lf 2039929) (lf 16040452263)))) (node (node (node (lf 2483200005) (lf 3557187603) (lf 8255152219) (lf 17114816699)) (node (lf 3422740499) (lf 12685107355) (lf 17114587351) (lf 3260675)) (node (lf 10805764239) (lf 5436399625) (lf 136905372803303) (lf 3285391)) (node (lf 8560118005452542083208) (lf 1080987069898670284) (lf 9445818463007429755056) (lf 138555109113976))) (node (node (lf 2617319431) (lf 32988905898004) (lf 68725718605909) (lf 141304224522429)) (node (lf 46732801122323) (lf 139100906021045) (lf 9445746397716005191840) (lf 3162411)) (node (lf 29140078370853) (lf 7315497029) (lf 139104396091597) (lf 136350717116456)) (node (lf 7315234853) (lf 1744981) (lf 2023603) (lf 7315234853))) (node (node (lf 2751537159) (lf 34638307581975) (lf 123709890928845) (lf 141304358985951)) (node (lf 3691175955) (lf 140200551833775) (lf 1892455) (lf 3178821)) (node (lf 30239321546759) (lf 6375989319) (lf 13503584177088541343790) (lf 131953610063926)) (node (lf 4228243495) (lf 9002984002601856041108) (lf 2007221) (lf 4228243495))) (node (node (lf 113809185431687) (lf 9076653869361651925142) (lf 12913288357932669026382) (lf 141304358969585)) (node (lf 1543675913) (lf 6912860231) (lf 9076870068535266164902) (lf 3211615)) (node (lf 127005875298439) (lf 7583965263) (lf 62129856946225) (lf 139652204838996)) (node (lf 1450033) (lf 8191327264458147414166) (lf 9445854497302812360920) (lf 1450033)))) (node (node (node (lf 10000343173) (lf 12282405043) (lf 14967087323) (lf 68726792364093)) (node (lf 14161191059) (lf 16845889723) (lf 53332689952801) (lf 3227927)) (node (lf 999903581619568790) (lf 57179973926920) (lf 16175145129) (lf 3219847)) (node (lf 483373) (lf 6107603027) (lf 811091) (lf 483373))) (node (node (lf 4765048839) (lf 103916265447589) (lf 68725987057749) (lf 9445872513900345000124)) (node (lf 3556941829) (lf 1564735) (lf 1859683) (lf 3309867)) (node (lf 99517413531813) (lf 15906513101) (lf 16980484269) (lf 1474612)) (node (lf 15906250925) (lf 50583239802900) (lf 1859795) (lf 15906250925))) (node (node (lf 139273) (lf 34088551759894) (lf 1008927827197329612) (lf 140204578824415)) (node (lf 5838921751) (lf 1613893) (lf 495453140528414758) (lf 3162439)) (node (lf 56628540137479) (lf 7449731087) (lf 140203907735759) (lf 1753174)) (node (lf 7449600047) (lf 52232641372183) (lf 16712130775) (lf 7449600047))) (node (node (lf 13892968591) (lf 101717107974313) (lf 15101321435) (lf 141304224751841)) (node (lf 1476558856) (lf 56630687948871) (lf 7584161895) (lf 3162467)) (node (lf 1384489) (lf 62128917192781) (lf 508967238012370992) (lf 138552827412566)) (node (lf 11215841098488869093392) (lf 9076798001593970114710) (lf 9445854497302006923448) (lf 11215841098488869093392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ea3cec2f907c1 0x942139c2730b6e 0x9da123c2470b5e 0x1814328427b843e) (w 0x1e861ce83e28f3f 0x1e8e310859b0779 0x19023d2c59b0ca1 0x8ca320c6450b52)) (q (w 0x1e9e10986458186 0x1ea62f2849307e9 0x13523d5c2f907cd 0x962267c4cf0b56) (w 0x4ec0d182c302a6 0x1a3c34a86a30d76 0x1356002868d0d26 0x1eb62db85c109e1))) (q (q (w 0x93a3d7c0df01f9 0x1ec62e183c9028a 0xcac03980770111 0x16d42dd866480ef) (w 0x1ed62ce825a8f67 0xf4a3dbc5a307c5 0xf521e9c3db0b5a 0xf6e2e8863b0b76)) (q (w 0x18ea3dcc21304b5 0x1ef62e887bb8c1e 0xfe23dfc39d077d 0x16d41fe47c18bca) (w 0x89408443f787ee 0x9940be43fd844e 0x19c43dd47c383d6 0x19fc3b047bb8b8e)))) (q (q (q (w 0x18ea3e3c7690f8b 0x19c43b447c98b62 0x169c2ff47cb8ed6 0x14c43de45ff8c02) (w 0x1d743b4876b0eca 0x1f3638f86e68c03 0x17da3e7c60f0c7d 0x172c2fb47d18b8e)) (q (w 0x183c15c863e8fa7 0xb6c0d547d58cea 0x1f6633885f68faf 0x9ca3edc4fd0afd) (w 0xb6413b47dd85b2 0x1dac3a687df8bce 0x1f8e2e385fa8fc3 0x19323f2c48507f1))) (q (q (w 0x1fa61f087e78b36 0x6aa3f5c60f0c79 0x76412c47ed827e 0x84c11a41d983ba) (w 0x10bc293864283bb 0x1fc629886408fdf 0xc8c35f86fb0dd9 0x177c2fd47f38346)) (q (w 0x1fde2f085fa8feb 0x1fa23fcc0cd0019 0x9da1adc35b06be 0x1a74360435f857e) (w 0x179c13b46c18346 0x1a7e38d869e8fd3 0x13da3fdc5af04f1 0x6aa3fec16d0bd6))))) (q (q (q (q (w 0x19c42fc42d185a2 0xa142fc47ff8bb6 0x200e1ce83c09003 0x1632402c60b0ca1) (w 0x170c13c48078a62 0x184421648098b6a 0x203622d84b29017 0x68a407c5a30781)) (q (w 0x176c2fd46bf8d7e 0x107c1a1832a9023 0x20562d7863a9027 0x205e29c82090b2d) (w 0x3240cc5ed04f1 0xacc312481b85de 0x1fe240fc447103b 0x108c2e247f9819e))) (q (q (w 0x208e29384cc9043 0xf52412c2ef07ad 0x186a409c3d71026 0x195e0d484270cae) (w 0x3a400680cf1049 0x181431248258752 0xcec19f84ca904f 0x14cc2c84829872e)) (q (w 0xbac1e8482b86e6 0x17242fe482d8656 0x20c61098230905f 0x1712419c3450a85) (w 0x167431248358c32 0x20e62d18232906f 0x129241dc46d07c1 0x20fe236883d8702)))) (q (q (q (w 0x1c42420c263050d 0x210e2aa83230f9a 0x1992422c21304b1 0x1c6c34948478c1e) (w 0x212e00286bb1093 0x1b9434786d705d1 0x7142a1484d8646 0x66a427c4cb09a2)) (q (w 0x21462a181bf038a 0x134431a83cd04a1 0x6aa429c145099a 0x1ba242ac2b70572) (w 0x212619180051092 0x171413b829f0c35 0xa8c30d4857844e 0x216e15f825890b3))) (q (q (w 0x93242ec447094d 0x54412e47ed8fda 0x2186177884e90bf 0x132a431c21f0499) (w 0xe7441d48658a4e 0x21a616f83bc90cf 0x6aa435c1bf0999 0x14f4266486d8442)) (q (w 0x8a430985c490df 0x50400681ab10e3 0x14f426584cd05da 0x21d60a284cc90e7) (w 0x48c08e829d05b9 0xa7634e869a823b 0x20ca16ec2230151 0x66c26881bf0b16)))))) (q (q (q (q (q (w 0x1a6e1428145099a 0x188234ec0ab0785 0x180c31048339046 0x188243cc5c510ef) (w 0x7040d5487b8a4e 0x9ec126824b059e 0x8942e2487d843e 0x210611d884090ff)) (q (w 0x1882440c2250355 0x4d426848838c0a 0x221e2cf83c0910b 0xefa444c6110b89) (w 0x2236220888b8192 0xcaa447c2df09a1 0xa1439f48918a7a 0x17742e485f91127))) (q (q (w 0x13c0f5817909d2 0xe7412c8750912b 0xafc21f83bf0b46 0x17242fb48978186) (w 0x225444b83ef1133 0x225627481510bba 0xefc06185a30469 0x17dc1f78408912f)) (q (w 0x225444dc6670b52 0x13b4274849b0bba 0xe042534895876e 0x227e21f8832913b) (w 0x163c1b1853b0655 0x62c44f453b8b2a 0x180c0f585f902f2 0x2254332866d0b52)))) (q (q (q (w 0x13b4274804f0bba 0x226c336489589d6 0x226e1db849b04ca 0x227e2ca81bf0b19) (w 0x226c450c5c90bf1 0x13b427485dd112a 0xfbc2d485f6912b 0x17da44dc66d0cce)) (q (w 0x1d74451c5cb0806 0x1cfa453c75f114b 0x9940bc8285103e 0x1994336860303d6) (w 0xf74027830d06d2 0x97a453c5f9114e 0x11941f348a982a2 0x13a427688a69157))) (q (q (w 0x21143a748a78bba 0x199c3a082bf05b2 0x229c2d485cd0b96 0x1d062ee84ed02a2) (w 0x1994453c3690619 0x229e453866c915b 0x17e42ff85cb0811 0x1d0644a8740915f)) (q (w 0xc7a44ac6170355 0x22c6031850d0702 0x37c1f348b385e6 0x22de109825c916b) (w 0x11b445a48b981be 0x1d9245ec7571177 0x22fe18683630b2a 0x22fe45f88b30e59))))) (q (q (q (q (w 0x2306027817903c6 0xf841cd88590b89 0xc341948369024a 0xc341b6861d05e6) (w 0x2304132826904c6 0x1d7c275804f08da 0x216627484ed0bba 0x61a461c0bb0205)) (q (w 0x21643b548c58a1a 0x22d645a874c90b3 0x22e43a548c788da 0xa1445cc8c70eb6) (w 0xbcc3af885902da 0x13a42ee88a502a2 0x40242cc7410b92 0x177445048a581aa))) (q (q (w 0x200242cc85909d2 0x181441948018b9a 0x1dac274843f09d6 0x13a42ee85f90316) (w 0x1a543498004918f 0x1a562e488c68d27 0x231e09a85c91065 0x1daa464c5c90995)) (q (w 0x10fc44b48cb8e82 0x13a446388590186 0x181442c843f09d6 0x10ac05448c79196) (w 0x5342e2800d0c36 0x232e0d4823b0486 0x17e430e8179050e 0xb7c1e148cd8b92)))) (q (q (q (w 0x186a468c4d1119f 0x53c19388d3834e 0x98c14082f10b8a 0x133426588cd005e) (w 0x187430286210a4e 0x149c16f87a2919b 0x232c46ac4cd09a2 0x23343a5828102f2)) (q (w 0xfc421f83b70c3a 0x17742fb840907d6 0x231c1db84eb0936 0x13a43a088590d2a) (w 0x177445085c9009e 0x37c1f2469589d2 0x20d242cc39d0e83 0xcdc3104835875e))) (q (q (w 0x232e384852c918f 0x233619186e50d1e 0x22060b9888104ed 0x215a46bc87b1191) (w 0xbc00682f1064e 0x92242bc8c9099a 0x88c00648d9843e 0x23760b481aa91b7)) (q (w 0xfc41f585c910ad 0x193a42bc5c90bfa 0x30c0ee48df857e 0x10fc30288d691c3) (w 0x1cfc06183c291af 0x235e46b82df087e 0x235a425c84b0345 0xc7a46bc4eb09d2))))))) (q (q (q (q (q (q (w 0xd1417848e380c6 0x1334268802311cb 0x1a6e2e681450d36 0x6a40bc828110ad) (w 0x88c19385c50c36 0xbc00682f10762 0x172402788c9099a 0x218e140886290af)) (q (w 0x21ee302843f10f5 0x21ec266814510ad 0x13a42ee864711ae 0x172430e83b709d6) (w 0xe0409784a690f7 0x78c04487650e4a 0x185c33b81ab03da 0xcec1a385c510ae))) (q (q (w 0xbc403483b10446 0xbc0a28149001a 0x172402788c9099a 0xec4111887890af) (w 0x1724027814d001a 0x19dc3b548798a4e 0x218c0bc81a50a86 0x13441a282f1005a)) (q (w 0x13c42b869b10f2 0x225a34dc5c90c3a 0x4d444748578186 0x1cfc06188570786) (w 0x8ca43cc5c9087e 0x1a6c43c488f8426 0x13ac27485dd10f6 0x1a6e34a843f076e)))) (q (q (q (w 0x68a43cc3810635 0x168412c46bb8d76 0xefc2cd862090f7 0x235e031831c912f) (w 0xc8a473c1270205 0x50c46d46e98dd2 0x1fb2128c2510496 0x18923f6c5bd0532)) (q (w 0x23a61de88db8b36 0x6ac475c5410999 0x185430b818b0656 0x7ac132866502f2) (w 0x17dc2fc889b07de 0x21c2476c5c9009e 0x50400681ab0762 0x7040a74871828e))) (q (q (w 0xbc41a18641047e 0x2102477c8c9005e 0xedc47748418316 0x21042e2418b8316) (w 0x62c29e832b0c22 0x17dc1f585c70bf2 0xc1427584e90bba 0x22c43b2418b8b8e)) (q (w 0x203c11a43eb8e5a 0x23be015824a9083 0x23c622080bd0785 0x19f41f5c2f307d5) (w 0x92a0c5c18b11e7 0x171c43848f58382 0x5a4275804f0bba 0x30c11a418b8316))))) (q (q (q (q (w 0x296052822a90e3 0x13a405e844111a1 0x62e0c585c709d6 0x18c09580bd0205) (w 0x23de14088d891a3 0x1c8247cc53f0c85 0x9ea390c06300be 0x14fc26648fb8502)) (q (w 0x23fe16f83c091fb 0x12480c59d0ca1 0x1da2346c68f0d1a 0xefa0c5c69b0316) (w 0x1d043ac468f8882 0x17f234dc39d05e6 0x126c2ee82810812 0x1a6c0c583b709d2))) (q (q (w 0x1efa34dc18b0efe 0x1d24481c0c30882 0x1a6e0c5877f0d36 0x128a482c4410945) (w 0x172434d49078256 0x242606a83e68d37 0xefa485c0c30f7d 0xe7421f890d817a)) (q (w 0x1a6e34d818b0ebe 0xb12487c0db0201 0x219c3e549118d96 0x62c30e82f30ebe) (w 0xe741f248678d36 0x245630786669227 0x171c43384090bed 0x62c27485dd0d36)))) (q (q (q (w 0x23020c5c49b076e 0x5cc34dc75d0806 0x17dc0c584ed02d2 0x219e2e384e90bba) (w 0x40a460c0bf0205 0xf7445f491780b6 0x22fe27684e9009e 0x201c10781bb11f9)) (q (w 0x13c1ee830d06c6 0x171c274886709d6 0x22e2403c8bf09da 0xbcc1868369108e) (w 0x201c0b6828507ba 0x17e4276804f02a2 0x201e2e384e90bba 0x1d7a433c18b0eb9))) (q (q (w 0x17dc40388670806 0x201e2e384e90bba 0xf5245cc46d0ebd 0xcaa45fc0ab085e) (w 0xf541a1891988aa 0x117448c491b87ae 0x3401683d1123b 0xea41fc891b0136)) (q (w 0x13c2ee83050806 0x119445c891b8b8e 0x5b447988069173 0x123c439832a91e7) (w 0x1d7c18283a91236 0x13ac274804f0bba 0xa1c45a81690b8e 0x13a42ee82f30bfa)))))) (q (q (q (q (q (w 0x23cc43388b90b8e 0x1d3445d875e90e7 0xbcc47988730806 0x201c30e87cb10ce) (w 0xa1442a825090e7 0x241a45ac5c702d2 0x22cc3b248b9885e 0x1cb2403c8070cfa)) (q (w 0x21cc3fc8807116a 0x32403c04f10ce 0x170c11183d90046 0x4fc0de824d0336) (w 0x32433c7f904a2 0x17140a18873875a 0x219c43687f9049a 0xc34192832908c2))) (q (q (w 0x9442fe87ed0806 0x13a42ee8169050a 0x13c3fc85cd09d6 0x1fb60a6800c84a3) (w 0x972433c5c5075a 0x1342459c3e50b46 0x201c15e48b585de 0x22ca479c1a9034a)) (q (w 0x20941fc491b81be 0xc1420183a91026 0x13c3fc85cd0bba 0x13a42fa869a9027) (w 0x3234dc18b09da 0xeb41278825805e 0x1fe41ea83d30b86 0x88c41283d8923f)))) (q (q (q (w 0x1a6c12582470b86 0x13c3fc85cd123e 0x5cc24d880704a2 0x126c403846111e6) (w 0x204c1868329064a 0xa64433469b809e 0x218c12581c10356 0x1a6c0bc8281043e)) (q (w 0x126c2ee87f904a2 0x173440384eb009e 0x72414c82bc84a3 0x62c128875c8d37) (w 0x94616c866e8317 0x972409c8370465 0xacc119486381aa 0x201c3b488678176))) (q (q (w 0x219a479c74d0426 0xbcc484491f8426 0x207e302881e9213 0x19dc1f549218ed6) (w 0x4ce044813287d7 0x23cc0b683eb1241 0x18c09588c287d7 0x201c1f587689187)) (q (w 0x23ce17783d287d7 0x24861d682270b89 0x62e0c583eb0e7d 0x1cb21f5c2d30cdd) (w 0x24963a6892382da 0x201c0c586950ed1 0x1a56451830c8317 0xfe2403c8850309))))) (q (q (q (q (w 0xa842e249278752 0xac431142a38546 0x1f3437b49298a56 0x11e623c87cd8646) (w 0x2021f5c61707d5 0x534126408183da 0x6940d482bc9257 0x24be2938626925b)) (q (w 0x24c63a9891b0ef1 0x1d3244dc89b114d 0x101c3af875d10b2 0x16a42fb82f31262) (w 0x13a40c588ad02a2 0x229e02784ed0bba 0x1774453830511d9 0x13ae27684eb09d2))) (q (q (w 0x177427582651135 0x228427684e9009e 0x17e2275c4e90bba 0x8da44dc5cd0502) (w 0x13ac3b548a7826a 0x22b603188c489d7 0x1332462c0c31005 0xb7c1e948ed868a)) (q (w 0x24ce1c285809263 0x1d8249ac063030d 0x13ac3b589378cf2 0xea41eb44eb8316) (w 0xacc22686249273 0x24f622687be9277 0x100c2fe493f8192 0xc1420449418b96)))) (q (q (q (w 0xf942cf84dc9287 0x24f605e893c928b 0xefa3fac4050fe9 0x151c3264947889a) (w 0x172c20385fa9293 0x145c34185f89297 0x130c27a494d8bba 0x6aa4a7c5dd0a26)) (q (w 0x12041fa49518ace 0x87c47788f692a7 0xebc23d83f491df 0x3ac1d883fa92ab) (w 0x144c2fc49578bda 0x256e245866892b3 0x251a4aec0d50fc1 0x17744ac495f817a))) (q (q (w 0x134027827892b3 0x258e23184b292c3 0x1fca4b2c36b0add 0x13824b3c5510aa6) (w 0x130c27849698b3e 0x25b60ac84e292d7 0x13e24b7c6050c99 0x144c417497185e6)) (q (w 0xe1419049738bba 0x13d24bbc06112eb 0x9d24bcc15105e6 0x25a41f2497b82e6) (w 0x249e200892692fb 0x7ac138804b02f1 0x2606298863c92ff 0x25ba4c1c04509e9)))))))) (q (q (q (q (q (q (q (w 0x13e429249858a8e 0x262601184d0930f 0x262e2d585c10491 0x9324c6c2df0641) (w 0x124c7c5ab0b82 0x120c1fb429d853a 0x14442f484f49323 0x18419049938986)) (q (w 0x24ae2eb892a932b 0xb424cbc2f907c9 0x7bc13a42d185ae 0x183c16b86671333) (w 0x7ac13c499b8bce 0x9ea4cec21f04f6 0x23d4126499f8bd6 0x26862a3857c91eb))) (q (q (w 0x83a4d1c2990b89 0x267443e49a58376 0x87c4cd885490fb 0x269e28e85f89337) (w 0x26a6005800701a5 0xf524d5c04b04e9 0x3244a349ad88b2 0x26c626184ee935f)) (q (w 0x26ce39281fd0ec9 0x193a4dac4c50c75 0x158444a49b78c0a 0x1f5c4dcc66d0cd2) (w 0x26ee2f1855907d6 0x18ec4dec5b909a5 0x6ac1698668937f 0x16c433649c1912a)))) (q (q (q (w 0x11c040466b8cd6 0x19b62e688f68103 0x228a47bc5e111f5 0xa8405248a38bbe) (w 0xa862f0889a814b 0x1a6a44dc5df1281 0x174c3ea469b8c62 0x21be2e7886e8fab)) (q (w 0x23ba47dc5cf11f9 0x175445a48ef8502 0x23f62e789be916b 0x2572440c5eb1101) (w 0x11cc1ad494181be 0x21862ea886086b7 0x1234cc6990009 0x1a5c00246918d22))) (q (q (w 0x1a5e35b81a2800b 0x68a35bc6b90345 0x1b1c10e41a38d7a 0x1ae63728322843b) (w 0xc8a35ec6e70645 0x1bb419146c78dd6 0xc8e37783228dcb 0xe9a373c6f5074d)) (q (w 0x1c0c26043a78de6 0x1bb638384c08dd7 0x1302377c7010981 0x1bfc26046f38e0a) (w 0x1b2638e86c88983 0x1b7a356c71d0d59 0x1c7434b46df8e3a 0x1ae638e86b88d2f))))) (q (q (q (q (w 0x13021d3c71d074d 0x1c7c35244c18e3a 0x1a4638f86908d4b 0x1af235bc71f0d6d) (w 0x1c7c37746bd8e3e 0x1a9e38d86a68ddf 0x1b62358c71b0d61 0x1c6c37546d98e36)) (q (w 0x1bd638b87148dd7 0x68a002c7170009 0x1c5c36341a38e2e 0x1b6e37d86da8d8f) (w 0x1be2370c6fb0dc1 0x1bec34c46f98df6 0x1b9637d86e48d33 0x1aaa369c6d50da5))) (q (q (w 0x1b5435a46ab8daa 0x1b562e688ee8d6b 0x1ec237dc88104e5 0x14344bb46ff8b5a) (w 0x1de00380768e03 0x212a381c5a10469 0x4e4382c217042a 0x13d2383c2370466)) (q (w 0x1c5e0b687158bd6 0x165c30982090575 0x173c29886410c76 0xe442c6471b8a3e) (w 0x72431f471d8a66 0x1ec616887e88e3f 0xe94440c2fb0d25 0x932477c3e307ce)))) (q (q (q (w 0x174c10f895d8286 0x26fe1c584b292ef 0x622499c5091265 0x193a02ec1fd00ba) (w 0x16e430184f90a8a 0x271601582489387 0x271e1d0839f1091 0x8ca4e4c3810641)) (q (w 0x56c425480f901e 0x183c33449cb82aa 0x4d40a88182939b 0x274606b8692939f) (w 0xc8a402c4691009 0xfea4e9c37906fe 0x2e408149d58b76 0x129c3f7858093af))) (q (q (w 0xec407480a88fdf 0x39400286a093b3 0x1b94386852e800b 0x1c361cf83be8d43) (w 0x35c4edc21b04b5 0x277e23484a293bb 0x27862f284971399 0xb324f1c5e51399)) (q (w 0x96a0d0c2c90342 0x184c31f42c98b46 0x277e21a89de859b 0x13824f2c34700e5) (w 0xd2431f49e782b2 0x27ae056869893d3 0xefa4f6c15704b9 0x149c2bd49ef885e)))))) (q (q (q (q (q (w 0x274606d89d093e3 0x1b3a4f9c0630201 0x27d616581a38346 0x182431249f78522) (w 0x19ba4fdc2ad13f3 0x3bc00649fd8bca 0x75432749ff81d2 0x7543294a0183a6)) (q (w 0x87c1454a0383a6 0x1b0a502c247049e 0x8061008a078d2e 0x962378c6b90de1) (w 0x211a504c2190582 0xb644e64a0b8ce6 0x283e33989e2941b 0x1382508c1ef10a9))) (q (q (w 0x3ac0064a138b42 0x74c12c4a1581e6 0x28660d88626942f 0x138250dc4970ed5) (w 0x15643c64a1d807a 0x1640608102943f 0x287601d8a1c9443 0xb642f284970cd1)) (q (w 0x1da43b5874d0c1e 0x289624b879a9447 0x93a513c5590b29 0x1ba2514c5d310aa) (w 0x2b43494a2b86ea 0x2541d34a2d8dd2 0x18fa1dcc3b9082a 0x1942517c24f0b7a)))) (q (q (q (w 0x19cc3b24a318c1a 0x28d63b4876b1467 0xf62517c5d3145d 0xd543264a378752) (w 0x40a51cc46f094a 0x14c4874a3b80c6 0x28fe00b8184947b 0x1a2a50cc1b31431)) (q (w 0x2906334866f0ab2 0x972521c2df146d 0xafc32841818302 0x291e06a83f6948b) (w 0x1552524c0f104f9 0x18343274a4b8e26 0xae429c87ea949b 0xe3c0454a4f8ba6))) (q (q (w 0x151446f4a5180f6 0x174c33987ce91bf 0x3540a8827c8f9f 0x295638c855494a7) (w 0x25fe337897f07fd 0x13c252bc6070c49 0x293a52cc55d02e6 0x16e43374a4f8ce6)) (q (w 0x29761d483fe94b7 0x61252fc39f0779 0x45c0444a6182b2 0xca42304117811e) (w 0x298e309863c88c3 0x6ac42a85390c79 0x299e16f831c94cb 0x29a633285b909dd))))) (q (q (q (q (w 0x1b92535c2db1371 0x1ba2536c46f08d2 0xf52537c46f08d2 0x228a538c3a90806) (w 0x12541954a738cee 0x1f7a53bc48f14eb 0x19c43f54a7981e2 0x29f61b5866e94f7)) (q (w 0x35453fc2f307fd 0xffc2df84f49503 0x2a1621f87589507 0x13d427781ef02f1) (w 0x2a2623284a4950f 0x15b24e2c9c50495 0x278c4238a8b83e2 0x27a64f48a7a93c7))) (q (q (w 0x32546c4230c35 0x11743de4a8f8762 0xb6c3334a918a6e 0xb544bd4a938ac2) (w 0x2a561b3856e92f7 0xc8418d80550605 0x2a5e0be81948607 0x274454cc15f04b9)) (q (w 0x2a6e35f86bb0d32 0x2a761aa835109b9 0x137a54fc16704e9 0x180c2cc866f0a8a) (w 0x13ac2784aa18c4a 0x13ae2ed864709de 0x1394551c36b061d 0x2a9605183b489cb)))) (q (q (q (w 0x22c046801d00e5 0x2a9e06a8272803b 0x20423f1c67f0fc5 0x172c1eb48118cf2) (w 0x2aae2f389149553 0x133a556c45907a5 0x10c4c14aaf8a4e 0x2ac62ea83d69307)) (q (w 0x2ace1fc8369061d 0xbdc26e4ab587f6 0x194a55cc549156f 0x140c3994abb8a8e) (w 0x169c2d984d08e67 0x2afe1d583d8957b 0x13324b4c9690f39 0x1cd2560c5350292))) (q (q (w 0x13241ec4ac38a12 0x16f42e18643158b 0x62c2784ac78496 0x130c2664ac989de) (w 0x144c26188c89597 0x26660f88998959b 0xfea567c0cf1255 0x5dc4a74ad18752)) (q (w 0x17844d588f695a7 0x19f44d349ab843e 0x144c2618ac8934f 0x37414e4ad58bba) (w 0xc8c4778ad781b2 0xd6c1b04ad98dd2 0xd862a682f506b7 0x172429887c9134d))))))) (q (q (q (q (q (q (w 0x269e35386e88f93 0x25d256dc5db1399 0x11643204add80be 0x24ee302893a95bf) (w 0xefa570c0f315a1 0xf02571c4130832 0x130c2e24ae58186 0xf52574c5c915cf)) (q (w 0x172c575c3d1005a 0x2bbe09584a695db 0x4ac578c0bb01f9 0x2bd610985a495e7) (w 0x12e257bc5610cd5 0x199257cc681072a 0x18ea57dc5e30ab2 0x19aa57ec5310b9e))) (q (q (w 0xc7257fc55f090e 0x7140a74b018a1e 0x157c24c866a9607 0x2c1e353813a960b) (w 0x26b2584c0bd0781 0x183c5494b0b8ba2 0x2c3602f81029527 0xfea587c38d0975)) (q (w 0xfe2588c3f906d2 0x1f92589c5df0806 0x19c456d47e5880a 0x2c562ee85f695b7) (w 0x26b258bc12b0f5d 0xf5a58cc5c7080e 0x17da58dc3d50686 0x17da58ec5dd0a2e)))) (q (q (q (w 0x4c425d4b1f8a26 0xfd402683f88977 0x3bc18383f69643 0xea42018b209647) (w 0xdbc2b74b258bbe 0x2c9e27a84ef02ea 0x17da594c0ef07fd 0x2cae2ef84050d06)) (q (w 0xfec1fb85ad164e 0x13d402584051322 0x13324c8c5df0616 0x172458f4b278a62) (w 0x9044d64b1f8bba 0x17fc2d885b50c7e 0x2cb622c85c70bee 0x342597c23f0999))) (q (q (w 0x17da598c0070016 0xf6c55685b5098a 0x17c08043db9632 0x19945458668955b) (w 0x96a599c5db1633 0x37c0804b3581be 0xc1e18383fe966f 0x2ce62d885bb1641)) (q (w 0x298a59dc547136d 0x7942c94a638a62 0x72e0e58542967b 0x260259fc4c309a1) (w 0xd9c33549818b9e 0x16ec31d4b4186ca 0x12ee24584ba9687 0x2ba25a2c1c90a85))))) (q (q (q (q (w 0x146c2fe4ae98bba 0x2d261168286968f 0x91a5a5c42f094d 0x21bc1788635005a) (w 0x51444d84d1099a 0x2a4a44dc5c7050a 0x2ac4474a938ce6 0x2d3e2b1858e969b)) (q (w 0x6aa5a8c30f07e9 0xfe247cc85511f2 0xfe25a9c3af091e 0xb6413e4b55875e) (w 0x2d662f385c316af 0x9f25adc6810fe1 0x19cc31d4b5d8bda 0x2d7e2e7860f0a62))) (q (q (w 0xf42128c5e704a1 0x1ef25b0c4590ba2 0x9e25b1c4590cea 0x10bc3214b6582da) (w 0x87c2eb824c96cf 0x70e0e1814e96d3 0x92a5abc5e716ad 0x5145b44b6b84fe)) (q (w 0xf342684b6d84fe 0x2dc606f874c96df 0x2a3a5b9c7b704b9 0x17a41fb83f90616) (w 0x2dd60f4856e951f 0x13ba5bbc5eb04e9 0x17ac43f4b798bc6 0x15642f184f690ff)))) (q (q (q (w 0xb0416187f296f7 0x1f4e20387d296fb 0x53a5bfc0df0f41 0x23240e08b81805e) (w 0x1fc431d85b9099a 0x5825c1c67d0a62 0x2e1626e84e103b6 0xc6a5c3c4c30e2d)) (q (w 0x14a41be8621066a 0x2ae627f8ab89713 0x2e2e05b80cb0539 0xb725c6c43f11d1) (w 0x23e25c7c3ad019a 0x1e2a47cc2d5059e 0x2aaa5c8c5030a12 0xa540d54aab85a2))) (q (q (w 0x2e4e31f863b0392 0x134a382c7050465 0x52c1768b958a82 0x16a430a88950656) (w 0x2e1e28a8b86972f 0x15b25ccc1b70c4d 0x8c25cdc1f306e2 0xf925ccc2b11732)) (q (w 0xfe071825d007e 0x133a5cec46d0f41 0x33c4ae4b9f85be 0x7c0cb495d8bb2) (w 0x5cc4b54ba18286 0x1f9e3f383e292d7 0x23ea5d1c14d05e1 0xa9c3214ba58292)))))) (q (q (q (q (q (w 0x2ea619b831a974f 0x17e25d5c6c70dcd 0x16ec1ff4bad8cee 0x17e25d8c66f175f) (w 0x19325d9c5db0cf2 0x2e725dac60508da 0xe0c42e4b9d81be 0x2ede094810290bb)) (q (w 0x13c45dcc36b0619 0x2dca5dec7171777 0x15642754bbf81be 0x178414185fc9783) (w 0x2f163408afc9787 0x22c25e3c6731301 0xd9425e4bc985f2 0x2f2e30585a4897b))) (q (q (w 0x28e41a8859b1075 0x25ae2f5896a979b 0xbc25e0c5171781 0xe442cb4bcf805e) (w 0x10044d64bd18a6e 0x72a4d6c3a90ba2 0x171c53d41cb8696 0x29c62e58a7094f7)) (q (w 0x2c4a4d5c2811355 0x9fc4bb4b138752 0x2b262ee8ac892ef 0x1f924bdc5eb12f5) (w 0x173c53147e58bbe 0x2b862f68ae094c7 0x27a23e4c67d0f91 0x19fc59649e98c1e)))) (q (q (q (w 0x180651a8600965b 0x2e5a4f1c5e513c5 0x17245c14b978b72 0x270e2d889c29707) (w 0x1182532c5d314c9 0x17944bf4461864a 0xd86239836092ff 0x290244dc5211135)) (q (w 0x4ac4824a418bc6 0x1ac003806c97a7 0x13cc2d984f680d7 0x13ce33889e880db) (w 0x2e0a27bc4071659 0xddc1b049e98a3a 0x10c421e832286c3 0x27ae05c89ea8863))) (q (q (w 0x190451785bb1589 0x143c3994a2f8c7e 0x2b16078874c8e67 0x17e2596c675108d) (w 0x18ea5c1c5e10506 0x2a4c4e049ef93de 0x11b43b585db149e 0xd143204a4f88ca)) (q (w 0x2f5609589f29527 0x1d7c06f84f70ec2 0x1474150874d1146 0x1d8a5ebc72d0cfa) (w 0x2f5c40085dd0f56 0x1d843af8a4f01be 0xa843a684f71146 0x21d227bc67d0a3a))))) (q (q (q (q (w 0x171c40085b30a62 0x3fa43ac67d0a3a 0x293e06f88a380c6 0x1d3443a872d017a) (w 0x1d7433e851d0542 0x23443b04bd789ee 0x1cb45eb875f1656 0x171c27b875d10ea)) (q (w 0xd0c5e744f78a3a 0x1f2426584cd10eb 0x3641f24bd78a62 0x2e0a5ecc2f9074a) (w 0x179c5064bdb8a46 0x21ee43d84de941b 0x13725eec1d503a6 0x37c07f4bdf85f2))) (q (q (w 0x2a560f48a9497c3 0x2f8e30785e70b89 0x2f9629c82b90c81 0x11da5f3c59f077d) (w 0xffa5f4c6bd0dee 0x9725f5c5e5075e 0xef25f6c0e10436 0x4f25f7c449118e)) (q (w 0x19542e24bf1835e 0x254427c46598cb2 0x12f425b49518bc6 0x2fce3388846897b) (w 0x271a5fac43f0941 0x14a41df83c305ca 0x120c1ff4bf78c3e 0x10642504bf98bca)))) (q (q (q (w 0x76c2bf4415882a 0x10045b04bfb83a2 0x1b9e20c86e697fb 0xfda5b5c21f16d5) (w 0x19325ffc041008a 0x193a600c60b08e2 0xb9c1e047b58f6a 0x191610a864485cf)) (q (w 0x300e1c9838d0655 0x128a602c6751419 0x1f42603c4a50662 0x2f0a3e8c5df0cfa) (w 0x19f45ed4bc38a42 0x1a64359816297b7 0x302617e84e08d67 0x13c2605c7ad04f1))) (q (q (w 0x3036261816d0a2a 0x303e09d86990d51 0x2e0c2fc85db0eb5 0x1aec35881609823) (w 0x2fce2ed8bf29827 0x1f8a5edc5c717b5 0xe042bf47e3880a 0x176c2ee878e982b)) (q (w 0x9742d084de982f 0x2a4a60dc1591833 0x16f440a4a938686 0x29c2148108902b) (w 0x2a3c18783f6983b 0x8cc00b8c0e983f 0xd4c2bd4c218462 0xf82611c54d0c9a))))))))) (q (q (q (q (q (q (q (q (w 0xaea612c47305ea 0x2362613c1a50352 0xc2c27a4c2984fe 0x30b62f4816f1857) (w 0x30be23584670dd1 0x30c622680c91025 0x2122619c2d10cdd 0x17ac5b24c3585c2)) (q (w 0x257613f895c96cb 0x2cd261bc15112e1 0x2f3c2664b358426 0x30ee2f58c0c9873) (w 0x1e7a61ec43f077d 0x1141864c3f88da 0x310e28884f09883 0x3116278804f09dd))) (q (q (w 0x2ca2375c6eb0dd1 0x56412c4b298616 0x31260ac8186988f 0x3fa623c213188d) (w 0x313606a8c4b8186 0x177c59283a916a1 0x314629587f2989f 0xc6a629c159116d)) (q (w 0xbcc0364c5585f2 0x2e7e09a8b9e98af 0x9f262cc0631319 0x2e0426549099212) (w 0x3841f14b81899a 0x31761a9884898b7 0x317e06f82c90e81 0x2ff2630c4050619)))) (q (q (q (w 0xea45754bfd8752 0x1ada631c4590ba2 0x25a2632c6af036a 0x38c4be496985f2) (w 0x5644b4497d8602 0x31a635386ba98cf 0x31ae30384370c41 0x284e0ac8a1304b1)) (q (w 0x31b62d385b70491 0x2a9a637c0630311 0x152c3f94aa7857e 0x31ce302862298e3) (w 0xbe42a380df1289 0x31de1cd83be98eb 0x31e61c0846d0941 0x227263dc0c3101d))) (q (q (w 0x1241874c7d8256 0x320615f8b3498ff 0x3f2219c4330941 0x28241004c8381ae) (w 0x11bc2a8864c9413 0xa7436e82e8990b 0x121420084b4990f 0x322e21b8a5e9913)) (q (w 0xe22646c2170009 0x2c407f43898de2 0xc8419a84a68de3 0x274407e4c8f86f6) (w 0x324e03183209923 0x1a4a64ac1d7030d 0x1fca64bc6bb02ae 0x188264cc60b0c1a))))) (q (q (q (q (w 0x1efa64dc6070826 0x188a07ac7a101ea 0x9ea64ec6090556 0x6c43f94c9f84fe) (w 0x328e026830c9943 0x15fc652c1b30af5 0x32a609a88e0994f 0x129a655c447120d)) (q (w 0xdc459443d887a 0x15ea656c0df0072 0x32be29486210662 0x32c62f680f1124d) (w 0x137a5f7c39d17dd 0x151c4a48cb38b32 0x2c1e58386ba996b 0x18924bec15f12f9))) (q (q (w 0x6e42c04cb7887e 0x14c06e80fe9973 0xd741a9857e9977 0x30162458c04997b) (w 0x273265fc01b0311 0x104c52f4cc18cea 0x330e1ac896e94bf 0x19aa662c47307c2)) (q (w 0x156424582d90cf6 0x332621b8a56998f 0x1daa665c4131459 0x33363b0874d180a) (w 0x6140c481d102c9 0x3f456b843082cb 0xe741df849d08d6 0x333e02980fe8863)))) (q (q (q (w 0x169409e819f0439 0x1abc354841702ca 0x1bb403182f515b2 0x37c56b86910d32) (w 0xcd41f080dd01b2 0x8b417c839d05ca 0xe741e083e1077e 0x87c5ab421d8f42)) (q (w 0x87605e821c882f 0x2b5c47183530645 0xcd41728cd187be 0xe741df83c115c6) (w 0x105c3b5421d843a 0x87445144178e9a 0x2fc40c3421d817a 0xc5407f4bf1830a))) (q (q (w 0x40a66ac3e519a7 0xefc218849d002a 0xf02218c39d0782 0x1cb224ec39d19aa) (w 0x30143a5421d843a 0x335e39e87490e86 0xf8417a843915b1 0xefc1e08335073a)) (q (w 0x45411b4cd9873a 0xe741df873f19b7 0xf0466c801b1442 0x30c39f4cd9873a) (w 0x335210ec21d19b2 0xf0419a8ae319a2 0x2f410e839d077e 0x30417283c0843b)))))) (q (q (q (q (q (w 0x1cb410ec21d073a 0x159c16d891499a3 0xbd44244cd58bc6 0x5465f484985ca) (w 0x33660bb84f4997f 0x16c43018a4504ed 0x28fe0088a3e948b 0x337600880170311)) (q (w 0xd6466fc60b0645 0x622670c6530ca2 0xb045184ce38366 0x84c09b84d49463) (w 0x1834148865099cb 0x15642618b7899cf 0x1bcc2d24ce98a22 0x33b62f3827c99d7))) (q (q (w 0x33be0fd81f90d75 0x1ba2678c3390a5d 0x33b2679c449086e 0x18e42694cf585a2) (w 0x4e40ee4cf78b9e 0x28a43b44cf98196 0x229c47e4a298e7e 0x229e29887f1054e)) (q (w 0x212617082fb1091 0x1d8267dca0d0ea5 0xcdc2c04cfd8d02 0x33ee67d878899ff) (w 0x134c013c0270385 0x274c67f83228387 0x340619b86a099ff 0x1d82681c9cb09bd)))) (q (q (q (w 0x1d32682c76b0cea 0x2e9c1194d07941a 0x4dc1578236974f 0x26607080989a13) (w 0x178c26185591885 0x342e0e988449887 0x11cc3c38d0519f5 0x33aa67dc46508d6)) (q (w 0x1aa2324c6490a8e 0x16e42654ceb8db6 0x178c2b38b2c9a1b 0x344628884ca9a1f) (w 0x53a4edc0e113b5 0x216c3354d138a7e 0x25b427085450b42 0x130c6884d1582b2))) (q (q (w 0x345e0db813c9a23 0x2fa268cc0ed04e5 0x5fc10e4d1b86ae 0x76c0eb89b6843b) (w 0xfe109803e9a3b 0x14d42664d1f9716 0x64a690c51f0282 0x14d42674d238a3e)) (q (w 0x1d8a692c51f0282 0x349e3968515132e 0x2bda694c39d1219 0x34ae42a8af785b6) (w 0x34b62f382d10cd1 0x347a697c53f0fd5 0x28745c24d1f873a 0x34c62ce8230970b))))) (q (q (q (q (w 0x2cfa699c27f19a1 0x3243a44d358a2a 0x34e606187429a6f 0xf92698cd310c49) (w 0xb6c3354d3b85f6 0x34fe06187469a7b 0x34ea6a0c5450cd5 0x34ac3e74d3b81c6)) (q (w 0x51461447cf8ce6 0x34ae2208d289853 0x1d646a1cd1b10b1 0x34a4209844d0896) (w 0xd4c1ae89f09a8b 0x1f3c5f4863b0eae 0x11943a9844b0cea 0x35142e9860f0826))) (q (q (w 0x350a6a2cd29085e 0x34a42098d450896 0x51469a4d439a56 0x138c3c14d458bae) (w 0xd7413a815102da 0x179c5f482d906ae 0x87c69484130896 0x8743988d431a66)) (q (w 0xb4454f444b9a56 0x24f46028768953f 0x1272225cd430896 0x2126a1c0df017a) (w 0x173c5c94d4780f2 0x183c33a866905ae 0x34ac3a1893d0e92 0x112c6a1873d0bce)))) (q (q (q (w 0x112e694842f08ca 0x6aa6a4cb870f05 0x112a6a5c2050412 0x1272218c4310186) (w 0x33ec5f44d4d81be 0x34e41e083351a9a 0x34a4209839d0862 0x10c649e844b045a)) (q (w 0x126c67dcccd0ed1 0x34a422684311a73 0x353e5c387628863 0x43c1578099181d) (w 0x77411983c10036 0x10c401f82130192 0x34a410e839d0896 0x43e2eb8c288133))) (q (q (w 0x10c616a82cf0355 0xf0204cc0990ed5 0x34cc3a6444b866a 0x110407a84a2981f) (w 0x303e607873e81eb 0x199207ac09901e9 0x12641954c2986d6 0x87c4a04d338922)) (q (w 0x354e2de895a9aa3 0x1d346a8844d19ad 0x2646078d290f42 0x335e04c8b7f01ea) (w 0x34a62e988550c7d 0x35226a8c3730641 0x1d4c1f082f305f2 0x1cc404c839d16fe))))))) (q (q (q (q (q (q (w 0x335a07ac0f5043a 0x2dfc07a8d39127e 0x33cc1de40998132 0x335e10f8b6481eb) (w 0x276c679c1d702c5 0x26c00649db97da 0x34e6073800c97db 0xb541398d4981da)) (q (w 0x25dc5b5885502ce 0x43c3a649778ba6 0x349c5d04b6b9a9a 0x9cc06a809b01a6) (w 0x2dac42a816705aa 0x25dc10e839d076e 0x346210ecd4d0e9a 0x8743b44b6b82d6))) (q (q (w 0x1cfc49e8cd1017a 0x8746a18c0e843b 0x2e8615281aa843b 0xa72607c42f0fe1) (w 0xb9461a4cd1801e 0x3466076800c986b 0x349e05880c10539 0x2f2a6a1c54f0c9d)) (q (w 0x51459f4bcb8dda 0x2e1c4b28c0c967f 0x231410e4c0d8bd6 0x355e34087689aab) (w 0x23026acc54f0af9 0x2b5c00a801b19b6 0xc8c1dd821d093a 0x2642398471066a)))) (q (q (q (w 0x87448583bb9aaa 0x14c42e78d0c893b 0x244266dcafd0a3e 0x85416246b78d6e) (w 0x1bb436685a503be 0x1a4c3058c0119c2 0xb9442482f915ae 0x26406e80d9073a)) (q (w 0xf843d08d55066a 0x242c24e839d043a 0x6d409d4099843a 0x1b36198831a893b) (w 0xb9461a829d1795 0x2641dd8b7e9093 0x26610e839d1116 0x87628d8bbb09e9))) (q (q (w 0x6621ddc96509e1 0xdac0d582091882 0x1eb438b81f112ca 0x8942e082730a36) (w 0x23ea485c5e104f2 0x157427849118282 0x14c428f84cc96ff 0x2f2e29f81aa9777)) (q (w 0x1332620c34305e1 0x17745a34ce191ca 0x133401688e4968f 0x151c5ef48e589a2) (w 0x16dc472824c9a1b 0x19c44004d558b66 0x57426f4d5b8bb6 0x14a46284d5d8a96))))) (q (q (q (q (w 0x357e1ce899698a3 0x1aca3ffc5c70ffd 0xd542be46b397f6 0x19e42fb4d618b02) (w 0xbc44274d638bb6 0x29ae53589c09acb 0x359e2b285e31659 0x184c0d588dd16fd)) (q (w 0x15407f4d698b72 0x35b62a2806c9ad7 0x35be1b981f70b01 0x35c60918b9b0cdd) (w 0x21ae0a0886b0329 0x203a6b9c16d0439 0x19743d64d758036 0x2d960b68b6504e6))) (q (q (w 0x2d926bbc9610019 0xed45744b658a36 0x112421b87f29af3 0x20be290882e9af7) (w 0x164a6bec1d713ed 0xb5413e4d7f8a6a 0x360e0b68c0d1b03 0x35ca6c2c2a70f4d)) (q (w 0x31ea6b9c0ed0bc2 0x49c07e4d8785be 0x8762ee821c9b13 0x212a2b8c38b0ae1) (w 0xbcc6b64d8b82be 0x360e2f58d829adb 0x6aa6c6c30d09f1 0x9f42e0822516fe)))) (q (q (q (w 0xcaa6c7c5eb0862 0x364e1c58d918722 0x1fda6cac383063d 0xc044a247f78506) (w 0xb7c407430181ba 0x1fde20487f6901f 0x1e842328c810cd1 0x18fa3d0c60f0bb6)) (q (w 0xe74445842f1b0a 0x58e63281629117 0x21bc10e800705e1 0x97409a81511a6a) (w 0x4e4672421d91c2 0x32064ac878298cb 0x15a41b783710239 0x303e1538c0e99cb))) (q (q (w 0x183c333836f1399 0x19a414d85c49b2f 0xcac0d5841f0842 0x1fac279863f0a7e) (w 0x13ce2ed860f0b8e 0x2f3a6cccbb9150d 0x27a456684cd08b6 0x1ac46774d9b8a62)) (q (w 0x9ca6cec1650312 0x37c3d04d9f83de 0x36860318c4a8f43 0xb6c42a8d2f1381) (w 0x2a9443f49c1939a 0x6ac194827b0c26 0x2b540a4856f0862 0x215433685c70986)))))) (q (q (q (q (q (w 0x1d34140821f12f6 0x191c1ee83b7173a 0x1d8c481873f09ee 0x1cfc27b876509fe) (w 0x1cfa13dc0991206 0x159c2798855111a 0xe742618ad50aca 0x1cfc3d0874c89e7)) (q (w 0xf741db88010fee 0x126c04c84fb0b8e 0x1cfc06189ee8f43 0x14043b284f70a62) (w 0x13cc3b187a10e5a 0x9ec3e5876b0c1e 0x2642e3861d073a 0x1d9427b8d9a84f7))) (q (q (w 0x13ec2e3817f0a1a 0xedc10e44f38986 0x84c26185c707ba 0x2e0c39f874d16e2) (w 0xedc279872d1002 0x9ec3e284fb0ec2 0x1efa10ec5c70132 0x1d3406187a7181e)) (q (w 0x1d944008b830e7e 0x1d8c28384ff0e5a 0x171c13d87c5043a 0x2f5a10ec09909f6) (w 0x13fc3b2427b8b8e 0x1d9213dc4fb04f6 0x5fc280828709ee 0xa14445873e89e7)))) (q (q (q (w 0x171c2f884f30e5a 0x17743b185b10132 0x13ce10e85e10e9a 0x9ea27bc4f70e7d) (w 0x16cc2ee876309e6 0x87604c83b7043a 0x173c2658d1309a1 0x12e02584f484f7)) (q (w 0x13c2279c5cf164d 0x2ac47f45f18ace 0x1efe0ac8cb48f43 0xff21ddc3bb09e9) (w 0x46e091811b08fe 0x1e9a1fec53d0fd5 0xcaa3e5c8e1093a 0x26042c786110ab6))) (q (q (w 0x132c0e081bb1526 0x14c426184cd1702 0x14143b287630b9e 0x1fde27d817f0a16) (w 0x222e229845b0655 0xbc419d83430e35 0x130c5dd84cb028e 0x1d943b185310b9e)) (q (w 0x1cb427d85090a06 0x23742f8471b8fee 0x1c6a2f8c5e30356 0x8743b38099076e) (w 0x23fe28187628e37 0x1cb40a284cd0986 0x26427d85310a1e 0x1c6c2e9821d0ece))))) (q (q (q (q (w 0x23742b484f093df 0x1844309832b0356 0xb7c5844aa58b62 0x13f43968763167e) (w 0x174c4f787650a16 0x26427d839d0e36 0x1d9238dc21d0ece 0x143c04c49ef8a12)) (q (w 0x2c9e2368bd29613 0x1c6c2b98a3519fa 0x1d9c04c89ef0c3a 0x14e40d5421d843a) (w 0x16e43098a590c82 0x6f42c7471b8c7e 0x17ac6054b3f8a72 0x158e2b1858c96e3))) (q (q (w 0x2e0426681bb0b2d 0x2e040dd84cc8b1b 0x2e760a88d6c8377 0x6aa3ebc2d30fad) (w 0x2eee2dc861314b2 0x23242668a93179d 0x19f42e389810b72 0x2b2a5e9c51d0a62)) (q (w 0x15b448a4acb8a22 0x2f5e2328a0c922b 0x23c04381e7041d 0x302e21886fa83cf) (w 0xcaa506cd331419 0x31941184c0f8922 0x34be02981009a27 0x24526cdc0071b31)))) (q (q (q (w 0x5cc6c049159b2e 0x368e178827a9b03 0x52c47d4da5800e 0x36a62b3896a9b4f) (w 0x8c2638c54918e1 0x17ac6c04dab826e 0x29c21483b49b03 0x89443f82a5014f)) (q (w 0x15e02b8186854b 0x1fc03e81f31b19 0x1fe01489e480fb 0x2572214c48d17d5) (w 0x177c3f1495d843e 0x27962008c628fc7 0x2f425f5c27f19ad 0x17ac52c4bd18d02))) (q (q (w 0x13f627e89a094b3 0x30ca4d0c5051891 0x100c6274c338bce 0x2a0e2f48a829893) (w 0x33925b2c28316c9 0x169c6aa4c4f8aca 0x1f60f6807c98c7 0x2f7247cc5cf11f1)) (q (w 0x16f45224bdd82ba 0xe00189da948b 0x17fa4edc5b91549 0x101c2da83d1098a) (w 0x252c2d884590c76 0x30c24a5c67f0b8e 0x9fc4bb4aa58566 0x27346878b9292ef)))))))) (q (q (q (q (q (q (q (w 0x270624589c0939b 0xf0a618c1490861 0x141c3c54cd7822a 0x16f413e4ce58a1a) (w 0xdac6514d0f8b62 0x36360dc857c9aab 0x13aa6d6c1390469 0x36be26185130aca)) (q (w 0x1f626d8c67d1639 0x2b0a3ecc5c70bb6 0xcec1784ac38a1e 0x2b2c0e08b809b67) (w 0xafc3294db58986 0x1b42e0854504fa 0xf8c17980d509ea 0x36de23685eb1076))) (q (q (w 0x6aa3a2c5030e89 0xb362e98855059a 0x36e62e082250be1 0x1d5a6ddc1f11819) (w 0x14243a34dbd8a12 0x370610b82349b7f 0x299a6e1c67f0fa5 0x36d45ad4a6785e6)) (q (w 0x1d826e2c5110a62 0x1f1c2ee875d0fa6 0x4ac0814dc78c3a 0x18c10e85131b8e) (w 0xac1e94dc78e5a 0x1d9a6e4c2ef116a 0x1c7c3de4dc79b8e 0x20ea38fc5d10c1e)))) (q (q (q (w 0xdd418b8ad90746 0x28ec396483b80b6 0x1d726e6c12b1b97 0x85411a4dcf843a) (w 0x84413e4dd19b3a 0x37560b981aa9ba7 0x350a6ebc0710699 0x9dc3018707057e)) (q (w 0x2b7c40a863b054e 0x6b46e2853f0eca 0x1d8466684591816 0x17bc146875d0ba2) (w 0xf7c18e4dc58bd6 0x134c32182df148a 0x35409a84c30a7e 0x350a6ecc4590ba2))) (q (q (w 0x1c1c108859d06be 0x37446ec82a70466 0x302c3b281ad0a16 0x1d743b08ccd19fa) (w 0x135c65d8dcd1b8a 0x3546e580f9043a 0x17ac6e385ef051a 0x1d3439688a30e7e)) (q (w 0x122403d812281f3 0x14f417584d286bf 0x6bc2c044898ba2 0x2d944854dc5836e) (w 0x652485c16d0506 0x7940d54dc796ea 0x5b42f58bbc83cb 0x117429e87bc977b))))) (q (q (q (q (w 0x89448885f09b97 0x51c45a4dcd8b82 0x37345ab4dd18986 0x1b43d689089b9b) (w 0x1e9432682bf0a8a 0x17ac2368db70b36 0x3f406a8dcc9213 0x4ac0b689090ed6)) (q (w 0x371a484c0f90ec2 0x8d438b813506d6 0x5b410885c10f5a 0x1b42c48a948e2f) (w 0x119417981950972 0x3fc3db83e500a2 0x260c5de45898b46 0x360c2f585c10e2e))) (q (q (w 0x1ede6dd8c3a8e2f 0x363c13e88df167d 0x49c2c448df8bd6 0x4d446f80d501fa) (w 0x8cc11b82110b3a 0x17ac340871b054e 0x116438b8c0502da 0xf74602821d0eba)) (q (w 0x39c6e8800c8b13 0x126c666858901da 0x3e439f821d0eba 0x10722c4c5cf1212) (w 0x107623883a30c16 0x1c5e15482af0d7d 0x3e607c85150b11 0x178c33a848b1399)))) (q (q (q (w 0x3e43a645898c1e 0xb44112827c81f3 0x237e10a82328e37 0x1ed42a28c5718bd) (w 0x22a606f88a901be 0xa440eb805502c5 0x96c12e8be1111e 0x58e06f821303ba)) (q (w 0x3e40bf84d70e7e 0x27365ce87e69213 0x58a54ac8bb16e6 0x37c10981dd0302) (w 0x604527872a8303 0x3e426b890917c2 0x11b406f8a9481f3 0x2426284857a8303))) (q (q (w 0x3e254ac2eb0655 0x24c419040f98176 0x292a498c373095e 0xf9c3f388ef06b2) (w 0x2e7602682729497 0x1ba41ec837d18b1 0xf8c477839b0746 0x3016197831c91df)) (q (w 0x1cfa62bc0dd1a5d 0x77c3d24c5981f2 0x1e9652587e707c6 0x242e28d890b1705) (w 0x1622525c12b107d 0x159454a458988b2 0x34be24c8bf29707 0x316a6c1c3a307c5)))))) (q (q (q (q (q (w 0x277c51543a5874a 0x2a52515cc07094a 0x270e30889c30612 0x1c063b287010e49) (w 0x27b2043c075010d 0x36040d540e381c6 0x29563608a5493db 0x46c321807d1795)) (q (w 0x17ac13e8d0f044a 0x2b2a08dc4c30b9e 0x184c4f64bcb8b9e 0x190431f853f0b7a) (w 0x11541d583d093db 0x2ec3d74c5b8ba2 0x1d5c6e58a0c9b6f 0x2bca506c12b1b6e))) (q (q (w 0x41c15d4dbb81be 0x1154216871f0c7e 0x2c14334832b0b6a 0x183c5488d330ba2) (w 0xb7c1b98c54820f 0x2ac1eb81bd0b26 0x2cfc15384fb111e 0x14e42af87eb0f66)) (q (w 0xb4c22a81ab0656 0x34cc57b81071726 0x183c11685d10ec6 0xb64083442d9522) (w 0x10b6116842d0e9a 0x2cfe29885111b69 0x2c1262ac59f07c1 0x2996532832b05a6)))) (q (q (q (w 0x164a582c3ab0b89 0xd961b28539037a 0x2e4a697c55f1a5d 0x26026dac60f05b6) (w 0xf2c4644dc78b72 0x373629887c91b97 0x2bf466d86111529 0x2a543088afc99b7)) (q (w 0x2b54566855b0796 0x37662e88db10a62 0x229a6cac05f1b29 0x376e2e883d90156) (w 0x211a6eec36f0b25 0x157c2f38aab06ca 0x2aae23e8afa86cb 0x376c6efc2df11ad))) (q (q (w 0x2d3c0d54ddb85f2 0x16e430989111a96 0x2ab25a7c51f0a62 0x2be43924aad8252) (w 0x3257cc1270252 0x37862188b6b96d6 0x116457e8b4f19b5 0x56417c891a969f)) (q (w 0x5d418484f899b7 0xafc6a04de38ad2 0x350606f8c5f128a 0x2cba6f2c09b01a1) (w 0x1f243f889e90b72 0x1f2628e853115fa 0x370a4f4c5bb16c1 0x17441ed4b2f8b62))))) (q (q (q (q (w 0x316a1edc40708b2 0x26d62e88611136a 0x2b7c31f84c513d1 0x2242262c4590ba2) (w 0x2d824f4cb63090e 0x174454a88911686 0x13145974adf88b2 0x101c22c85d10c7e)) (q (w 0x2cbe2438d66898b 0x35025a1cbe50599 0x72455c0df1156 0x129a5b0c1a5040e) (w 0x2f961bd8b63888a 0x316e3078afb0ec5 0x1f3e5488d330f9d 0x11546998af714c9))) (q (q (w 0x1f3e548860f0f9e 0x1802532c07b0039 0x18062b9821d0c3a 0xafc67b85b30cd1) (w 0x316c1188c47026a 0x14c43f582a70426 0x2bec21683cb0ba2 0x119468384650c1e)) (q (w 0x1d3463387628797 0xf2c59f832b06ca 0x115429885d10fd6 0x1cfc300876b08ba) (w 0xf2e3e7876a86cb 0xd961e587f706c9 0x38c1d282c11a25 0x294c3d543a58426)))) (q (q (q (w 0xe943a6876312d2 0x20542e8822d167e 0x1fc415385b10a62 0x2bf43018651057e) (w 0x1c921d2c36508da 0xdcc2c982070706 0x1cfc5a1812b094a 0x180c3268545074a)) (q (w 0xd94236853115fa 0x22c0e3801c8707 0x11b445c8382874b 0xd96396850f06ca) (w 0x235a1c1c1f70119 0x9141ec43cb85f2 0x6aa122c5d111fa 0xd943b04207840e))) (q (q (w 0x10b605c8a2c86cb 0x180606f8a3d01fa 0x34f23fbc4651a79 0x2cda2b5c56b1a66) (w 0x1c9403d808900a2 0xe1e2538373070e 0x1fca45cc3650ec9 0x365a47ec2bb051e)) (q (w 0x34b24b4c5e705a2 0x10d4300874d1a66 0x183c38f87bd0a7a 0x12941bc8c070946) (w 0x7ec47e46018ed6 0x15ec2c0844503aa 0x274a222c50b094e 0x38c06280b3053a))))))) (q (q (q (q (q (q (w 0x1d34059c213111e 0x119c23582a7088a 0x316232860f1a5a 0x11164b683df1831) (w 0x1112062c0c50e7d 0x1fdc3b1854502b2 0xadc68381ab19aa 0x1c7c3de8527018a)) (q (w 0x18043b584650a16 0x2ca062c72d1172 0x128c23384a7054e 0xcac2b588548167) (w 0x119468380b30e7e 0x115422e876b0946 0x1cb445c80c5085e 0x36dc3ab40b38256))) (q (q (w 0x34b46db874c818b 0x111630784a308ca 0x1ec00e82d31681 0x15ac392820f0356) (w 0x1114093832b025a 0x1fac29e853f06ca 0x183c31f8455085e 0x2812169c0b30ba2)) (q (w 0xe1c03980cf029a 0x25a43a6856b041e 0x14fc2f7873f0656 0x115421787eb0a7a) (w 0xb4c2e8860f0c7e 0x4ac1b280b31172 0x166c3ce40738ed6 0x4ac41e40b39292)))) (q (q (q (w 0x1cc525876485a7 0x1744517407386ca 0xe1e2a38c1a86cb 0x2b62039c0730ec1) (w 0x2d8a222c83b13ae 0x2f34222437f86fe 0x4ac4ef8c07094a 0x275a222ca3508da)) (q (w 0x14c14e456b80b2 0x2b5c07e8101015a 0xdfc029c3230ad6 0x180630e8a350256) (w 0x155238fc07916c1 0x14a3dec64d03be 0x1294222843506f2 0x1802029c61d0946))) (q (q (w 0x14c236846b08ce 0x14e24d80730e5a 0x301c236837f1469 0x126c039861d00a6) (w 0x133c261852480a7 0xb7c293813509a6 0x1844ca85810312 0x4ac029437983fa)) (q (w 0x21e6b7808680a7 0xf9a222c50f0e59 0x1e7417c859f170a 0x119c21a84a28c03) (w 0x128c21a89d28fd7 0x32143744435894a 0x18042cd83a30d62 0x353c3a646018f3a))))) (q (q (q (q (w 0x19cc6da81068fef 0x5417441078ba2 0x341a41dc31f0636 0x13e245cc4650ce6) (w 0xbe445548fd8b72 0x2fc057829c92d3 0x129418b83e693a7 0x2b43498be5185e)) (q (w 0x3f40808cad0022 0x21524ebc12b01be 0x87c13f82b9153e 0x2832516c10f0bce) (w 0x10bc41e8a33020e 0x1daa083c73f0946 0x275c029817f0c02 0x1d8a083c107180e))) (q (q (w 0x1d5a083c10718b2 0x2e12251ca3317ae 0xf7c56b80130e06 0x1ac405d80fd0206) (w 0x119c2358c2f0646 0x5fc45c84a306fe 0x1cfc3b589d700a6 0x31643b1810708da)) (q (w 0x128e4eb874c820f 0x352c0b381451a45 0x43c13f82b710aa 0x128c3b28053020e) (w 0x3345b544a3907a 0x9fc4ae897705b2 0x128c236876b0e9a 0x4ac08389d700a6)))) (q (q (q (w 0x1d8c251c503020f 0x1f3a381cc590c03 0x13ec0c047cf8ce6 0x1d343b1876b020e) (w 0x128e25187030f9e 0x13665b984d907cd 0x17123e7cb91020d 0x17c415b82210dfe)) (q (w 0x17443ca860f0bc6 0x130c5d281810a12 0x13ec02987cf1a8a 0x1c0c2518dbd020e) (w 0x140c3c74107820e 0x1345f58c588303 0x30ec5c3836b061a 0xf7402981070c02))) (q (q (w 0x14c67e807280a7 0x41e66d876280e7 0x2f142dd8ddb0e7d 0x1cc34084590e5a) (w 0xbe46ef44a38e66 0x2f1439685bb048a 0x1164251853116b6 0x1d8c39980730d02)) (q (w 0x916029876080e7 0x56c1918cd104f5 0xd845ef84e3097e 0x2f6447182df065e) (w 0x151c60082f90796 0x14c3b28cdb199a 0x1cc29287631586 0x27a213dc72d0bde)))))) (q (q (q (q (q (w 0x183c3ea8d2d08fa 0x4c425c44a388b2 0x1dac05984650c03 0xdcc1c287250946) (w 0xbe466d88e30e9a 0x2b0c39687630eca 0x9ec122845900e6 0x134412183d88947)) (q (w 0x9f42da83cb05be 0x54432782bf04e6 0x138c06a8599097e 0x1d3410f894517be) (w 0x1d942a382f912da 0x128c682872d0ec6 0x2b0c02985d104f6 0x11642f780730a4a))) (q (q (w 0x3b413e4073848a 0xb26164899684f7 0x138a251c1af09f9 0x2d3a37fc94504ae) (w 0x22ac3b547038d02 0x1f3c0298ccc8f9f 0x25123eac0531a0a 0x2cd4455c7ab0c96)) (q (w 0xc7a45cc2f901be 0x1af4348837d00b6 0x193c0eb81610d5e 0x30045ef84e30b32) (w 0x1d942a383610602 0xbe45ec87d51172 0x586122870302fe 0x28b43a682f90f9d)))) (q (q (q (w 0x14c682873f0ed6 0x317a180c07302c2 0x37823e7c0df1156 0x43c13f80cd0572) (w 0x1cfc3a68b6d12ba 0xc040b082f90f9e 0x9143818b9100e6 0x16c18e407380e6)) (q (w 0x1bdc34882e302c3 0xe8c1ae847717d2 0x25f43a0894507ce 0xb8e5ec82f901be) (w 0x2be2039c0730ec5 0x18c3d2810108ca 0x1a62180c5730e5a 0x9ea3d2c9eb122e))) (q (q (w 0x8fc0cc427b82ee 0x31640394199832a 0x1326264824e8fab 0xb7c55f48ab8c86) (w 0xe4c1c68c930656 0x23bc23284b906e6 0x1dac180876506c2 0x2e409387250b12)) (q (w 0x37c5278101155a 0x1744396850f00c6 0x1cc122845909ae 0x7a44b8831c8603) (w 0x7416f85b703c6 0x174424484d3049a 0xcb437443938986 0x7dc0ab801d0d26))))) (q (q (q (q (w 0xe4c09a8189030a 0xae431a885500f2 0x745638a04803b 0x44c0858725083a) (w 0x24c405680b9024e 0xd845278101155a 0x2b0c3b2806301be 0x1a04682872d0516)) (q (w 0x14c2f785d10602 0x1cc12287d508b2 0x293c396401d84a6 0x48200ec01d0156) (w 0xe6c60e83e308ca 0x3409382ef07b2 0x35407380ed0202 0x87c03e8d8105aa))) (q (q (w 0x1cb43a680630bd6 0xf741b282b710aa 0x1cc22c84c30ba2 0x1f612287d5003a) (w 0x34085c2ef09a5 0x36044bd80ed047e 0x18d431688551242 0x1cc2f584c30ba2)) (q (w 0x352408d4121843e 0x5441ee84310262 0x53402e81850e4a 0x48412781350292) (w 0x2b0c3b28063043e 0x1f4340872d0e9a 0x9143ea84590ba2 0x27b203ec01d00e6)))) (q (q (q (w 0x3fc06a8d8110aa 0x1cb43a68063043e 0x18a4269411b8156 0x90c15f88f91386) (w 0x5dc076827904fa 0x1d3400685eb043e 0x334067811b1a0a 0x130c02985d100fa)) (q (w 0x1cc12287d508b2 0x534085401d803a 0x22c0288d5080a7 0x80c09880790332) (w 0x237403f8aad0e4a 0x1f616f82b710aa 0x1eb4045c1e90329 0x3446e81ab1306))) (q (q (w 0x42e2db82230442 0x22ac3a680df00f9 0x130c28a891116da 0x21c0ca407d9a8a) (w 0x1ebc3928051024e 0x1d3406f8aad17c2 0x1fc2e2816f0bd6 0x2ac06683c9001a)) (q (w 0x27bc4ed810b00fa 0x24446e887030eca 0x149c24484591a8a 0x17442618145099a) (w 0x91400e87d50a2a 0xdac2b6401d80e6 0xffc0f784ed00e7 0x19a433585bb1a1e)))))))))) (q (q (q (q (q (q (w 0x1fec608407d8bce 0x5b428d828316ca 0x42e2028d62810f 0x139208dc5c314f1) (w 0x16b433283f51642 0x19e440885ff0b52 0x4862f684050906 0x266c33684c714f5)) (q (w 0x141426e41998542 0xea420083f4848b 0xffc06a80fe8603 0xe4e2ad89b086cb) (w 0x13ba20ec5ad07e9 0x30c51d456d8a26 0x18b641c83be8b13 0x325a31ac67d1bb1))) (q (q (w 0x114425a470382a6 0xcdc296447f88fe 0x2a741a98c548fab 0x20462e48bc28ff7) (w 0x156c1f889610619 0x20e627884f504f2 0x2fc38189d104b9 0x5e2455c213015e)) (q (w 0x22e627884ef009e 0xe62477c67513c5 0x18441938329178a 0x114c25b81310966) (w 0x12de590830e8733 0x1d7447cc01d0ebd 0x404540831e922f 0x16c1098c8c9263)))) (q (q (q (w 0x3f40818233006a 0x25c6027827c92bb 0x10044f280d11615 0xdac2c940d18752) (w 0xbcc2a2898692ef 0x130c6ea84f892f7 0x261e1b1832a92fb 0x2c3a26ac2a909a9)) (q (w 0x11ec1cc499b8902 0x10762d3841c8733 0x194a4d8c5b113a9 0x2de24e1c46f0a9a) (w 0xf824eac565060a 0x9da4ebc96f1ada 0x10c40788b5d031a 0x120c660418d8bda))) (q (q (w 0x183c34449db8bca 0x6524f1c6410c86 0x27a60a384d10046 0x15b62ee84c30ad9) (w 0x27b6674804f1885 0x35a2506c2b11b55 0x170c58d4a2d8a32 0x263c45a4a2f8b5e)) (q (w 0x544e34a33829a 0x40c1e183bf006a 0x3ac0544a4b81fa 0x1d3a054c3b1044e) (w 0x1d7a529c751043a 0x2afe48b8a9f8132 0x14ba1bcc38506f1 0x1342297c6c10e1e))))) (q (q (q (q (w 0x7c45b84ac78a26 0x1bee0d281730df6 0x2bde1d184710f39 0x40c06a80ab10f9) (w 0x8c4284af98202 0x87400e876c90a3 0x2cd63418b1c961f 0x2f2a450c51d1141)) (q (w 0xcd43664b378a62 0x1f363e684749683 0x2a7654e82f70635 0x2f1a5a1c53d09a5) (w 0xdc45d84b4f8c1e 0x2d8609185e506da 0x57e0af82fd09c5 0x2dc5b1c3a1077d))) (q (q (w 0x2d961b1830e816f 0x151c59d8aa71289 0xefc15388da954f 0x2de646d83be96d7) (w 0x2d725b5c0ab16d5 0x263451b4b8581e2 0x7fa07dc0ab01f6 0xb04526498d940e)) (q (w 0xb8429487a2940f 0x129c1a98a4a8f47 0x120c4934a4b920a 0x13c46b189649787) (w 0x17742e48513129e 0x2f1e1b98c88978b 0xfd25bcc44d16f1 0x1e8a5e5c5df080a)))) (q (q (q (w 0x30434c47a38892 0x10045584bcd8162 0x2f8624283fe9563 0x13d427781ef0add) (w 0x2aa62018aa883df 0x2f2a3dfc5010f7d 0x27dc4474bcb8906 0x301e2238c7c93ef)) (q (w 0x204a608c99912f9 0xf8260cc2b30176 0x2c8260dc3a31936 0x166c1f24c1d88f6) (w 0x1714215832a98ab 0x2d1262dc4c3060a 0x14c50284d10a22 0x130c5b682ef029a))) (q (q (w 0x8fc34d84d2940b 0x2e3c1d682a28d37 0x319e30a8b0498bf 0x188a644c50d0f21) (w 0x32363608c51056a 0x1e6a64bccdb0eb5 0x26be10e839d135e 0x33061bd8443094d)) (q (w 0x8da666c3050725 0x132a668c0bb0566 0x33de28e8cd58a66 0x2aa267ec46b07cd) (w 0xac5544d058752 0x2a52015c3a9005e 0x2a3c1fd841f06d2 0xfd21fdc5e90752)))))) (q (q (q (q (w 0x107e2f484ef06de 0x2aa61b5836f07ed 0x24c2530c06314c1 0x344e2328d0780c6) (w 0x254a025c04b150d 0x23a4a9c5e9060a 0x243a08cc0890232 0x130c38a490f80aa)) (q (w 0xad429586269a47 0x34ce2878c6e9a5b 0xba242ec12d10b9 0x11ec5aa4d3d865e) (w 0xe2c34184b29a83 0x17242618ac69a9f 0x35462478a94958f 0x17641d680cd07a9))) (q (q (w 0x6c40d782369acf 0x289e33d8a269ad3 0x37c5df897907cd 0x1bec4b28b7092f3) (w 0x3a400646fb87e2 0x2efe4ff8a8e96e3 0x16ec59c84e51795 0x138c0a88aa689cb)) (q (w 0x2f2e1b68c7e954f 0x1334268834510a1 0x8643814851828e 0x354624a8d5098ff) (w 0x15ec0d285271701 0x25662e489589adb 0x2741fc84270b89 0x2842e2409d8136)))) (q (q (q (w 0xf541eb842307f6 0x17a42ea83a9013a 0x17a466643d78986 0x33362998d1087f7) (w 0x18826b7c32b152a 0x36062938605088e 0xffa6d5c8350655 0x1a4a6dac0f10bda)) (q (w 0xc326e1c05b00aa 0x1ea26eacce913da 0x1ea61b383630f66 0x20ea557caaf0c4d) (w 0x287454c483b8db2 0x190c2c1863e9533 0x824112818c9bb3 0x273c266418d9a96))) (q (w 0x170c13783fe939f 0x23be24188ee9a97 0x157c24985e51415 0xb9400b83c09417) (w 0xddb827a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,3173083187703512612868),(14,139102516093015),(19,98967322140813),(21,1121514519010779269),(31,391858251249393671),(37,609136625549358428175966994583),(41,9003074081741430235269),(43,468400752277372935),(46,508963935249268753),(53,11275468937),(54,1071984270166769830),(57,1080995317645107374),(59,539804728798110070748749037703),(62,633902377990552206066352316566),(63,13221855373),(64,113260906021007),(67,5172631017428201203796847507783734),(69,72241877799447149084442760),(76,6980034645),(78,4990076945549871644891738849583251),(82,100067639189659),(83,117661972979867),(84,968374535534575763),(89,572019281996005463),(91,50583239565331),(98,8855256872091256266784),(104,9335065929424987127954),(113,391843407506776071),(122,14610384303066133938244),(124,1139537711398051893),(125,604181238024403654351092195349),(131,126449676116009),(133,9408961008055076266199),(135,103366375415977),(139,7674638251220450508936),(140,8228184702363708260488),(141,1148536116640940215),(142,76774980719648480066453646),(144,9408960997608574615735),(153,67707520536675951590867080),(175,495453140528062471),(176,57179302821893),(177,3763527634444456624148),(178,727940178934492589958258294790),(192,1144040757646008425),(197,1121523314164293729),(198,1085485719978647721),(204,77380661434361466324443317),(208,174830805049398),(209,175375997321260),(221,73753182904654541010378920),(225,73753182877616450571665549),(229,138554573168781),(236,30239925592079),(238,30240126828564),(242,105015844151468),(243,594274089346039146732810502280),(247,628947897750361596845895565510),(256,4132331908230449299472),(259,1085469776657350801),(270,16979255381),(290,4464607518428148318249),(291,846777897163456660),(296,1148555359906676919),(313,855785096552431766),(317,9076838520244908998791),(334,224851335888900),(336,1153058409375260853),(337,9076897086833086128283),(338,41543324348218522390642658449754120375),(356,463918594536169494),(358,9445872497403442348204),(360,140200551833772),(361,7584096350),(366,7748447747163028619411),(369,4649047937567345532983),(371,382851053470777349),(384,9076811516241478590662),(385,98531291680774055686422596),(387,74357129229057803783684231),(401,224306412503116),(429,38387453479846891496267846),(431,8301967182756507205777),(432,69826572378191),(434,74357129229057803178639368),(444,614092012815738930976992337937),(447,62128917159968),(449,7674566190327676338225),(451,38387564205356124442271766),(452,33853465129440271045066768),(457,9076883579334148350150),(460,9445872500154771898583),(466,62871669742819887916654734),(467,14351972260597132320786),(476,1751951388109856789),(477,628947897750361596845895303334),(485,468430991934390313),(489,990910679573102740),(491,69823546729544850930294916),(493,9445872513349314060436),(501,1148553160883421371),(507,999917878962077846),(509,1085495069049020623),(510,9445881522748867059900),(522,53332421533776),(523,815242802086527030),(526,1103503968993730758),(527,574474002033400409435856822470),(532,1148538315932745878),(534,405366852517273606),(536,12819292332),(537,563003286044237904),(538,1837530776884461600),(542,436895898468458528),(546,11275280489),(549,418881500093194260),(560,138553499295951),(572,4649007398023202455628),(575,8302021240249244057760),(580,1139534964834541732),(590,1315084628981489668),(593,38387859393796452441759781),(603,609136020754362200886062203079),(605,9445881507353825247377),(606,9445746396616225054880),(608,26106183779),(610,9445872513349314060476),(612,73753219640495810817704084),(615,129757942939812),(618,21102731796260786667618108036480024580),(620,3874280177923510427670),(626,5172635970095348083144870864814295),(629,9408961004756541432034),(633,1139543212446990500),(635,139104932995124),(638,4686017992406793510960),(663,4575283464424686731308),(669,633898146676441616215547707565),(689,77380144848956864553672879),(693,2751725573),(694,136905171460294),(696,76775681952659250477670574),(708,46732801286176),(710,5192901046120487434048218110263464),(760,77077581330138582339649705),(767,1153058409375531192),(768,9445746397716005126289),(790,414377898989232148),(794,9335174030110903410785),(800,1153060608667254972),(802,46733271195701),(804,122106193763040056035655730),(811,1157563659545469103),(812,77682892848727232232439986),(821,1153061708313116862),(822,1121499673590669476),(838,213856219611140),(839,53332018872340),(840,216055242866692),(841,218254266122244),(842,633900564823228747904940826758),(843,213858904293420),(844,222652312633348),(845,75869098209847231584346293),(846,81919790981188),(847,3252503),(848,4575283472122610548780),(850,3219749),(851,3252517),(853,3350821),(854,3186983),(856,3252519),(857,2292169807571370176393482675994628),(858,3350823),(859,283758665985802284),(860,213861052039244),(861,217707194990636),(862,216060075294796),(863,222105241501740),(864,224854020571180),(867,220458121805900),(868,3187007),(870,468425493705179204),(873,3350847),(874,1121499673590669445),(876,3252549),(877,3318085),(879,3187015),(880,3318087),(882,222657145061452),(883,14757823148216879308818),(884,217709342736460),(885,459421593857802316),(886,27381252195),(887,26374619235),(888,46730720731144),(889,27112816739),(890,3285359),(892,3318111),(893,42207857218949957066952125215829057702),(895,33249297426088228964261943),(896,131951059566633),(897,17531453724441157293981700),(898,18135842856281024290144260),(899,18135842856281025699545094),(902,50583642480660),(906,8560329705973257527462),(907,222105442885678),(909,77078097640790622163222678),(910,9445818464106941522125),(911,8892267504412428337297),(912,11275468809),(921,126455112474729),(928,47834259308599),(930,1035926878462746676),(974,56631157776466),(975,69827377741886),(976,108311895253074),(977,68727060734029),(978,222653252255750),(979,46733271162933),(980,77380661294731738014687439),(981,56631157776406),(982,1071984270166614182),(983,47832447057940),(984,9408668240540568223894),(985,1153061708313116883),(986,572017629976780822),(987,9372026980361433440425),(988,34088551882774),(989,1148557009912430812),(990,906210496653181138927253831743),(991,4685981958111276490793),(992,9408839395470833500310),(993,1035932930072174726),(994,141304224751712),(995,141303955292256),(996,77380587629368028023193768),(997,10773281375254831497220),(998,3542202753600629358668),(999,4685941425714160517175),(1000,9335174030110970544343),(1001,9445854497302006997205),(1002,1639371844329447468),(1003,17114325164),(1004,1148557009912398040),(1005,4464621033075656753200),(1006,1148519072331514006),(1007,1148519072331612310),(1008,828760198038405174),(1009,1139547610023649464),(1010,1121520016703504534),(1011,572017632124526614),(1012,9408695262688423854230),(1013,53332421566496),(1014,99516876472454),(1015,42041906573270440252408935167459459104),(1016,1153060609002799292),(1017,3320765255823988736044),(1018,9445854496202025525432),(1019,108862993383478),(1020,117110136283270),(1021,3837386685927398170694),(1022,8781695141206178586793),(1023,1148557009912398008),(1024,9445854497302006636713),(1025,47834460618772),(1026,69825498669118),(1027,604184865207614306663943946248),(1028,950360688727212182),(1029,9335052421375286984858),(1030,77380587521269540660576461),(1031,887255859863134228),(1032,136903694672041),(1033,563000534983155732),(1034,1153060608667254963),(1035,77380587593332631719485609),(1036,7932928714643804045462),(1037,117111210000518),(1038,68727664771125),(1039,69827377766453),(1040,74357940935342691024781490),(1041,1099005867595169901),(1042,108312969494662),(1043,69827377725500),(1044,73753330478607133639844046),(1045,8892402627796425637969),(1046,73752592545788292178264270),(1047,1121531561642492073),(1048,32989040255012),(1049,73753035303646265017843804),(1050,74357940935341591244529842),(1051,68725651243059),(1052,40878649505574645177769134382422311078),(1053,14647183215071488213062),(1054,62128917299232),(1055,572019281593294880),(1056,382843355278901268),(1057,33854018585810625662386222),(1058,34088551882790),(1059,9445881522749001547998),(1060,2576118585124475645575046105284614),(1061,2140029502323630850052),(1062,3320792278522472734724),(1063,76171329727821077353693380),(1064,623995533130310265680113770629),(1065,42706581418405011497361002655181611177),(1066,139100905971886),(1067,50583239565348),(1068,47834460635191),(1069,105007051849766),(1070,8389402641),(1071,91812912316438),(1072,76171182117836391251017861),(1073,83016819294246),(1074,1099005867595432045),(1075,8389042226),(1076,108308070047826),(1077,73753035303651215773319304),(1078,99517816225964),(1079,1139538264241840292),(1080,46732801359908),(1081,117112149426308),(1082,121510263562405),(1083,137997098778716),(1084,508963939007643716),(1085,4058752127206357917734),(1086,74357940746170613403664532),(1087,75566866777478066511241399),(1088,1787976885586771972),(1089,69827377856604),(1090,1099005867595431973),(1091,54431530385428),(1092,76473634987712128990462130),(1093,139103322218702),(1094,53332018872373),(1095,32989040254996),(1096,139104127500494),(1097,136901614182452),(1098,140204578291884),(1099,563009333223923732),(1100,1153058410315186392),(1101,77682819084261787967070377),(1102,62128917282848),(1103,9445818464106941382829),(1104,1153058410315260088),(1105,2751643668),(1106,10133700616),(1107,77380587593326033843429396),(1108,8560329651539981877303),(1109,119988027666791615414214677),(1110,62125628530726),(1111,77380440041898041254002872),(1112,62128917102633),(1113,391851654179504150),(1114,1044959372659425413),(1115,30240126844950),(1116,609138438975003871658447847592),(1117,572010484829044791),(1118,72542264363739312596639814),(1119,9002984002601855197205),(1120,29139205685253),(1121,6509994025),(1122,47834460618805),(1123,563017029805252677),(1124,1121526065158439108),(1125,1747458235386396716),(1126,4132561614353581309996),(1127,108308070047764),(1128,6510256169),(1129,1144052860663316653),(1130,73753035303646265017598037),(1131,57179302821929),(1132,9002857885867559002276),(1133,68725651431484),(1134,1040433780048076967),(1135,32989308690452),(1136,46732935602212),(1137,57179973926953),(1138,9003056067342853505173),(1139,10804690952),(1140,563000536661000252),(1141,9003056067342383816868),(1142,9003056067342384013476),(1143,77078356133924276428005582),(1144,6510256196),(1145,990910679572709509),(1146,9002839869819446468756),(1147,1121500773102297238),(1148,139102583955577),(1149,1139538264241578148),(1150,9261373541367915528358),(1151,15436030057),(1152,69825297104947),(1153,53332153114677),(1154,53332622876704),(1155,6510329948),(1156,544997684701659216),(1157,75264635322567810335711382),(1158,6174711890),(1159,3691249671),(1160,1139538264241578153),(1161,47834460635158),(1162,633902378470275652120437309614),(1163,139102583201876),(1164,1139532216055480524),(1165,47833453879334),(1166,139103053717710),(1167,8389058613),(1168,75566940623001156706558099),(1169,127005875298344),(1170,127004800630824),(1171,9076811516241478590614),(1172,563017031214342189),(1173,828761849185075333),(1174,16912982191),(1175,130300517253180),(1176,609133602644441471966393925640),(1177,544997684566949905),(1178,57177826205734),(1179,141304358969440),(1180,9002984003701568995476),(1181,69827377668149),(1182,8389320789),(1183,68725315903541),(1184,828760196427472919),(1185,8523404687681584226503),(1186,4058752127208035762198),(1187,68725181661204),(1188,572024230469492830),(1189,1139547610023633080),(1190,9187577559523090243768),(1191,136904701427878),(1192,77077544414117043620905126),(1193,8523409190731657134287),(1194,9076811514592278274246),(1195,972895730301067411),(1196,140754200355000),(1197,9445881521099733999806),(1198,387342556859727892),(1199,8389304402),(1200,9076694401758298259591),(1201,5192920848324896149784143857320140),(1202,1144046262788087982),(1203,38387490413869084560539692),(1204,9445881440825787473975),(1205,1071984270166646959),(1206,4058752127206894788649),(1207,69827377872990),(1208,74356280566225577106915463),(1209,136904701575352),(1210,508963937061052424),(1211,77380144848943670346965168),(1212,74357498236005660521848887),(1213,5030646720749089049756153724919879),(1214,74357719596919158048481452),(1215,5172633490890096238072543470485671),(1216,1153060609606951100),(1217,9076843046387410083975),(1218,572025879736934494),(1219,119860794851527),(1220,9003056067339632058501),(1221,1022420481855627428),(1222,2140043014223769698320),(1223,1022418282630906004),(1224,75264192600716641195188359),(1225,1085494518219325606),(1226,468418346275381265),(1227,56630687973398),(1228,9076874545743393079471),(1229,77379554463065167384281233),(1230,9076626847213997645974),(1231,8523251547150365401238),(1232,4464575966839121977352),(1233,74357940935336641697374386),(1234,1080961229026295973),(1235,161084493905996),(1236,14228299911),(1237,1121500773102297223),(1238,1139534415213011092),(1239,1143983580423823413),(1240,1130522268155822230),(1241,131951059410985),(1242,77380587557297238369304789),(1243,69827377872958),(1244,77380661402831873436532908),(1245,9445881516150925017260),(1246,1130537662727880868),(1247,77380144799411771899838671),(1248,77380661434359821083877557),(1249,572019281593229374),(1250,9002857885867424759941),(1251,3136320334185749331972),(1252,508963939007627272),(1253,31131979875570177766735876),(1254,574473998380395573308752715798),(1255,604186074354929992805298602025),(1256,218256749289476),(1257,224853684822022),(1258,9408884439714182652111),(1259,574473999819390250738065793106),(1260,968371786755506323),(1261,1148557008301646014),(1262,4161200147),(1263,69825498669088),(1264,1153061709319692478),(1265,626472622282310627746025013436),(1266,1139534415213011077),(1267,3837386691973973729321),(1268,73753035303652865040760965),(1269,27179261958),(1270,140203907670151),(1271,16107118697),(1272,1067415241476603984),(1273,2751725590),(1274,567488191557648428),(1275,38083487855341226057629716),(1276,68725651243067),(1277,8389361723),(1278,9408965508355497582782),(1279,14429642884),(1280,69827176046639),(1281,69825296998447),(1282,41875712508991118107315190644476117125),(1283,69826370822199),(1284,314470621930798349222781698064),(1285,1148557009375387855),(1286,562979093835259945),(1287,9408979020803647135934),(1288,1139542110049312935),(1289,3837386676580274069545),(1290,118209782145156),(1291,247725470584791078),(1292,68725651152941),(1293,14967038078),(1294,468430992672219143),(1295,9408974517205159870566),(1296,46731995906053),(1297,1153039710563565622),(1298,1135029716073300092),(1299,77077913376038260135559344),(1300,6567824606745649446964),(1301,1783495277937410080),(1302,76473819464168312482922665),(1303,972894631259168916),(1304,69825297080375),(1305,8560248618089079537797),(1306,141295700902000),(1307,9003002018100078477460),(1308,572024229395554336),(1309,2751725588),(1310,30239321489415),(1311,468396903785209861),(1312,631425591586668718407550746814),(1313,9003002018100078084165),(1314,9261094287949012394078),(1315,999917878962077719),(1316,9076766462650871070886),(1317,3579082728199715815444),(1318,69826370846779),(1319,47832447131668),(1320,8892262985418631422092),(1321,1139528367697477686),(1322,33854018585804027250196524),(1323,68725651497020),(1324,8892375605650314944687),(1325,9408947493957323702462),(1326,9076798001594171441302),(1327,52232909922372),(1328,468430989786685476),(1329,1153060609002537147),(1330,62871780490838325389951121),(1331,109414628261896),(1332,633902378211985201893505482950),(1333,9445881518900375175340),(1334,1824027674583752780),(1335,1783495277937418316),(1336,1121517267924459668),(1337,9408961006405808742613),(1338,122610177990860),(1339,14967038156),(1340,1148536114828992690),(1341,1148557009912430780),(1342,77078245480477032680317118),(1343,9076798001593969721415),(1344,9076798001593969074199),(1345,70126220933327874010955926),(1346,9297978721614351212598),(1347,609136625549358428175966994566),(1348,122602056712224),(1349,1080995317645164735),(1350,1144052860663341242),(1351,8523395679932774531204),(1352,9445881522748665798861),(1353,1153060606586691772),(1354,119861063303365),(1355,4706088535477877643381044008779910),(1356,3837386691972967055367),(1357,255033179546539802133392408580),(1358,468430992672677956),(1359,14362148949),(1360,42374132388109497791028127430919815206),(1361,131407076188294),(1362,8389304373),(1363,30575955898485086412284305518407376966),(1364,1076479072627450006),(1365,77380661420846272550281435),(1366,180241),(1367,8560172045896539406396),(1368,8302003224201265709204),(1369,609136020532996765652402487430),(1370,74357424381469331744276614),(1371,495453140528414799),(1372,62129319985231),(1373,572019281996005438),(1374,135805256892580),(1375,139102583201896),(1376,9003096603038974386349),(1377,131952670613609),(1378,14429642806),(1379,136904701411492),(1380,9187550532977523703905),(1381,1099010816069132452),(1382,136905037242564),(1383,959367887847833733),(1384,9076770979996407218326),(1385,1121523314097315975),(1386,136905171460193),(1387,224855966539780),(1388,3468393257657849970692),(1389,1148557009912316094),(1390,62129386848273),(1391,77380587521267341637361870),(1392,7969961830873688367239),(1393,52232909922324),(1394,46734747664437),(1395,9224480056519031406770),(1396,1126036811544150194),(1397,9003002018649834406021),(1398,9187469459386929922181),(1399,6510313552),(1400,3557031958),(1401,6509994006),(1402,549493036112338997),(1403,69825901322327),(1404,74357940746170613402697736),(1405,9445881521099398504670),(1406,1153060609606951132),(1407,9445881516150522241214),(1408,544974042382540808),(1409,1067452079008948356),(1410,75566940623001157109457074),(1411,2140029502325107499012),(1412,66526292647977),(1413,9335065929974743187604),(1414,2147647505),(1415,1139533859148005463),(1416,9076770979996205965462),(1417,1121518367436087446),(1418,9445854496202495418584),(1419,53332152868884),(1420,633902378359595187678180262094),(1421,9002984002601856114836),(1422,9445854496203099398360),(1423,140754200355032),(1424,9076798002144061571207),(1425,999917878962151559),(1426,1121518367436087431),(1427,69825498636373),(1428,9076838537839242788999),(1429,9187577559523157352663),(1430,9408979023553500029150),(1431,1148557008704381135),(1432,12080816263),(1433,633902378359608698477062373582),(1434,9187577559523090243800),(1435,139104396042404),(1436,1130525566757953671),(1437,572025879736934462),(1438,77380144857966262831538351),(1439,76473561187227782035701928),(1440,57180846399558),(1441,9335151503864684380324),(1442,1135039063399170237),(1443,9187577554024525136041),(1444,101717040758837),(1445,121502545084448),(1446,81917643251765),(1447,140204713058492),(1448,609136020754362200886062203014),(1449,1108005919353659542),(1450,9076798003793396162710),(1451,1148518522240155798),(1452,1148533915738488982),(1453,1139543211977179324),(1454,7932955736241568268438),(1455,140204713058524),(1456,77077212323189069018562710),(1457,50583239294995),(1458,126457864577158),(1459,9335178535360133562461),(1460,828762948898160788),(1461,851262251578654805),(1462,100617462030484),(1463,73753035303675407981904021),(1464,118207634522244),(1465,423386197419933718),(1466,1144046262788145329),(1467,8523251547150365376678),(1468,68725181480980),(1469,9408924972660920205478),(1470,38386715538020300621275180),(1471,74357830281905344559308966),(1472,73753182904654541010337960),(1473,9408915964911037358277),(1474,968378385771675814),(1475,127006882062505),(1476,4612235519711314026566),(1477,1842018980395655174),(1478,563003285440069692),(1479,959366236768223379),(1480,131956831363177),(1481,77380587633871626241040558),(1482,9003029034199143522468),(1483,1148555907514613893),(1484,563000534513369133),(1485,131957436235919),(1486,7342659926432953974919),(1487,129757941899301),(1488,75564874335436931207626906),(1489,954875284410507429),(1490,1139538264241643693),(1491,626473226745202411854532853780),(1492,490949539357368390),(1493,27204004159657838140555282),(1494,77078208587000982171091128),(1495,9261373532570748764310),(1496,631423777755100336306609701014),(1497,9408961008055076266168),(1498,572025879535558743),(1499,1342316552),(1500,131406002446470),(1501,626473529050466816413817823404),(1502,70126220951341721758015622),(1503,1040453574210543748),(1504,1148554810352263394),(1505,9408947486809692741782),(1506,616566683636709953929399877798),(1507,8302025743299115221073),(1508,508963389251969065),(1509,15436669071),(1510,222656809050118),(1511,116561924366501),(1512,9335137996365679403184),(1513,1139547611097366716),(1514,6509895702),(1515,1153061709319430239),(1516,6912925715),(1517,1139547611097129129),(1518,468430989786751023),(1519,495453140528414807),(1520,9076811512392852226198),(1521,77078356151936474907336882),(1522,6510190624),(1523,54432000286740),(1524,4649011904371877331020),(1525,1040432131384615062),(1526,83023128215684),(1527,563017029469773901),(1528,88255421988844984502124548),(1529,1148557009912447198),(1530,563003286044188752),(1531,309519165997522238921022537734),(1532,9408852905719624155286),(1533,508963937866604583),(1534,1139534415213011140),(1535,999917878961578119),(1536,69826371084375),(1537,123709689569425),(1538,468418896635412488),(1539,8389533793),(1540,468430992672342023),(1541,1040432681274671254),(1542,9372026980360896495785),(1543,140202699505868),(1544,4990044750645151858460540009832620),(1545,17531416839961858464342022),(1546,508967238012510256),(1547,136905774579814),(1548,8389361717),(1549,563009333156831302),(1550,74357239927539943622721671),(1551,67103352950438941372235908),(1552,18135842874295424141901830),(1553,4686022496006420889679),(1554,69824827506767),(1555,12685050031),(1556,77380661420849020725223623),(1557,74357498236005668642668679),(1558,8560329705974398263431),(1559,1783478785128718412),(1560,105015642857637),(1561,9408965508355497320620),(1562,3320796782121629925382),(1563,9076870067985173766183),(1564,73753182904654543158083781),(1565,130857387352233),(1566,563003285440184340),(1567,572025878663061566),(1568,121510263562372),(1569,140203907670182),(1570,9076870068535266394247),(1571,463904850171043881),(1572,9187514498681872752846),(1573,46732801130504),(1574,83018832584712),(1575,8818584112558756855958),(1576,37783101318059662709833774),(1577,463901001746030614),(1578,67625804152854),(1579,47831507533831),(1580,139103724535895),(1581,4990076947060881318429789825417371),(1582,28715308994614063085436932),(1583,609140252142291278483858571411),(1584,9187491977934352736390),(1585,9113736524086650511524),(1586,314454301432251563378183651334),(1587,77078097897519443577839794),(1588,161082346160172),(1589,68726725238869),(1590,1112492474403037348),(1591,57177826205732),(1592,34156250045217882449068076),(1593,69827377856572),(1594,4685981958661636546615),(1595,116004651442196),(1596,572019281593335895),(1597,46733808074805),(1598,7584096348),(1599,16624611785777595736539140),(1600,77380440032886441267478624),(1601,30238717411347),(1602,572024229798355023),(1603,3099395315889243996164),(1604,1117024657037140009),(1605,68725584339012),(1606,1012672735568818532255474860078),(1607,468427692728123400),(1608,1787959290783498244),(1609,57179973910569),(1610,3837206520499544596488),(1611,9371765713852779126825),(1612,4686026980362446815276),(1613,68726725271643),(1614,68726724976693),(1615,9076653868811761819798),(1616,27203708975711765798461486),(1617,117661570228375),(1618,4169459613797343174701),(1619,508967238012370989),(1620,90715413995573),(1621,8389402718),(1622,47832446869511),(1623,4612235519711716900941),(1624,1013431976379195575),(1625,554003234286264358),(1626,4685981958661636603942),(1627,563017030140862524),(1628,4169432579004164341805),(1629,47831507435527),(1630,508963938873499696),(1631,468412297619251205),(1632,68725986926624),(1633,572025878461669447),(1634,572025877991931983),(1635,1148550411634614455),(1636,68725584339004),(1637,28715419661567706661961732),(1638,1099010815733375172),(1639,22541464928263),(1640,8389042212),(1641,39037293477908),(1642,9003096603038974582980),(1643,382843355815747604),(1644,74357498236005667501957255),(1645,56630687752233),(1646,468400752277233669),(1647,1837538475210555468),(1648,73753035303672658129092740),(1649,4021858607171692167176),(1650,131956831232041),(1651,69825297096763),(1652,140203907670214),(1653,2662693),(1654,9408695262138332397718),(1655,1783487578738401321),(1656,1639378441399410732),(1657,10847144917140509089798),(1658,9408663734191759081622),(1659,9187577559522754535620),(1660,382836208453361669),(1661,69277554835510),(1662,436896997912920086),(1663,1010193228048634083570570797104),(1664,4575283472122610491436),(1665,2231322579063310783879495375011844),(1666,1121514519011033236),(1667,609133602644441471966393999392),(1668,29140078370836),(1669,247727119852232742),(1670,4685981958661636636759),(1671,1130507972356915350),(1672,1099010816069132484),(1673,609131486839312319119939149856),(1674,633902377325937933076073472041),(1675,1315111018065862660),(1676,100615448576132),(1677,4649011904371877314631),(1678,69827377356839),(1679,15089828512194930057237),(1680,1099010815397568681),(1681,1044962120432017574),(1682,132504305901737),(1683,224855832305670),(1684,9445872513898734067886),(1685,6510272597),(1686,68727060791341),(1687,1148557009912471759),(1688,563000534983155748),(1689,66523675041828),(1690,1099005315826131108),(1691,1135006070466060309),(1692,100615448477828),(1693,47834259185671),(1694,1459212464192790532),(1695,1080962874132307989),(1696,9076811514592278274198),(1697,572024230469156911),(1698,127006747828393),(1699,6494042131851214160008),(1700,12282159236),(1701,74357129229051205103542439),(1702,47834460512276),(1703,75264524615086170844102863),(1704,122609976647877),(1705,9445881518899301171379),(1706,131406002446487),(1707,141303419248764),(1708,4685981960860726591535),(1709,9408979025202364457129),(1710,4169432591651031146543),(1711,56630687997974),(1712,508966138500735024),(1713,9408961008055076266200),(1714,623995533130310265681993105540),(1715,990910679572979859),(1716,29140346839060),(1717,1476558855),(1718,40546159950071287187096106333645897808),(1719,9003096602488681963726),(1720,5172633493308612027649046307143830),(1721,75264155684703895750516887),(1722,3136216737647807332357),(1723,74356280539203979342659716),(1724,619045283798338812550239895698),(1725,37782363340203724858834988),(1726,567488191758958631),(1727,9445818464105330507949),(1728,130300651741281),(1729,51683154124822),(1730,103909553528885),(1731,108307600080949),(1732,10804707348),(1733,255033179546521786635035754500),(1734,4169459613796068098093),(1735,72846340961463739788607638),(1736,1085491219885859022),(1737,132506252427473),(1738,57181114777617),(1739,9445881522749001294014),(1740,4990064567963310287404147288637574),(1741,4990064567963310287404147288637573),(1742,2292169807570558582705734958514182),(1743,8818399452329718177942),(1744,46732801286166),(1745,626467785914823264191076696196),(1746,626467785914823264191076696199),(1747,1139538264241578117),(1748,1148545463831945391),(1749,609140252142300296130017583282),(1750,238718270792957957),(1751,140204444541135),(1752,9335174031760842088664),(1753,116562259910788),(1754,999917328870719671),(1755,47832447229984),(1756,77077581330114942369890473),(1757,53332152868917),(1758,1080963974248079414),(1759,1080962874736451636),(1760,29139474219027),(1761,26642366473),(1762,508963937866588197),(1763,1153060609002856636),(1764,8560307184677793996933),(1765,75264340179172830230552789),(1766,626472924403049032666014458040),(1767,16980279383),(1768,1044962121438535813),(1769,9076653868810755031091),(1770,1148550411634524366),(1771,71334740861516989100040337),(1772,76473782561672966346342588),(1773,10773281390098171396133),(1774,77380144848951916751347888),(1777,9076838540037728886919),(1778,98966181159044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613238,get4 s2613238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19421fdc51107f5 0x145461647bd8f7a 0x2545d54c2d8986 0x4ac25240958832) (w 0x89c07582789757 0x2a241fc4ddf8bda 0x2c945f68b129bc3 0x379e22b832a97db)) (q (w 0x28e2082c10513b1 0x29bc51549d98256 0xc7c69e831c9473 0x37a630a8b189a7b) (w 0x37ae2ea82ef146d 0x211a548c6731521 0x183c3348b9303e2 0x2bb45f68a70908f))) (q (q (w 0x211a6f6c3a90806 0xc1a6f7c5d10ce6 0x7c42b740ef81de 0x130c28a8910860f) (w 0xa41a382f09223 0xd461a887fa8053 0x79614a81bd03c9 0x1fee05f801303b9)) (q (w 0x70c1a648c19182 0x1c8639080fe8387 0x29f6186836914f9 0xb721d9c3b31041) (w 0xb7610f824b04d2 0x25ac0f8c1f104f9 0x1c52410c5eb02e6 0xec400584c31772)))) (q (q (q (w 0xa54132824a9773 0x33842684295843e 0x130c152899f047e 0xeb42dd80090bae) (w 0x13c2051c0a30762 0x27c05182951772 0x28e2eb84c30bd6 0x9f41b580eb0619)) (q (w 0xa7c005871509e2 0x130c10f80a30b8a 0x239214ac5d70bd6 0x33404d899f0486) (w 0xa6414f829505ba 0x17ac05185c50546 0x28e2eb821f0986 0x72412780cd11c9))) (q (q (w 0x5cc0d58149099a 0x28c2eb821f0986 0x133429a8306852b 0x17140d582430cc2) (w 0x27c410827d04f2 0x28c2eb821f0136 0xa54278871506d6 0x93a04dc5eb0986)) (q (w 0x175c0a484cd0392 0x6ac0738820813f 0x130c051809b013e 0x2394495409b843e) (w 0x32051c5d7029a 0x28c6bb84f502ee 0x26c10f84c30bd6 0x6ac1da89a284f3))))) (q (q (q (q (w 0x239429a8329049e 0x1c0a684cd061a 0x310426542958bae 0x21542988bbb1bb2) (w 0x13418488210ade 0x17ac0bb871509e2 0x130c5d285d7043e 0x1cc2152c09b001a)) (q (w 0x9fc5da876d1612 0x1e6216ec75f0ece 0x1e0439d87771612 0x9e613c827f05ba) (w 0x25ac2b4830d0e29 0x2394127885502e6 0x130c1528007029a 0x1da4152c5d7043e))) (q (q (w 0xadc0d5427984f2 0xbb404f824f0a86 0xa5426884cd11ca 0x25ac0bb800d029a) (w 0x130c2f584f109de 0xa5604d85d7043e 0xb4405388551741 0xa945f1860f0ace)) (q (w 0x175c10f84c3174a 0x2e8c26642a5852a 0xed41938543109e 0x130c2f588950b8a) (w 0xa9404d85d7043e 0x27a16ec2950ab2 0x87c261814911ca 0x161425947318bae)))) (q (q (q (w 0xc9c17884cb0b06 0x17141da84250842 0x9f42058279053e 0x258402689650502) (w 0x130c2f581770e2a 0x151404d85d7043e 0x6ac04d800d052a 0x12ca3ccc73105ba)) (q (w 0x171419584250842 0xa642ad85830b0a 0x93c13c840b0a86 0x1334472828105da) (w 0x1e640a680a309a2 0x130c2f581ab05ba 0xa542a285d7043e 0x1c52051c731054a))) (q (q (w 0x5cc2b488211946 0xa5410f84c30146 0x9e62eb8ac08147 0xeac54a8cd50655) (w 0x13413e829f0b8a 0x175c10f84ed061a 0x130c52c82790356 0xa562ad85eb0146)) (q (w 0x32152c1770fd9 0x5dc15282dd916a 0x26c14a84f5054b 0xa562f580a30986) (w 0xb76006814d05b9 0x26c26182a509e1 0x1342152c5eb0146 0x17140a4809f0792)))))) (q (q (q (q (q (w 0x9f44b2866105a2 0x5dc38a804d1042 0x175c10f84c305ba 0xa942f580a30136) (w 0xb72051c2a5052a 0x2c0214ac4c30136 0xc2c66c42a580c6 0x156c2a144258bd6)) (q (w 0x93c266832b056e 0x34016882505da 0x13422c2c5d70986 0x6ac41a85850fda) (w 0x13d427781730e62 0x26c2eb821f0bd6 0x130c0518425052a 0x2dfc31885428b0b))) (q (q (w 0xebc0d585c502e6 0xbb4127832b106a 0x53426884cd11ca 0x87c2f58731001a) (w 0x109414a809b0bae 0x28c2c283050986 0x1e4c22688968137 0x134c30880ab0a4e)) (q (w 0x316c178832b0152 0xec42e28771060a 0x26c288830b001a 0x175c2f584c3043e) (w 0x14f4168861a8147 0xa56193829f0a82 0xa542c2cc3109a5 0x1c562eb86110656)))) (q (q (q (w 0x28c398c2430151 0x13a46ef83270856 0xc2c00683b10b8a 0x17ac261821f0136) (w 0x52426940a38bae 0x186c14a82d7112a 0xb7c38a80a30656 0x2d742e2829f054a)) (q (w 0x17ac00680eb0762 0xbcc2eb821f0986 0x1cd4182830b09d2 0x144428987910a2a) (w 0xebc19540a38136 0xb445cb85410b8a 0xb7c2698a4905ae 0x87c26185eb054a))) (q (q (w 0xc1427482f30bae 0x1cd42898791029a 0x1c5604d85150a22 0x1e66293844d1105) (w 0x1e5415282df09a6 0x175c26187930e2a 0x144c3c8814d05e6 0x26c28a85110e6a)) (q (w 0x1cd61d788888e2b 0x1e4619582ed1685 0x28c0a687150e6a 0x87c26185eb0ee2) (w 0xc1404d85110bae 0x175c0a687908147 0x194452f86e88e2b 0xddc152873b1b86))))) (q (q (q (q (w 0x1cda3c8c31d0636 0x24416f879111ae 0x14f415f86030b0a 0x2d742e28be3065a) (w 0x3407583b10656 0x130c2f587350e2a 0x144c27d85d7043e 0x26c27482f30a2a)) (q (w 0x161605183050616 0x1c82444c0ab1b11 0x2ac00f888903ce 0x72c2a0833f049e) (w 0x53417684d30d36 0x3ac1f9800d0b8a 0x17ac13a827d01aa 0x14542eb821f0986))) (q (q (w 0xc2c04d84e90a22 0x150421841e78b0a 0xbb4269433f83ce 0x2d5a390c5d7029a) (w 0x186c6ef821f04ce 0x341d885c5053e 0x130c2f5833f0e42 0x26c27485d7043e)) (q (w 0x79c2c283270616 0xb45a284d283cf 0x35dc0a6892b138a 0x87c26185eb1bbe) (w 0x26c27485110bae 0xcfe56e8724805b 0xdcc18d47218262 0x103c34287210972)))) (q (q (q (w 0x109c524826707f2 0xb7c2e286150846 0x53419584d3075e 0x175c10f84c30bd6) (w 0xbcc289851109f6 0x28c182809b09d2 0x1c862c281e7005a 0xec462d873109a5)) (q (w 0x17ac390800d05e2 0xc2c2eb821f0986 0xb62c281e7005a 0x1b363c886cd0785) (w 0xdcc18c88e70971 0x1ce422686208e43 0x1b3439088e28e63 0x180c30a86850e62))) (q (q (w 0x123c3b3840f057e 0x2745ae85c50766 0x24407583b10656 0x1ca204ec0ab043e) (w 0x49c1b98721011e 0x28ec47188b1054a 0x109c342873106f2 0x171430186150846)) (q (w 0xcac00f83af0ece 0x93c055809d001a 0x72c2a18b45037e 0x79c0168527098e) (w 0x175c10f84c30bd6 0x144428a851309f6 0xc2c04d84e905e6 0x1d742c280a3060a))))))) (q (q (q (q (q (q (w 0x26c27d8a9e805b 0x34e2016c75d005a 0x524218827d009a 0x1d9204ec21f029a) (w 0x592051c09b0a22 0x1b5c17480010036 0x59635e86b90d5e 0x149c04ec09d09a5)) (q (w 0xdf41bb81651836 0x18c15282df11c6 0x1cb448b875f0ed2 0x135c12980a30ece) (w 0x144c27d85d70986 0x26c27482f30a2a 0x59601683b70bd6 0x14c21183490655))) (q (q (w 0x2720f3c5d71bd6 0x2d7462d82eb052a 0x79c00680eb171e 0xc141d487f90b8a) (w 0x13a401681650616 0x175c10f84c30bd6 0x125c30d402d8136 0xea417583d908ba)) (q (w 0xffc2158a750856 0xb40758b8f18be 0x130c10f83a90b8a 0x2d1204ec5d70bd6) (w 0x14c127862f0692 0x5962eb8deb029a 0x2d741b7865f060d 0x3cc0bb83ff09f2)))) (q (q (q (w 0x33c0b241e78bd6 0x34066809c82cb 0xea42e281e702ca 0x175c10f84c30bd6) (w 0x276016809b0a22 0x175c0a482b9049d 0x25f40b981f082cb 0xb410f85eb0356)) (q (w 0x10bc312876883cf 0x23c19f876483e3 0x7c46b384af0962 0x159424c866b0d16) (w 0x134c16f8a9505b2 0x7240de81c700d2 0x594127861b054e 0x317c21581e70292))) (q (q (w 0x144427d821f171e 0x2404d85150a26 0x248430180cd0016 0x23e26185eb0bae) (w 0x6f614c8c110355 0x2542047c0e7011d 0x3b45ab41c78c2e 0x724029800d02ee)) (q (w 0x87c2618149049e 0x15ba0f8c08f0bae 0x2e0a14ac61b0652 0x5dc27c82950c2a) (w 0x72434d8053001a 0x6940d38149049e 0x175c10f84c30bd6 0x23c016809b0a22))))) (q (q (q (q (w 0xc9c5028d188393 0x171404781e70c36 0x175c2f584c3043e 0x346219fc09b0a26) (w 0x93c13e83b3829a 0x71c19f8299053e 0x87c2e2808f005a 0x71e2eb85eb0986)) (q (w 0x25f414c87ed049d 0x7240e384e702ee 0x1714047802d0136 0x175c2f584c3043e) (w 0xcac22e83d8838f 0x25f40d58569152a 0x71c308861302ca 0x130c10f85c5005a))) (q (q (w 0x92a0e3c5d70bd6 0x17140e388f5037a 0x175c10f84c30bd6 0x122419541bd805a) (w 0x71e1d5823f057a 0x15a40e383b3049d 0x25f40f381ab1332 0x175c10f84c30bd6)) (q (w 0x71e0de808f005a 0x72604d85130ecd 0x1daa125c5eb04f5 0x47c245876918e6) (w 0x149c1d583250e2a 0x4c41278297054e 0x5341a5803100d6 0x274289840d0a2a)))) (q (q (q (w 0x34029834907a6 0x6f4047821f0496 0x26c17585d70986 0x44c088892e8063) (w 0x3408080ff00a6 0x10c467a824b01aa 0x87c0d381a90ade 0xc9404785110bae)) (q (w 0xb426185eb09f2 0x26c28a872d00c6 0x6940f8856e80d7 0x2afc3b4806b038e) (w 0x27404d851109f6 0x130c2f584f9064a 0x5245ca406b805a 0xb4412541bd8bae))) (q (q (w 0x5dc27c81f18ade 0x26c288821f0bd6 0x71c0d48325005a 0x9ee26182eb037a) (w 0x10c4018826900d5 0x9ec006892b0392 0x6f4047821f038e 0x7c2018c4c305d6)) (q (w 0x79a035c21f0352 0x5dc27c806b01da 0x17ac01880cf001a 0x23c016809b0a22) (w 0x130c17581bd064a 0x1984582832a8063 0x1da44db876b0aca 0xafc2a28767157e)))))) (q (q (q (q (q (w 0xc427d85d7043e 0x130c2f5817709f2 0x26c289809d005a 0xcaa035c21f0496) (w 0x71a04ec56518ce 0x2814127853f056e 0x34067814d00a6 0x87c261803100d6)) (q (w 0x23c04d85130bae 0x10ac5fc861a8063 0x2a42e2840f0546 0x17ac07583b112ae) (w 0x144c2eb821f0986 0x14e018802d0136 0x1d7a035c0bd16f1 0xc43ae809901e2))) (q (q (w 0x3672047c09b09f6 0x340f38033051e 0x94c09a814d0292 0x2a604d84fb09ae) (w 0xc43ae82a700d5 0x14c054824e838f 0x2643af85d7043e 0x18c27d80310eba)) (q (w 0x26c28a872d038e 0x14e3b480a3011e 0x251c3b0839b17c1 0x14c0558a3b0256) (w 0x1454396802d0bd6 0x1d7404c875f0ed2 0x23c04d84fb0062 0xae454981bc80a7)))) (q (q (q (w 0x12a424081e70656 0x17141ff840f0c26 0x2afc39a83b112ae 0xb401881c9011e) (w 0x14c04d84fb0a26 0x17ac261821f0bae 0x13e4183827c8147 0x1cd438a800d02ee)) (q (w 0xb40e4808f157e 0x14c04d84fb0a22 0x17ac261821f0bae 0x12ac32140a98146) (w 0x14fc21841bd8c7a 0x15a413e8855037a 0xffc2dd821f09ce 0x2a424083f70bd6))) (q (q (w 0x175c029808f157e 0x72404d84fb005a 0x18c4d98186838f 0x1ec1c6808883cf) (w 0x7c40f3872c83e3 0x93c1078025003e 0x340de814d0a7e 0x5440b9817710aa)) (q (w 0xfdc2dd81c709f2 0x23c55f848107fe 0x144428a802d0392 0x175c029809b09f6) (w 0x28c2f584c3043e 0x117c69440258152 0x26c455484f902e6 0xc940128689081e))))) (q (q (q (q (w 0x23c55f87350152 0x144c01680310392 0x14c04d84fb0a22 0x17ac261821f0bae) (w 0x13e4331827c804b 0x124c38a800d02ee 0x7240478abf0e6a 0x14c04d84fb005a)) (q (w 0x17ac261821f0bae 0x592054c0250146 0x2cbc168871501a6 0x2a41fb840f13b6) (w 0x2afc39a80a3004a 0xc402981c9011e 0x26c27d8513005a 0x130c2f5821f0bae))) (q (q (w 0x2d5c16c8d52804b 0xb622b834d095e 0xffc331828d04e5 0x253c016840d0752) (w 0x9c0bb85eb09f2 0x942ea84c309a6 0x198413e4027970e 0x2a54013402d8b8a)) (q (w 0x9e00680ed0656 0x103c146880917f1 0x2a943b440318816 0x3b4013803080a7) (w 0x5dc4a78b87004a 0x8941254027801a 0x9c2a081ab05a2 0x130c2f584f90ace)))) (q (q (q (w 0x9e006832b02ee 0x6aa018ca950995 0x34d46d481410e36 0x1f72047c5eb0a2a) (w 0x175454a808f051a 0xc2c02680250816 0x9844ad409b82ee 0xed44ac802d0b7a)) (q (w 0x101c33c851309d6 0x130c2f5809b0b92 0x9c026830b02ee 0x2c0c566409b801a) (w 0x242c54a80a3958e 0x26c20684090b92 0x9c026830b004a 0x322439b4027801a))) (q (q (w 0x1754018409b9586 0x2a62d78b568063 0x34e02681770fb9 0x9406980a30519) (w 0x1db445887708147 0xe044ca40d38e5e 0x1cac3a187230a1a 0x34c1ce8ae50e8e)) (q (w 0x358c0dd80890ebe 0x130c14685c90a26 0xd1419d82df004a 0x5dc05187dd068e) (w 0xc2c17980270656 0x34024804d008a 0x2265988a2e808b 0xb4414685411599)))))))) (q (q (q (q (q (q (q (w 0x2a54044827d1aee 0x5dc01285eb008a 0x3402680270656 0x175454a808e808b) (w 0x13340a085f08113 0x23c0168345044a 0x30ec28a84c30bd6 0x11404483b50152)) (q (w 0xcac0bb830b009a 0xd1c566402d801a 0x6a430d40458696 0x11446f3408992ca) (w 0x28e05d8bb6811f 0x2a62b58c570d25 0x14c46888875166d 0x6ee2d18d3a81a7))) (q (q (w 0x2f0a0dec5d515cd 0x33cc12e41c78bca 0xccc5d441c984b6 0x25ba0f8cb411106) (w 0x36c2125c79f03be 0x14546e842618b8e 0xa3e2428cb084f7 0xd7a082c2290209)) (q (w 0x19fc1ed429f8262 0xaf633f84c48547 0xe4a19dc0cf1465 0xebc60e433f8a22) (w 0xd2e2e48cf6868f 0x1ea21afc3a91561 0x173c59f438d8926 0xece22a89b48727)))) (q (q (q (w 0x6621ecc5c90f91 0x12645b041998ce2 0x10362d88a2c87b7 0xf2a20fc305083d) (w 0x13fc68643cb8a0e 0x109e282896c8847 0x21a215c4c31789 0xbd467e40878bba)) (q (w 0x117e2838a6088bb 0x3702244c5d31381 0x14041c3448f815e 0x12662f58838870f) (w 0x1e321bcc17f06f1 0x140c3aa44ab8a06 0x3546e985a4895f 0x18144db8913057e))) (q (q (w 0x34946c744c5873a 0x200c48982df01aa 0xbcc0b6809909f6 0x2fbc37544c7970e) (w 0x11cc6008605098a 0x22e21f0c39d07c2 0x139e2c884f103c6 0x13e633d86151555)) (q (w 0x133a07ac69301e9 0x16160a28b6d0f42 0x1614153852718e5 0xb444dc4585821e) (w 0x2ac5b68d368be3 0x17c62f385f08c7b 0x16e444a81e309e1 0x364c44f465f8bc6))))) (q (q (q (q (w 0x19ec27d855909f2 0x1f0c13586688cc7 0x11f40ca819b02fa 0x1c19580230c2a) (w 0x165c1c5839105e2 0x82429a8d250282 0x13ec0d286630e66 0x122c2f8426b8cf6)) (q (w 0xedc04c826b0cf6 0x198e33d89ba8b2f 0x122c33d87d70cd5 0x1a2604c83b704d6) (w 0x2641db826b0fad 0x51447087448d37 0x12bc39986af826a 0xedc13586630b2e))) (q (q (w 0x2a5a366c0990916 0xbc40118587000e 0x16cc3668abd099a 0x13ec34d89b90b4e) (w 0x198c39985970cf6 0x2641db826b0916 0x12ca2c3c6890ac2 0xe441ee85ef0816)) (q (w 0xedc24585870cf6 0xd0c35784ce8817 0x12bc2c385330816 0x165c24586630e66) (w 0x26427d83b704d6 0xd0e284879284d7 0x2a946df88691a89 0x11345c885ef0136)))) (q (q (q (w 0x8741ce809b8686 0x1692135c09904d6 0x87404d43438dd6 0x338204dc39d0132) (w 0x130c2eb8d45028a 0xbcc2a284c48817 0x13165c38c3b0bd6 0xc8c61a8b8b1005)) (q (w 0x275c5f78cc508e2 0x167404c84fb073a 0x18f42634587842e 0x8742c38759098f) (w 0x131a2c3c16f0066 0x17ac179854507c2 0x135c10e8b871876 0x275c23886e487c3))) (q (q (w 0x2fbc2d286f3184a 0x161c1f087590c0a 0x13ec1ce821d0ed6 0x5bc26b809b0132) (w 0xc424880287c3 0x309410986b51a3e 0xb8446244c7873a 0x1bb457a860b0646)) (q (w 0xcc1ce8c25098e 0x9ac1f084d702fe 0x200a1f0c26b135e 0x86c14e8c35018e) (w 0xc8c37984c50e7a 0x309423886e50686 0x1d243028bef13ae 0x5bc20583e10e96)))))) (q (q (q (q (q (w 0x13ec1ce821d076e 0x1c26b826b0132 0x111404c40338066 0x1ef4238832287c3) (w 0xcc1f044c58e32 0x1a340dc88ca8067 0x31c05a88830c4a 0x30d2063c605089a)) (q (w 0x10dc4898343012e 0xe7440183bf0626 0x244a04bc09917de 0x25a17dc0dd05f6) (w 0x25e1ce8cc50c0a 0x135c04b8d270989 0x18145f7839d198a 0xd0e17d809b0ae6))) (q (q (w 0xc4c06080b101e9 0x1d6c3a08d4d05ea 0x143c1a1873b177a 0x26427d839d07ba) (w 0xbec261803304d6 0x2c666f84c48067 0xce10e80330ed1 0x2fbc69d80c7012d)) (q (w 0x874255839d0c0a 0x26428180330302 0x25e135809b0ae6 0x12bc2c28aa50e89) (w 0xe7427d8733012e 0x9ac0c0821d0956 0x3232019c0330132 0x189204bc3230c0a)))) (q (q (q (w 0x10f204dc6070826 0xcc3af40c786f6 0x1d9c135c75d01eb 0xc4e50b818285f7) (w 0xd2c1958309067d 0x2c8219fc5dd0986 0x139a1a1c5e50906 0x17a40a681451b66)) (q (w 0x14446888acb0986 0x1474595434b8bae 0xf861428b4686f7 0x10f610e801d0edd) (w 0x1f32255c52f0af5 0x2ce45a844af95c6 0x13162dd85b1064a 0x209a263c3571985))) (q (q (w 0x25ba273c1110226 0x6aa1aac35506a6 0x16162e082251a42 0x161e0eb81df09c5) (w 0x2b3225bc4b70839 0x159c44a45978692 0x198e0258c4e8c7b 0x1a2623884731869)) (q (w 0x7ba34dc28f0eb1 0x136c3f346af861a 0x1ad606f87cf08da 0x359224cc16d0931) (w 0x7bc5438325000e 0x124433446cd8986 0xa042fe46eb8c2a 0x1b402481f48ddb))))) (q (q (q (q (w 0x10d2024c51102ea 0x1a4c14e81f5985e 0xe7c1d08c34886b 0x2062379c3c3077e) (w 0x27ac6414719843e 0x16162d785848e37 0xc7a391c46d0495 0x1c4c35e8dc3180a)) (q (w 0xa922abc5570e22 0x55426f46bd85be 0x82c103454b8a96 0x82e2e4837a840f) (w 0x2e1a1bdc5ad096d 0x191c129808707e2 0xfc61ba84a4810f 0x1c3c191852d18d5))) (q (q (w 0x1c4e2ea8aca896f 0x2bba394c50f11c5 0x1c74195472b888e 0x1c762ac84f90cf6) (w 0x1cc60d5889510fd 0x1f2399c5410061 0x13b4337407d81e2 0x183c34544ed87fe)) (q (w 0x73601481cc8e6f 0x138a39cc5cf108d 0x188239dc1d103aa 0x1cf622184a10666) (w 0x26123a1c40f07ed 0x2a04270474588ca 0x168c1cd859f04ba 0xb0410c82928e8f)))) (q (q (q (w 0x1ad45b942198c1a 0x10c0be429389b2 0x136602d832082fb 0x37a235ac0db1ad5) (w 0x6cc4c647498652 0xf020d9c57b0afe 0x54c189474b938e 0x1e4619a88c68627)) (q (w 0x1e8623e84870655 0x28e23d4c127023d 0x144413c47bd991e 0x185433442798986) (w 0x6ec07147c38bc6 0x2e44e889f281c7 0x18c09587bd1476 0x262c5b782468377))) (q (q (w 0x1a0440647bd8bb2 0x89c075827c8f93 0x9f62f58c2d001a 0x1cfa2f5c5d51add) (w 0x86c63f47e7804a 0x359c575800c8437 0x1f541e147ed8bb2 0x15c62b8858e901b)) (q (w 0x31940ee80f70309 0x314c16080d701b6 0x7822c7c159108a 0x7642a9815d17ba) (w 0xaac4fc415d8586 0x78647e866e83b3 0x1ee412e81d71b15 0x12345aa45538426))))))) (q (q (q (q (q (q (w 0x36c62e48198bca 0xe841cf8015065e 0x241407e84a70206 0x110405e868f11e2) (w 0x111c41b468f8256 0x1e4c41bc8670566 0x212624a8db49073 0x31ca2f8c4830be1)) (q (w 0xcc3bb48698566 0x149c5cf48758f02 0x10c020827290ff 0x10e0db82368083) (w 0x1dea444c2b118e6 0x2c3c3bc443d887a 0x13341758542918f 0x144c26185c9158e))) (q (q (w 0x10340698afc9197 0x34c1ec440d9222 0x13340a68b8081a7 0xc94427854305e2) (w 0x13bc0d28175061a 0x235e26188b909e2 0x31840f9804d0245 0x23d61b58965060e)) (q (w 0x34a205c5130815 0x161424c40d38b92 0x130c2898a590506 0x5dc5ce8ad28933) (w 0x218417785968b0b 0x165e28984c31b92 0x23f611980af1841 0x177449085970019)))) (q (q (q (w 0x242a482c4c30b92 0x17d43e1490b9ae6 0x124616c87dd0922 0x19a2495c5431701) (w 0xfb41f482770bea 0x1cc444a82d10b86 0x130c2e485dd1b52 0xd9c1cb43e98a26)) (q (w 0xfb66d48730872f 0x2e1c48580870df5 0x1724141816d1022 0x29ea043c5130986) (w 0xfa447d853f0382 0x70628984c30fb2 0x2f4a37dc2691551 0xe4e0128bdb0726))) (q (q (w 0x6ac29982251b55 0x36cc2c642259702 0x89429a814b1192 0x177458f84091066) (w 0x144c52c80250b92 0x1dac1c987690c0a 0x2ba2112c4c31782 0x109441282270762)) (q (w 0x1d7a2c6c5130986 0xc9c30d858d176a 0x2e0401782f1034e 0x8942c188c9099a) (w 0x156c2a2849b0b92 0x2f043b585131592 0x1da421f80250986 0x2042017c75d0726))))) (q (q (q (q (w 0x11b465542258932 0x1da4201875f0933 0x130c5e0876b0c6a 0x10941eb882491f7) (w 0x133417784990ebe 0x23ec58f85831192 0xbc31a85eb0ed2 0x17245e0876b0ab6)) (q (w 0x144c2618ac9044a 0x844433402f8e9a 0x5dc569804d19da 0x2c7c32e8655120a) (w 0x9462c873f0ed2 0x17ae28984c31592 0x13d41778151100d 0x24842c2830d001a))) (q (q (w 0x177432e86550bea 0x143428984c30b92 0x17439245859b5e 0x221402289a50232) (w 0xf1443088b50042 0x24845748669001a 0x17244148da90a1a 0xc3427a826504c6)) (q (w 0x16144ac85dd1b5e 0x126c043872d00c6 0x144c2618ac90eca 0x1854399832a8043) (w 0x1342484045912a 0x1c0bb8ad3004e 0x17ac02289210042 0x17242ee8daf1b52)))) (q (q (q (w 0x130c0128c5907ba 0x15145da876b0a26 0x1da428984c31592 0x1d72010c02518b2) (w 0x94013c73f00a6 0x860128c590042 0x1da4464843f119d 0x15bc1f481c10a82)) (q (w 0x30c2618ac9064a 0x843af80250e7e 0x166c419405d8a26 0x10fc16f814b077a) (w 0x1d743b4884f1aca 0x4646d38da28233 0x4644f88b808233 0x130c564854500ba))) (q (q (w 0x143401283810eba 0x144c043872d0eca 0x1cb42868d6d0b92 0x151401280870702) (w 0x144c3b284c31592 0x14342bd405d8b92 0x7065c085270702 0x1d942a284c3034a)) (q (w 0x70439644918e5a 0x133432a858c8383 0xc942a0856f1192 0x2c7c24881c10232) (w 0x1514012805d1022 0x1d7c3b284c31592 0x144c3a6802f0042 0x1f64482405d8b92)))))) (q (q (q (q (q (w 0x107c248856f008a 0x17420183a91022 0x1724010875f084a 0x130c564874d004a) (w 0x1aba010c02f0a26 0x7140a78325000e 0x17745668ac7109e 0xbe28984c30b92)) (q (w 0x1d82022caa50ed9 0x2a943ae405d880a 0x53c01580268233 0x945668ac7038a) (w 0x19fc2028398804f 0x2b3429e832b0ec2 0xfda013c027060a 0x2c7c4b9865b04d2))) (q (q (w 0x177427784f507d2 0x25ca015c4c30a26 0xac0f7805d0df6 0x71401384f509de) (w 0x130c2ee8acd158e 0x350434340278a26 0xbb4195402b8e6a 0x69c3e2861a8383)) (q (w 0xec41a285c51702 0x2a540e0800d05e2 0x2c7c4b982630056 0x9c01285c9084a) (w 0xc1427584f101e2 0x130c28985dd09de 0x19544b2402b80ba 0x2e042c681a51362)))) (q (q (q (w 0x144c26185c9099a 0xcaa1f4cb1f004a 0x2aa41f4834516a6 0x9c078802b00ba) (w 0x9e3a680210bba 0x24142e280a70249 0x98c132836f06e2 0x10ac2b7829515a6)) (q (w 0xae0d281a712ca 0x17242ee867f1256 0x9428989730986 0x316434340a7963e) (w 0xd1405343e98ef2 0x29c0158b80814f 0x17242ee83e90cfe 0x144c4b98b1f0986))) (q (q (w 0xae58f8937004a 0xac1348d55129d 0xfb4017402b92e6 0x213c2cb8327076a) (w 0x2428984c30b92 0x9456681c5029e 0x19fc3bc40a7958e 0x246b2414f98b2)) (q (w 0x186c2e28905076a 0xc94194892b034e 0x13ac0bb8263061a 0x29c01584f109de) (w 0x177458f8973029e 0x9428984c30b92 0x256425881228057 0x29e131826f04da))))) (q (q (q (q (w 0x69c1da861b0b8a 0xda4178892b0012 0xbc192832906da 0x942e4840718c2) (w 0x144c278817709de 0x2ba20e2c4c30bba 0xf14495826d91a6 0x1a5401783250652)) (q (w 0x144c26185c90bba 0x1a1c6408263008a 0xac2e484d7038a 0x5dc27780250e7e) (w 0x130c2ee851309e2 0x5de1b58c60808b 0xa541da80a715d1 0x24ac6b281a70012))) (q (q (w 0xc94194836f06e2 0x177427a81ef02e6 0x9428984c30b92 0xd1449540a7880e) (w 0x29c4b281a51702 0x144c26185c9005e 0xd1401740a7804a 0x25940d28b811256)) (q (w 0xbe28984c30b92 0xa543b683c50b89 0x24ac16f81a7118a 0x5cc1318325109e) (w 0x320401784f503de 0x135c02280a70d0e 0x144c26185c90bba 0x9439f87690056)))) (q (q (q (w 0x3594193802c805f 0x17240bb800b000e 0x144c26184eb1b5e 0x11f43e1402d880e) (w 0x18c2868184808b 0x1dc469f8802814f 0x29c462872e82e7 0xb7c09a81730e7e)) (q (w 0x22542a088c9099a 0x19e420385c90cd2 0x994022832b0916 0x19e401684f502a2) (w 0x36bc6d487611766 0x130c2e485dd005e 0x84013802b0a26 0x9c3af874d004a))) (q (q (w 0xac62c875e8057 0x9e3a68025004e 0x9841ec8dcb0725 0x144c261867d0a62) (w 0xb620387608057 0x1cfc3ae893f0ebd 0x1da40128761080a 0x2ba2012c02d0056)) (q (w 0x1d82015c6190842 0x9c2e48025166a 0x21a010c0210e9a 0x863a68021044a) (w 0x12a012c341072d 0x12044a983f70b7e 0x3544f94027860a 0x1161c0802f9bc2))))))))) (q (q (q (q (q (q (q (q (w 0x21e2ad830500d9 0x82053c5cd0dd9 0xc946d24173923e 0x130c4b2856f150e) (w 0x171c33f8b1482ef 0x8962e683e0838b 0x98e11180cd049d 0xba132c4671b05)) (q (w 0x160c266402f8256 0xea420183d084df 0x2d143de42958b96 0x130c2668ac705d6) (w 0x214420543418b9a 0xda62f9851b0986 0x2b6a1c9c497177d 0x171c24687350536))) (q (q (w 0x184c1148ae88537 0xf1600482f0872f 0x23740d5808b09e1 0x17fc2e682868117) (w 0x145c0108253166a 0x86c12f43d18d06 0x15bc45c421b84b6 0x15a40bb425b834a)) (q (w 0x8412985dd1b5e 0x21b432c41778a26 0x23b456343d98ace 0xfa61538b8c87c3) (w 0x24321f6c671108d 0x33c479440b885e 0x1a1a210cd67001a 0x2ba426686290b06)))) (q (q (q (w 0xf5411e82430cb2 0x17742e685fd162a 0x2a5419f44678986 0xf24264433f8ab6) (w 0x90c56344918b86 0x124432143d387a6 0x2740d58687056e 0xf4c1e482eb013e)) (q (w 0x16ec2e183ab067e 0x15b44a7817508ce 0x144c2fe8b150986 0x5d621085cd0bba) (w 0xeac4b98a9507a5 0xcfe21081750612 0x130c289846709e1 0x10840ba804f067e))) (q (q (w 0x90c46541758bba 0x10ac1d581a507aa 0xb74184804f152a 0x173459a8d670986) (w 0x144c0e2897307a6 0x8f413688ca809f 0x25cc2e683d50486 0x6260fe8188847b)) (q (w 0x1d9439280630a1a 0x232c09a80770e5a 0x170c1e4809f041e 0xca46f18367047a) (w 0x358c02781ef0ada 0xf4c1758983038a 0x130c28982dd12e6 0x2cd41128d670bba))))) (q (q (q (q (w 0x13e39f85cd02ea 0x22e457481a91519 0x17740068d990446 0x144c261802104a6) (w 0x3114184866280ef 0xf1c54a895300ee 0x130c2898597109e 0x94c2ee8679095a)) (q (w 0x173459a82250042 0x2c7c22c845708a2 0x6f20bac76100ef 0x2b3426683c70476) (w 0x17342ee862b0c66 0xc2107c5130986 0xf6404e83ab0692 0x27626181490476))) (q (q (w 0x1d94031850d1391 0x177404e8ac705be 0x5d456a85130b9a 0x83c03b868708c2) (w 0x276112872d163e 0xc40d5823b0055 0x17342ae85831596 0xae13c84c30a2e)) (q (w 0xac0bacad50ec1 0x2741308b1d08c2 0x13c03b85cd12e6 0x366c6b2402b8e7e) (w 0x1d72027c4c311ae 0x1d7c01587611a56 0x2766e7875e80ef 0x1b32107c02b0eb9)))) (q (q (q (w 0x94c2ee885905e6 0x17346b182250042 0x144c03b81c50e7e 0x1de3af820f0056) (w 0x2b1a0e2c04b07ed 0x2a3c107c14d0382 0x1cb211ecdaf1032 0xb7c01181170e02)) (q (w 0x2b1c00681cb037e 0x19640a48223099a 0x8f418583f307b2 0x13ac414865b038a) (w 0x8942ee86791b5e 0x173458a802104a6 0x22445c41178986 0x88c1d88ae90cae))) (q (q (w 0x3504107800d183e 0x94c01385cd162a 0x26442ee82250042 0x6a445c41c58986) (w 0xc9c57480890c36 0x130c0068d650446 0x8412985cd0d9a 0x96c2a141cb8bba)) (q (w 0x53410784cd064e 0x26440e283f30396 0x45c34386cd004e 0x8412985dd0986) (w 0xac2e68b15044a 0x9e03b873f0a26 0xba08bc60b0f99 0x12c554402f875e)))))) (q (q (q (q (q (w 0x11945d5404b860a 0xbc0258715177e 0x1cb43b28ad50702 0x9c33f84c30ec2) (w 0x17742898b1500ee 0x8942e6802104a6 0xf443b040278e7e 0x23443ae402f844a)) (q (w 0x894017872d0097 0x9e013802b0e7e 0x1da43af893d0eb9 0x2534341828501a6) (w 0x9c204873f0b9a 0x144c26183e08057 0x18f404486cc805f 0xbc0a4823b15d2))) (q (q (w 0x17340278327076a 0x130c1428d990016 0x177401082530a26 0x116c11f8640809f) (w 0xcaa03bc86f0a7a 0xb3431f85690c22 0x114c3178d788113 0x2b3411d823f0112)) (q (w 0x2e9403b82f1158e 0x36640058007009e 0x130c2e6802104a6 0x1e14285130bba) (w 0x17d4003809d11ad 0x144c14280270812 0x1cfc2e6802104a6 0x23d446b40078bba)))) (q (q (q (w 0x12c425483690d9a 0x1c4ac8bb30cfe 0x94c2ee84090056 0x9c39f85cd0042) (w 0x1e013805d0a26 0xae3b084050ebd 0x1a027c4c310a5 0x2b52003c027005a)) (q (w 0x1734261814504de 0x177439f8801000e 0x2f54003405d8a36 0x40203bc02101be) (w 0x4ac26b80031b86 0x1ac401080df000e 0x11743f58be50dd2 0x4ac01080df00ee))) (q (q (w 0x1a001c75f000e 0x9c00184030096 0x12e02e80038e5a 0x130c027889b0811) (w 0x126c01385cd0d0e 0x1cfc4008285000e 0x12c001851b0bba 0x5141a08368800f)) (q (w 0x1cfc4008285004e 0x1c6ad851b0bba 0x1cfc001851b0096 0x1e2a68c508007) (w 0x28f45108d271921 0x211c29e87a0804f 0x130c61c8acc8097 0x18440de404f8a26))))) (q (q (q (q (w 0x2244018405d8756 0x176115805d0063 0x1d7a03bc3ad072d 0x226001822d01f2) (w 0xfbc29f88dd129d 0xc9c405804f1b46 0x130c04484030b8e 0x2405285c30a26)) (q (w 0x94c001822d0456 0xfbc09240098042 0x15bc18381ef03e6 0x24195853d0f76) (w 0x1774052822b0142 0x84001822d04a6 0x2b5428984c30112 0x13e478875c8013))) (q (q (w 0xcac29e8acd05be 0x100c2ee80090e6a 0x2604484c30b8e 0x10bc0a6cc7d0ec9) (w 0x103406940098012 0x22420185c70cfa 0x34c004876081a7 0xcaa004c089080a)) (q (w 0x22e429e856f0536 0x8412985dd1702 0x130c2e38003045a 0x69e0d481a70a26) (w 0x177414d856f02e9 0x240d484c3080a 0xe5a0bac08901a6 0xbc0a3800d0762)))) (q (q (q (w 0x69c61681750656 0x34c04485c70012 0xb7c02787608013 0xec40068147158e) (w 0x250c2778177185a 0x144c26185dd080a 0xc11680890806 0xffa027c0d30012)) (q (w 0x5441b7804f10c6 0x244a1894f09de 0x84c2ee84c30a26 0x100c20280210006) (w 0x146c14340098112 0x94c2ee8b150bf6 0x171c001822d0042 0xf5c54a404f8012))) (q (q (w 0x9ec044c295001a 0x107c143891d185a 0xea4261851312e6 0x84129804f029e) (w 0x34e0048003045a 0xc340d4800b00b9 0x17626181ef0ade 0x6ac0b780770019)) (q (w 0x177402e85690776 0xc116802104a6 0x144c261800904c2 0x22202ec27b1222) (w 0xea420f8c2d123a 0x2b54143827b00ba 0x19c4261851312e6 0x8412980d3009e))))))) (q (q (q (q (q (q (w 0x1d740048003045a 0x253c06a885e80bb 0x8410983051552 0xba03bc0090006) (w 0x341db83c51952 0x62c2e38b7513d2 0x17456a807703de 0x130c28985dd0fb2)) (q (w 0x841298287185a 0x9844b98003045a 0x2845a9402f8012 0x14f4314832b15d2) (w 0x341d8802f159a 0x7bc5ba818b13d2 0x171c2ee8c2d00ee 0x1f6456a84c304c2))) (q (q (w 0x94c58f82870a26 0x25cc001822d0042 0x8b407c875f0012 0x2602787c50006) (w 0x243b481730005 0x1aec4558a4e8007 0x84c06f825d02a6 0x19aa004c213141a)) (q (w 0x19e42ed866909ca 0xdea010c483080a 0xbe2d4841d1852 0x1994192836712c5) (w 0x31c2027c7491632 0x1762be85810662 0x1de1d880e907f1 0x17da044c91f0e99)))) (q (q (q (w 0x2552050c5c70cfe 0x14743e940d38bbe 0x176c23e8748829f 0x28042bf41738006) (w 0x1a6435487ca82eb 0x62e6a88dec82ef 0x1cfa0d3c2ef1271 0x2fc07f41c5938a)) (q (w 0xb0c04b41cb80b6 0x26dc5038caf08e6 0x7be3028c0112de 0x7ce2a78a030afd) (w 0x1f22107c5db029d 0x2cf433342258722 0x125c535422b8ac2 0x8f647b873e8477))) (q (q (w 0x1cfa11fc0e91035 0x1b5439f42238446 0x96e2d489bc8487 0x23f20bac54f02e9) (w 0x140c3e74261842a 0x6dc27e426d85f2 0x1e441be832084df 0x4fe09f873e850b)) (q (w 0x1cfa124c2490e7d 0xa0439f424d849a 0x93e127873e8503 0x1cfa123c2470e7d) (w 0x33439f42878bae 0x906120873e819b 0x1cfa067c0cf0e7d 0x176439f429b8ba6))))) (q (q (q (q (w 0x50e0a1873e859b 0x1cfa13fc27f0e7d 0x8b415d421f843e 0x8e611c873e8577) (w 0x1cfa110c2210e7d 0x51439f42b7856e 0x5260a4873e828b 0xa22146c22d0519)) (q (w 0xae439f4289845a 0xc1e46c873e8573 0x1cfa184c66d0e7d 0x8b4052430d90fa) (w 0xa86150873e814b 0x1cfa192c8550e7d 0x263c39f4327933a 0xcfe508873e8663))) (q (q (w 0x1cfa1a0c9ab0e7d 0x1fe439f434996d2 0xda6636873e86cf 0x1cfa1b7c22d184d) (w 0x105c39f437b993e 0xeae5f5873e872f 0x1cfa1d6cd450e7d 0x318c39f410f821e)) (q (w 0xf16244873e876b 0x1cfa07cc22d01f1 0xcec39f43c795f2 0x6660cc873e8677) (w 0x3421e4c22d1bc9 0xb7439f40d1845a 0x27e04f873e85bb 0x1cfa0e1c22d0385)))) (q (q (q (w 0x8b4598416582ca 0xf46567873e845b 0x1cfa1a5c34b0e7d 0x29c39f43d38e32) (w 0xf5e3f6873e814f 0x1cfa131c2630e7d 0x4c420427984f2 0xc3b74015802a)) (q (w 0x142c0c443d98ee6 0xf8606d8cce8313 0x193c3cf835d0f99 0x131c18f43ef8c0a) (w 0x35d411b440986aa 0x25ec267440d8196 0x15fc18f85ab02a2 0x61c16f81350a4e))) (q (q (w 0x624499838506f2 0x17bc0fe806112ea 0x1860bf85090ae6 0x6260c38c37063d) (w 0x28a0fec137046d 0x2fc6d6441780be 0xa445008ca0883b 0x31cc611857d1936)) (q (w 0x1814657896f136e 0x19bc39b866a883f 0x25fc03644218bc6 0x15943fe85b90b7e) (w 0x1b6182849313aa 0x10ae1ec821d0ef5 0x114e30b82210b89 0x10041d485d51059)))))) (q (q (q (q (q (w 0xcc619884d088bb 0x1a62233c5e514b9 0x345a23ec70300ae 0x2072244c52b18d2) (w 0x27341f344918c0a 0x139c52743e796e6 0x192c1f344938202 0x124a1f3c0df1152)) (q (w 0x1992249c0df00c6 0x12a62f28615091a 0x1dfa256c3dd122d 0x131e3ba87870d36) (w 0x1d343ae828f122d 0x1da2264c4c70ec2 0x132626484ad895a 0x222a272c21d0ed1))) (q (q (w 0xe1425c8725053e 0x1d94284857f06e6 0x184c14b898089d7 0x1214078811f0356) (w 0x15c440b411f813a 0x2d7413b8925031e 0x14e40bf874d0bda 0xffc1b6888a831f)) (q (w 0x14e40c785c3102a 0x191c275818d023e 0x3c424281230bda 0x2e9a08fc74d013a) (w 0x63610885bd0b5e 0x24943b184af1969 0x222c061818d16ba 0xccc1c28725053e)))) (q (q (q (w 0x15f42bf852706ee 0x47c6ab87650a12 0xdec0bf876109ca 0x1da404e80f10bda) (w 0x1c9208fc74d076e 0x49c09880c3161a 0x17b43b0837b023e 0xedc3b4809d01e2)) (q (w 0x111449a411f8e9a 0x77c264811f0e5a 0x73c16181d303ae 0x350454a411f857e) (w 0xea42008bfd1622 0x9ec2008bbe831f 0x9ee228832a83bf 0x49c25a83730e51))) (q (q (w 0x77c39680630202 0xc0406a82f3011e 0x10044a98485124e 0xc3b385e90752) (w 0x12e429e8684811f 0xcac16f8c030386 0xe6c1d7840b0782 0x35409383ff0b5a)) (q (w 0x30c6d087250206 0x17a426187e700c2 0x23c3ae8647090a 0x18c00187670eca) (w 0x12443b440618e5a 0x15041a6842f08b6 0x6342e2407180e2 0x1da444585cf0a7e))))) (q (q (q (q (w 0x1c419583af154a 0x3542578a451816 0x1c94061828d1b42 0xddc1c284c30fce) (w 0x1ca416f82e106e6 0x18c03082f3063a 0x126c2f483dd0e5a 0x1d94047875d0a12)) (q (w 0x3132030c0030ece 0x16bc045882100a2 0x6940d489e9028e 0x1edc6068b7504fa) (w 0x130c28a87e71876 0x191c030816d0bd2 0x3262030c08f0eba 0x22b4328854f03f6))) (q (q (w 0x12bc0a882bf0ca6 0x1cb4146880904ee 0xefc1e08b87066a 0xf741ff85c30736) (w 0x1c606180030bd2 0x3546d087f70e59 0xd3c18287e700e2 0x1d7424d84d700c2)) (q (w 0x1d941298485011e 0x1ec42a084ca80c3 0x2212038c32b0382 0x8442d788710d7a) (w 0x1dac53c80030ece 0xa34047875d00c2 0x130c0bf80030fce 0xec4038800c8117)))) (q (q (q (w 0x2fe421485ad0b86 0x1dac212808b05e6 0xa3426180f100c2 0x1c60bf80030fce) (w 0x1843b5811b17f1 0xc3f3828d01e2 0x13a43ee408b82fe 0x3c4030876b0116)) (q (w 0x5fc00187e7051a 0x22c03680708117 0x21aa036c0610ed6 0x36e400681411312) (w 0x1c626185af044e 0x1c467a891100a5 0x1214541830b0756 0x249428a808f0eba))) (q (q (w 0x1dac078806d0e5a 0x582029c25300c2 0xddc1be89c7186a 0xeb2030c39f0742) (w 0xc6c16f82e502ee 0x722030c3a100c2 0x1a8c356868d01ae 0xb941d682130f96)) (q (w 0x1cb403083c105be 0x1d9c28486b509ae 0x10e461a40618006 0xc741bb80d70de6) (w 0x184031872901fe 0xc3b385090d6a 0x1d341798765017a 0x338a030c08f0eba)))))))) (q (q (q (q (q (q (w 0x16c457e406d826e 0x327419c852c80e3 0x143c0dd408b833e 0x5862ce86228237) (w 0x4e42d0854b0e09 0x5b611b8233026e 0x133a026c04d12e1 0x296a0bbc5350292)) (q (w 0x158c192418d8b66 0x269c09d41bb8c6e 0x66614081988383 0xb120e1c67b15fd) (w 0xe8c36983e301be 0xa72058c8430162 0x176c1f641df8072 0x29e2f080a683f7))) (q (q (w 0xc940d581490611 0x180213ec281064e 0x35ec52b4309872a 0xcd6639852b0fe6) (w 0xfec1a6c5110e39 0xdee1c08bf486db 0x15ea1c2c3811211 0xd1c18743ab86ee)) (q (w 0x34e2ef840501a6 0x151c0ba8bfb1965 0xeb6064862c868f 0xfd425984c5130d) (w 0x74465943b18b76 0x329465e43ed9402 0x24fc272435386a6 0xc19480d28817)))) (q (q (q (w 0xca649e84e481a7 0x4ec1cf82e1134d 0x215c1df83c30036 0x1a7412744258186) (w 0x111628780568853 0x193c329841b08e9 0x114605e8bb68837 0x245a248c47d0d7d)) (q (w 0xdbc31f44c5843a 0x20ea264c60f122a 0xd6a274c6e90712 0xd561aa855108e6) (w 0x3cc0b882d516b9 0xd6e45f862482e3 0x3022087c10f0e59 0x85c09c816d1396))) (q (q (w 0x8cc11b85a1042a 0x1ecc3e0416d8a0e 0x1014090848304ce 0x2aa454544eb8cf2) (w 0x101409084eb04ce 0x440ef41218006 0x225a008c3210636 0xfcc67641df887e)) (q (w 0x35c06d868c84cf 0x312c01b81c88643 0x1a8c3568321116e 0x2a143a740378f96) (w 0xfce220874e8393 0xda275c0610ec1 0x274451c40378426 0x40c07e8be500b6))))) (q (q (q (q (w 0x5160a2872c89eb 0x13f61a08d390479 0x144e30786750c75 0x1cb20cdc19b0e59) (w 0x142c04c4517905e 0x151c17c8aa68a37 0xd6e1ad888e8a73 0x1cb2290c5210e59)) (q (w 0x5444594197832e 0x37c27784f105e6 0x152e1488a4c8a7b 0x350a2a8c35d14a9) (w 0xb7c645455b823e 0x1d4400e8a528ac7 0x1bcc50e8da08ad3 0x2f9c0da8ab9084a))) (q (q (w 0x142406188570c5a 0xfce1f98c7c8adb 0x1d8a107c67b041d 0xb34131456f8006) (w 0x5ce33c817284c7 0x10aa2b8c4951645 0xc624442b887a 0x15fe2db8d4a887b)) (q (w 0x2cca0fdc5c703f5 0x157402445818006 0x161633d85f08093 0xcc211dc5e50475) (w 0xc5204331850e 0xf1633a83c48b1b 0xfb2017c5a7005d 0xc21041d583aa)))) (q (q (q (w 0x1e2a7800687db 0x6ea210c5e309d9 0xbfc1aa41bb8c72 0x56060801485ff) (w 0x1cb2060c5b10761 0x82439643558a46 0x4fe09f872c8413 0x1cb21d8c51f0e59)) (q (w 0x146439644ed8a2a 0xa0e141872c8a2b 0x1cb2106c20d0e59 0x80c3964205840a) (w 0x19e033872c8407 0x1cb2032c0650e59 0x9fc39641438286 0x59e0b3872c84ff))) (q (q (w 0x1cb20b4c1690e59 0x504396416f82de 0x51e0a3872c8283 0x1cb20b5c16b0e59) (w 0x64c39645199126 0x6460c8872c8327 0x5e20cac1950e59 0x5fc0bd417982fe)) (q (w 0xa2e0bf828a82f7 0x1a228fc17f0a49 0x5fc146406982fe 0x5fe0bf8b48851b) (w 0x31ca1bcc57306f1 0x1342036c2b100da 0x5e2291c287028a 0xec4291417983d6)))))) (q (q (q (q (q (w 0x149c2ea84d28a4b 0x165e2ed8bac89a7 0x2c22d3c2831141 0x22ec39e8a3106b2) (w 0x11b461f8723176a 0x4c11a40b18c0a 0x93a009c0bf01fe 0x159c1f64359859a)) (q (w 0x2d8c34c43ed85b6 0xec42c845ad979a 0x82410281aa8b23 0x14cc17584ce8b5f) (w 0x16fe03a817a8b6f 0xeaa2e6c6dd1a79 0x7421543ab8a92 0xd7a07cc3dd01f2))) (q (q (w 0x23c3b1442b8156 0xe401e80fe8ba7 0x24b40bd82748073 0x168442d89fc8baf) (w 0x5644b689e70a8a 0x17765598ad08bb3 0x13b426181471169 0x17ae57583c8828f)) (q (w 0x48a2f8c7451649 0x14ba2f9c3f71796 0x2b84006452f86fa 0xea42ee45f59aee) (w 0x9dc0f5817a8bbb 0x3ae11380eb1bbe 0xd22113c5210bf1 0x640ee4349828a)))) (q (q (q (w 0xaac46f45f78036 0xf941ab83e28bf3 0x165e1aa859687cb 0x17ee13a81e50325) (w 0x1e0a2fecbd91b85 0xd8c4bb46018a06 0x18466ee83fe86c7 0x18ec192833d0455)) (q (w 0xa6c307853707fa 0xcac2b084a88457 0x282c2f2822b064a 0xff61d6875c867b) (w 0x2d7c153842f08aa 0xff229bcb4f067a 0x10bc29b832b1522 0xcf45058b5f054e))) (q (q (w 0x119c3a1433d969e 0xe342ca430f861e 0x16e427943fd8abe 0xd8e1b186108a6f) (w 0x158628a816916fd 0x2d7a2cac15910f5 0x2f3a308ca0b1116 0x16bc26584f317a2)) (q (w 0x1fc457e82990b72 0xa661d885cf0a62 0x2872265c481137d 0x1bcc6d086138b3e) (w 0x18b41578425077e 0x229c1538d868c33 0x186230dc0c30fe2 0x13ca30cc0bd0a06))))) (q (q (q (w 0x184c37946299b8e 0x140c03180ff077e 0xec40a284ce8c27 0x120c1a18b508c5b) (w 0x2f451d462f8bca 0x227c32f4633824e 0x23aa31ac559144e 0xcac2b381ab0282)) (q (w 0x1f0c33585a90c2e 0x96a31bc4c30cd2 0x52e2a0814b05da 0xd9c1ea8b1b04f5) (w 0x3543d98bf884b7 0x165412f82f30a8a 0x9ee24181591a2a 0x2b6203cc0790b7d))) (q (q (w 0x1e742d183a3083a 0x50429a871285db 0x23401280848a83 0x15145cd87db03ee) (w 0x14fc0a084cc804b 0x4fc18340858b9e 0x1d4c1f98756811b 0x125c16c8d7087e7)) (q (w 0x13418745bf8bce 0x9441fb85c306d6 0x179c24b82d907f2 0x3c42f7840f0c1e) (w 0x2afc1f985ef0d16 0x18e62f7868b1722 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2040039),(2,3173083187703512612868),(3,38388006967750691788636218),(4,4612077863484497764393),(8,15089905070640688439314),(9,29140413759493),(10,46732801024005),(14,139102516093015),(16,9408961002007292469438),(18,326710787595983853626409625164066079957072),(19,15091224628079414812704),(20,14228693133),(21,136903761068118),(22,136903762026592),(23,77380661398322226495422679),(24,9335097460670028488910),(25,123703179010133),(27,3763518627245201883140),(28,4764893191),(31,391858251249393671),(32,855785096552194183),(33,490925348289355796),(34,609131789255712054971575115808),(36,8892371079507343696007),(37,633902378470275654319930613980),(38,9076694405056833142919),(39,348491517981192895277601423239033053184212),(41,1080990919263183031),(43,468400752277372935),(46,2292179711696996158189207577559084),(48,8855477610603995521206),(50,79723788034088),(51,79723788017704),(52,75325540171817),(53,8389304380),(54,38388006927186405009727496),(56,1153060609405624540),(57,1080995317645107374),(59,1108007568621101203),(60,1035919733248090153),(62,77380661375799829842084023),(63,13221855373),(64,113260906021007),(66,1139538264241578024),(67,8892375605649576943782),(68,12214837301),(69,13429792697192867651637),(70,73751411801027042808856616),(71,127008694264021),(74,28715161434176124608938005),(75,314474553079719074496963362862),(76,6980034645),(77,68725852823612),(78,16980295892),(79,8560307161585163599924),(80,9335174032859749687512),(81,3556909064),(82,100067571884085),(83,1121523865061089332),(84,1787976883573620754),(88,38388006963242143553609783),(89,572019281996005463),(91,50583239565331),(96,5192918373956085552022920720220375),(98,8855256872091256266784),(99,53332018831392),(102,117107988783156),(103,117107988668468),(104,9335065929424986849333),(105,136904298946775),(113,47832447131655),(117,609136020495963651069638131753),(119,9076798001593970188423),(122,123709420413013),(124,1139477233024032821),(125,604181238024403654351092195349),(130,118210050556051),(131,126449676116009),(133,9408961008055076266199),(135,103366374359080),(139,38387933104204405648506956),(140,14228103221),(141,572023679639543849),(142,76774980719648480066453646),(143,4686031507602916499503),(144,77078208559968937301237943),(153,67707520536675951590867080),(159,95118829191208),(160,11611185192),(161,90718635196456),(162,11073388584),(163,127007888285736),(164,11611185204),(165,138002468020357),(166,16106922076),(167,9445854497302610976981),(174,4685941425712012869679),(175,495453140528062471),(176,68726724984883),(177,3763527634444456624148),(178,1139508573870653492),(179,100617059360808),(180,127005338427432),(181,100616522227752),(182,34155954703637576006574100),(183,127004801294376),(184,968374537145409671),(185,1148554810285105371),(186,4686022496006152257583),(187,1085495066699866164),(188,860287595594170409),(189,1035923583015108649),(190,1035927981531652233),(191,101717039816745),(192,1144040757646008425),(196,4990062091780815244786372289306632),(197,1121517267924459717),(198,1148548762098712766),(199,9335160510514854535318),(200,6789194543930004275240),(201,8560118009300832780328),(202,8560081975006121230376),(203,8560118003803140194344),(204,1148557009911996468),(205,8560118009300698333224),(208,174830805049398),(209,175375997321260),(211,9002984003701568602245),(217,279807698175818431620207411216),(221,626470506219318860588716105780),(222,9224480049370997866674),(224,27203708975702418741567492),(225,1148550411231813822),(226,9002857885867223064628),(227,1148541614467752086),(228,9298113876332685008950),(229,3556950021),(230,71334445664062866655125668),(234,572014334193311791),(236,68725651234869),(238,30240126828564),(239,563009333559468052),(240,631423777755140872551546732710),(242,12819341489),(243,1080943082385776678),(247,38388006967750141697253431),(248,572025879132741702),(249,4685981958661032509487),(250,123325043930958643830816800),(253,1148557009912316124),(254,270245117720600596),(256,4132331908230449299472),(257,97318524297256),(258,132503030849576),(259,132503634845841),(260,132503030833192),(261,136905372737751),(262,132503030603816),(263,1148554810352214229),(268,571990141984759834),(269,2287643987311497232388),(270,16979255381),(271,12282388532),(272,12550823988),(273,12013690932),(274,9335137992517187469517),(275,9445854497302811967528),(277,77380661434359820882386996),(278,10000326709),(284,103916265431092),(285,1153061708514386092),(286,1121500773102043188),(287,968391031094698118),(288,103916265185332),(289,1121499673590276148),(290,4464607518428148318249),(291,846777896022474804),(292,9002857885867223318580),(293,69827377741871),(294,9002839868169239298100),(295,9002857882567748780084),(296,1148555359906676919),(301,604182749218571719067552497716),(304,2213875030363172306950),(305,959370085729984564),(306,53332421566486),(307,631414407583770546413858341030),(309,123709421158521),(310,572023680042459191),(311,38387859393793699971702821),(313,855785096552431766),(316,132506654711860),(317,5192928275964873094176271323553833),(318,76473745677161777853546548),(319,101717106917416),(320,136901614297140),(321,136901614297128),(322,4612235519711314026504),(323,2007092),(324,136351858475061),(325,136351858475049),(326,136351857418281),(327,123709488275639),(329,38387195238944507204919318),(330,1121517267924459716),(332,77380587593328784234414120),(333,16980549684),(334,224851335888900),(335,1013423728363749521),(336,1153058409375260724),(337,1139547610023633044),(338,66525151658025),(347,139100906020916),(348,139100905906228),(349,103916332482613),(350,1139547610023633084),(356,463918594536169494),(358,16443416628),(360,140200551833772),(361,7584096350),(366,8560307180824805031988),(369,4649047937567345532983),(371,382851053470777349),(374,31133308234818612279812137),(381,136354543091924),(383,572025879065714767),(384,9076811516241478590662),(385,98531291680774055686422596),(387,9002857885867558862900),(388,9445818456959444811921),(390,74357940746170611323273268),(391,5172628536712161275826427070169222),(393,3837170492802037260324),(400,213858702778372),(401,224306412503116),(402,139100905914420),(403,9076626847213594787892),(404,712789),(408,8560172056894273388596),(410,2576175538828874190838386907365422),(413,1044952223887433780),(414,1153061709319905495),(415,1139542110049198132),(416,1121500773101920308),(417,9408852906269715611783),(419,4685981958661636489263),(420,828762946682650664),(421,596759038729724015453832396852),(422,1148550411634614478),(424,468430991934496847),(425,4169459613798350053421),(426,136905372803112),(428,7859159749997756579892),(429,4949442797771026957728874957824053),(431,1013428127954141332),(432,69826572378191),(433,42540285934638239735802494555430191254),(434,74357129229057803178639368),(435,117107988676660),(436,1112492474402897972),(438,1148550411634614487),(439,12685008949),(444,9150684000998402629649),(445,563012082338611285),(447,62128917159968),(449,7674566190327676338225),(450,544997684701659233),(451,4685981958108659130390),(452,33853465129440271045066768),(454,9445881502405955821775),(457,1148544913069760644),(459,747680009971744820),(460,9445872500154771898583),(466,62871669742819887916654734),(467,14351972260597132320786),(469,508966138500931663),(470,50583239622709),(472,16175145000),(473,9445872504552818409685),(474,9113736524086650372148),(476,1751951388109856789),(477,628947897750361596845895303334),(482,1148557009711013940),(483,74357940746170604745654280),(484,83023128199221),(485,56630687858729),(488,959367887646138420),(489,7932928714642998607924),(491,8117540287063797055540),(492,116556286443604),(493,9408807865323961450646),(496,30239321391111),(498,47834259382294),(499,8560329651541592694839),(500,851249055560015940),(501,1148553160883421371),(502,9408920468511067455663),(503,38388006891177951707627582),(504,53332622827552),(505,1080987070099800118),(507,999917878962077846),(509,132506655056079),(510,633902378027490730761478856880),(516,572025879132758024),(517,5839167541),(518,46733271146501),(522,53332421533776),(523,434193),(525,105785695184723516353790014),(526,29140413915141),(527,4686036006805437251688),(528,5172633488774476053746941877870742),(529,572019281996038231),(530,3394583758415394603048),(531,4464607518426269147177),(532,604171565252566992884712636468),(533,1013428127954141205),(534,405366852517273606),(536,12819292332),(537,563003286044237904),(538,279803768539697356875224891396),(542,1121518367436087502),(546,544961945942671367),(549,418881500093194260),(552,5704392712),(553,77078097897519442973646900),(558,8302025744948517314766),(559,56628540153892),(560,138553499295951),(563,9408839394920943370390),(572,4649007398023202455628),(574,8214633398538551623253020993798148),(575,8302021240249244057760),(580,309519165997400627436425879556),(583,3557064723),(584,2109514216448831942524404567785476),(585,572025877991710761),(588,69827377766487),(590,1315084628981489668),(593,38387859393796452441759781),(596,1153061708313092311),(597,2515298598550982951010975776882732),(598,68177841807444),(599,29017724939481407440912404),(603,123315045791160495952724012),(605,9445881507353825247377),(606,9445746396616225054880),(608,26106183779),(610,139102583201879),(611,9297717512285738139702),(612,42540468506038256928280749610683056181),(613,77380144799410672119767247),(615,129757942939812),(617,1017930626928771181),(618,21102731796260786667618108036480024580),(620,57179973910533),(626,8322211925),(627,69827377242133),(628,2271887396154698909608893827563536),(629,8855477605105363501152),(630,15638257704),(633,1139543212446990500),(634,572010482681249812),(635,139104932995124),(636,1148550411634614491),(638,1121500773101895732),(649,9408979022453854183644),(650,132506789404712),(651,1121531561642491944),(652,136901613223976),(653,544997683157966889),(655,1117024664621465641),(656,16712015912),(657,1044959371517657128),(658,1085491768163991592),(663,37480869863151056271556652),(667,1139548710609158308),(668,455617247499303317252655079511),(669,633898146676441616215547707565),(670,74357719601440902301278263),(672,1085494518084902952),(677,69826370838587),(680,33854018585813373099032620),(681,255033179546553311831286497284),(683,2555860942180439221039074365521938),(685,38387970114800438842490927),(688,9076883578784056729640),(689,108310284689493),(692,1139528365683712054),(693,2751725573),(694,4464621029226627899445),(695,2039910),(696,118761685901447),(703,8191322751510859112615),(704,77380661420850671200747726),(706,9408924968811555643564),(707,468430990793498671),(708,46732801286176),(710,77078319285472674971369662),(711,4685941425712012894249),(712,8892402629995650220072),(714,4058752127206357917737),(715,9408961008055679909928),(723,9445854497302610632744),(726,1824008432324231172),(727,132503634845736),(731,1085495067840979108),(735,631424986754742956026634698902),(742,15053011584692426702852),(745,123709488275558),(747,41875671909497197328798857572949999657),(748,5172633486054134205238603736866857),(750,74357424381469331945603206),(757,604181238061297200777393250357),(760,616559127185844694395246223463),(761,69521425955105634350530710),(762,4990007617582904154594447344156804),(763,37936842579973),(764,68723436593172),(765,4990047223805073543605530114949160),(766,218259971039241),(767,1153058409375531192),(768,1035951067718557792),(776,1148557009375469783),(777,36573806486999616899588116),(780,4464575987182570422325),(781,9445872508950930956341),(788,9445872508951737106596),(790,1085497265722130472),(791,77077507516135194125549774),(793,10805223465),(794,633902378396466153429483135184),(795,5192928282312361408474163898204200),(796,636378258069159000362447740982),(802,46733271195701),(804,122106193763040056035655730),(821,1153061708313116862),(836,38386900045998382567800838),(838,213856219611140),(839,6510256183),(840,216055242866692),(841,218254266122244),(843,213858904293420),(844,222652312633348),(847,3252503),(848,4575283472122610548780),(850,3219749),(851,3252517),(853,3350821),(857,2292169807571370176393482675994628),(858,3691151367),(859,283758665985802284),(860,213861052039244),(861,217707194990636),(863,222105241501740),(864,224854020571180),(867,220458121805900),(868,3187007),(876,3252549),(877,3318085),(879,3187015),(880,3318087),(882,222657145061452),(883,14757823148216879308818),(884,217709342736460),(885,1153061708849963198),(887,26374619235),(888,46730720731144),(889,414377900196921350),(890,3285359),(892,3318111),(895,33249297426088228964261943),(897,17531453724441157293981700),(899,18135842856281025699545094),(902,50583642480660),(905,1085497268072259748),(907,222105442885678),(909,1823988087802454022),(911,8892267504412428337297),(912,77379554490089505471111188),(916,66525822763049),(917,8389402704),(920,631423173033954123608812273836),(924,9445881522749001416924),(925,468430990793383983),(928,47834259308599),(931,609133602643964089856338354214),(933,25692551701197325070286852),(968,68727664648261),(972,130300651741269),(974,56631157776466),(975,69827377741886),(977,68727060734029),(978,222653252255750),(979,46733271162933),(980,999903581216882721),(981,56631157776406),(982,1071984270166614182),(983,47832447057940),(984,9408668240540568223894),(986,572017629976780822),(988,34088551882774),(991,4685981958111276490793),(992,9408839395470833500310),(994,141304224751712),(995,141303955292256),(998,3542202753600629358668),(1000,9335174030110970544343),(1001,9445854497302006997205),(1002,1639371844329447468),(1003,17114325164),(1006,1148519072331514006),(1007,1148519072331612310),(1008,828760198038405174),(1009,1139547610023649464),(1010,1121520016703504534),(1011,15503646772),(1012,9408695262688423854230),(1015,42041906573270440252408935167459459104),(1017,3320765255823988736044),(1018,9445854496202025525432),(1021,30240126607365),(1023,1148557009912398008),(1026,69825498669118),(1029,9335052421375286984858),(1030,110016382146546708460699668),(1031,887255859863134228),(1033,563000534983155732),(1039,69827377766453),(1041,1099005867595169901),(1043,69827377725500),(1045,8892402627796425637969),(1048,32989040255012),(1050,74357940935341591244529842),(1051,8389402677),(1052,1135039055009685557),(1054,62128917299232),(1055,572019281593294880),(1056,382843355278901268),(1058,34088551882790),(1059,77380661434359821083853020),(1060,968389382498730167),(1061,2140029502323630850052),(1062,3320792278522472734724),(1067,50583239565348),(1070,8389402641),(1074,1099005867595432045),(1075,8389042226),(1076,69827377856565),(1079,1139538264241840292),(1080,46732801359908),(1081,117112149426308),(1082,9371959417022582866041),(1083,137997098778716),(1084,508963939007643716),(1087,127550664253477),(1088,1787976885586771972),(1089,69827377856604),(1091,54431530385428),(1092,572025875709927444),(1093,139103322218702),(1094,53332018872373),(1095,32989040254996),(1098,140204578291884),(1099,563009333223923732),(1100,1153058410315186392),(1102,62128917282848),(1104,1153058410315260088),(1105,2751643668),(1106,10133700616),(1108,8560329651539981877303),(1110,62125628530726),(1111,77380440041898041254002872),(1112,62128917102633),(1115,30240126844950),(1118,72542264363739312596639814),(1120,30240126795781),(1121,6509994025),(1123,1139533865389334624),(1126,4132561614353581309996),(1130,73753035303646265017598037),(1133,68725651431484),(1136,46732935602212),(1137,57179973926953),(1138,9003056067342853505173),(1139,10804690952),(1140,563000536661000252),(1143,77078356133924276428005582),(1148,139102583955577),(1150,2213848007116140642310),(1151,15436030057),(1152,69825297104947),(1153,53332153114677),(1155,6510329948),(1159,3691249671),(1161,47834460635158),(1164,1139532216055480524),(1165,47833453879334),(1166,139103053717710),(1167,8389058613),(1168,75566940623001156706558099),(1169,127005875298344),(1170,127004800630824),(1171,9076811516241478590614),(1172,563017031214342189),(1174,16912982191),(1176,609133602644441471966393925640),(1178,57177826205734),(1180,9002984003701568995476),(1181,69827377668149),(1184,828760196427472919),(1186,4058752127208035762198),(1187,68725181661204),(1188,572024230469492830),(1189,1139547610023633080),(1193,8523409190731657134287),(1198,387342556859727892),(1199,8389304402),(1203,38387490413869084560539692),(1204,9445881440825787473975),(1207,69827377872990),(1212,74357498236005660521848887),(1216,1153060609606951100),(1218,572025879736934494),(1225,1085494518219325606),(1227,56630687973398),(1229,77379554463065167384281233),(1232,4464575966839121977352),(1236,14228299911),(1238,1139534415213011092),(1243,69827377872958),(1244,77380661402831873436532908),(1245,9445881516150925017260),(1249,572019281593229374),(1252,508963939007627272),(1253,31131979875570177766735876),(1255,604186074354929992805298602025),(1257,224853684822022),(1258,9408884439714182652111),(1260,69827176439887),(1261,1148557008301646014),(1262,4161200147),(1263,69825498669088),(1264,1153061709319692478),(1265,626472622282310627746025013436),(1266,1139534415213011077),(1270,140203907670151),(1271,16107118697),(1273,2751725590),(1274,567488191557648428),(1275,38083487855341226057629716),(1277,8389361723),(1278,9408965508355497582782),(1279,14429642884),(1280,69827176046639),(1283,69826370822199),(1284,314470621930798349222781698064),(1285,1148557009375387855),(1286,562979093835259945),(1287,9408979020803647135934),(1289,3837386676580274069545),(1290,118209782145156),(1292,68725651152941),(1293,14967038078),(1294,468430992672219143),(1295,9408974517205159870566),(1297,1153039710563565622),(1298,1135029716073300092),(1300,6567824606745649446964),(1301,1783495277937410080),(1304,69825297080375),(1306,141295700902000),(1307,9003002018100078477460),(1309,2751725588),(1310,30239321489415),(1311,468396903785209861),(1313,9003002018100078084165),(1315,999917878962077719),(1317,3579082728199715815444),(1319,47832447131668),(1320,8892262985418631422092),(1329,1153060609002537147),(1330,62871780490838325389951121),(1331,109414628261896),(1332,633902378211985201893505482950),(1334,1824027674583752780),(1335,1783495277937418316),(1336,1121517267924459668),(1337,9408961006405808742613),(1339,14967038156),(1340,1148536114828992690),(1342,77078245480472634096861318),(1343,9076798001593969721415),(1344,9076798001593969074199),(1348,122602056712224),(1352,1148557009375371469),(1354,119861063303365),(1356,3837386691972967055367),(1357,255033179546539802133392408580),(1358,468430992672677956),(1359,14362148949),(1360,42374132388109497791028127430919815206),(1361,131407076188294),(1362,8389304373),(1364,1076479072627450006),(1366,180241),(1367,8560172045896539406396),(1370,74357424381469331744276614),(1371,495453140528414799),(1372,62129319985231),(1373,572019281996005438),(1374,135805256892580),(1378,14429642806),(1381,1099010816069132452),(1387,224855966539780),(1388,3468393257657849970692),(1390,62129386848273),(1391,77380587521267341637361870),(1393,52232909922324),(1398,9187469459386929922181),(1400,3557031958),(1401,6509994006),(1403,69825901322327),(1405,9445881521099398504670),(1406,1153060609606951132),(1411,2140029502325107499012),(1412,66526292647977),(1413,9335065929974743187604),(1414,2147647505),(1415,1139533859148005463),(1416,9076770979996205965462),(1417,1121518367436087446),(1419,53332152868884),(1427,69825498636373),(1428,9076838537839242788999),(1430,9408979023553500029150),(1431,1148557008704381135),(1435,139104396042404),(1436,1130525566757953671),(1437,572025879736934462),(1442,1135039063399170237),(1445,121502545084448),(1446,81917643251765),(1451,1148518522240155798),(1452,1148533915738488982),(1453,1139543211977179324),(1454,7932955736241568268438),(1457,50583239294995),(1458,126457864577158),(1459,9335178535360133562461),(1461,851262251578654805),(1464,118207634522244),(1467,8523251547150365376678),(1469,9408924972660920205478),(1470,38386715538020300621275180),(1474,968378385771675814),(1476,4612235519711314026566),(1478,563003285440069692),(1480,131956831363177),(1481,77380587633871626241040558),(1484,563000534513369133),(1487,129757941899301),(1495,9261373532570748764310),(1496,631423777755100336306609701014),(1497,9408961008055076266168),(1507,8302025743299115221073),(1508,508963389251969065),(1509,15436669071),(1510,222656809050118),(1513,1139547611097366716),(1514,6509895702),(1515,1153061709319430239),(1516,6912925715),(1518,468430989786751023),(1519,495453140528414807),(1522,6510190624),(1523,54432000286740),(1524,4649011904371877331020),(1526,9187478466036428349572),(1528,88255421988844984502124548),(1529,1148557009912447198),(1531,309519165997522238921022537734),(1532,9408852905719624155286),(1533,508963937866604583),(1534,1139534415213011140),(1535,999917878961578119),(1537,123709689569425),(1539,8389533793),(1543,140202699505868),(1545,17531416839961858464342022),(1546,508967238012510256),(1547,136905774579814),(1548,8389361717),(1549,563009333156831302),(1553,4686022496006420889679),(1557,74357498236005668642668679),(1559,1783478785128718412),(1561,9408965508355497320620),(1562,3320796782121629925382),(1566,563003285440184340),(1569,140203907670182),(1571,463904850171043881),(1577,463901001746030614),(1578,67625804152854),(1586,314454301432251563378183651334),(1591,57177826205732),(1592,34156250045217882449068076),(1593,69827377856572),(1594,4685981958661636546615),(1595,116004651442196),(1596,572019281593335895),(1597,46733808074805),(1598,7584096348),(1602,572024229798355023),(1603,3099395315889243996164),(1607,468427692728123400),(1609,57179973910569),(1610,3837206520499544596488),(1611,9371765713852779126825),(1613,68726725271643),(1619,508967238012370989),(1621,8389402718),(1622,47832446869511),(1625,554003234286264358),(1627,563017030140862524),(1628,4169432579004164341805),(1629,47831507435527),(1630,508963938873499696),(1631,468412297619251205),(1632,68725986926624),(1635,1148550411634614455),(1636,68725584339004),(1637,28715419661567706661961732),(1638,1099010815733375172),(1640,8389042212),(1641,39037293477908),(1643,382843355815747604),(1645,56630687752233),(1646,468400752277233669),(1650,131956831232041),(1651,69825297096763),(1652,140203907670214),(1653,2662693),(1655,1783487578738401321),(1656,1639378441399410732),(1660,382836208453361669),(1661,69277554835510),(1663,1010193228048634083570570797104),(1664,4575283472122610491436),(1665,2231322579063310783879495375011844),(1666,1121514519011033236),(1667,609133602644441471966393999392),(1668,29140078370836),(1669,247727119852232742),(1671,1130507972356915350),(1672,1099010816069132484),(1673,609131486839312319119939149856),(1674,633902377325937933076073472041),(1677,4649011904371877314631),(1678,69827377356839),(1681,1044962120432017574),(1683,224855832305670),(1686,68727060791341),(1687,1148557009912471759),(1688,563000534983155748),(1689,66523675041828),(1694,11953958580309222031364),(1697,572024230469156911),(1699,6494042131851214160008),(1700,12282159236),(1703,75264524615086170844102863),(1704,122609976647877),(1707,141303419248764),(1708,4685981960860726591535),(1710,4169432591651031146543),(1711,56630687997974),(1712,508966138500735024),(1713,9408961008055076266200),(1716,29140346839060),(1720,5172633493308612027649046307143830),(1725,37782363340203724858834988),(1726,567488191758958631),(1727,9445818464105330507949),(1728,130300651741281),(1730,103909553528885),(1734,4169459613796068098093),(1735,72846340961463739788607638),(1736,1085491219885859022),(1738,57181114777617),(1739,9445881522749001294014),(1743,8818399452329718177942),(1744,46732801286166),(1748,1148545463831945391),(1754,999917328870719671),(1755,47832447229984),(1757,53332152868917),(1758,1080963974248079414),(1761,26642366473),(1762,508963937866588197),(1766,626472924403049032666014458040),(1770,1148550411634524366),(1771,71334740861516989100040337),(1773,10773281390098171396133),(1775,968375087236694163),(1783,77078356160951921304895701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fc0b580f307a5 0x9fc15c808c81e7 0x2a7c3ae408d8536 0x1d3c04c87508573) (w 0x125c16c807c8c77 0x18e61f9863900fb 0x18e631c8b910571 0x64231ec1b11971)) (q (w 0x19c4ff463f828a 0x1d8c3378d71004a 0x1d72012c5e50eca 0xfd231cc6390d1e) (w 0x19ac2dd8b391546 0x1d821fac5e50cd2 0xb7c1f446398c72 0xec40a28331048e))) (q (q (w 0x1f5c2c189fc848f 0x18b40bb85b90476 0xcc61d884970a46 0xae431c86730679) (w 0xf0a1f4c7630a06 0x30c42b81df10fe 0x2dac1234583887e 0x91e21f827f021e)) (q (w 0x160c123868f0e99 0x1d741f487690762 0x2fe2123c7610c72 0x3541e083e98736) (w 0x186421787388b07 0x120c33a88ef069e 0x70231cc7630bca 0x16742d089291572)))) (q (q (q (w 0x10346648233046e 0x68c16341c18f46 0xeac30f8be68347 0x221c26f42c79572) (w 0x15ec0e8873b0622 0x187c6bd8c7100ba 0xac41638425086e 0x1da43d185f90382)) (q (w 0x1d8c3b280c30c72 0x2e4412385ef05f6 0x7062f283c480bb 0x48c2dd8bcb17f1) (w 0x7462f284831ae2 0x704188c06b0ed1 0x1ad416386f28757 0x1d34163c44d017a))) (q (q (w 0xa9c0e08769021e 0xbec3b187650756 0x1745c882470bde 0x222c14c405d8eba) (w 0xa6633d8a0b0383 0x19ec0e186eb0655 0x14d40e683308757 0x211a206c13f0412)) (q (w 0x76c609461f9116 0x17bc14c82fa8c73 0x1ac153840c8533 0xa643b48aa50476) (w 0x17433d875d05f6 0x1aa02ec5ef048e 0x1fec4e44247858e 0x2a6442542998bee))))) (q (q (q (q (w 0xabc15485f71aba 0x1e9c5b183c30b3e 0x1d940648441111a 0xcf2064c2130ec6) (w 0x15cc3238769146a 0x1f6345807c858f 0x181c1f183e508ed 0x7140b38324867b)) (q (w 0x1ec41688a1504ea 0x179410f827f011a 0x170421441c58536 0xa1c26784cd05be) (w 0x1d621f2c52707c7 0x2aba206c7870d1e 0x208a214c8e905be 0x7940c84477897e))) (q (q (w 0xa9c1f2419184e2 0xf960da862684e3 0xe4a303c12b06fd 0x103c1f98037001e) (w 0x3e02e84d70bde 0x19063b285090571 0x170c133400f801e 0x173c04282d10e62)) (q (w 0x13b46918da90986 0x2d641fc42679246 0x17bc2078a1b158a 0x248c12985e30c8e) (w 0x3e320805d001e 0x4a1f4c0d507d1 0x21c401b801b0b06 0x84c26b80610186)))) (q (q (q (w 0x4e007805d0e9a 0x4e009826b001d 0x1740098053001d 0x3e2f7800f05f6) (w 0x22540a085351595 0xafc50d89fd0b52 0x544492821304b2 0x191c2618c430ac2)) (q (w 0x17400785590bc6 0x2e6414e84b68027 0x244c17282e101c2 0xd3c109803f077a) (w 0x310c6ea82f3124a 0x1d7c1ce857319d2 0x1d8404e8769087e 0x4e007805d0026))) (q (q (w 0x16e431a89d51b21 0x13e433d848315f6 0x145400980f5007f 0x1aca007c05d001e) (w 0xfca009c2990702 0x186007805d0fce 0x130c0a2828711a9 0x3863a981c9013b)) (q (w 0x19cc11584a90655 0x1f9c3ac40f59416 0x50c2fd83068393 0x3cc278800d0b56) (w 0x87c13f89231bbe 0x145407a81c901c2 0x1742f180610ab2 0xfb40d54061801e)))))) (q (q (q (q (q (w 0xcac24683af08a6 0x51404289d510de 0x13b414d85e30986 0x3863b4805d001e) (w 0x10fc04ec4ed0139 0x726226809c8287 0x384115c00f00ba 0x9ae2f18a6881c3)) (q (w 0x156407a82530819 0x18400781430bc6 0x1e1a030c05d01c2 0x3c2ac80f50392) (w 0x184070805d0bc6 0x2341688b7680c3 0x23610f827f1246 0x1da4046868f0ad1))) (q (q (w 0x50c030800f00ba 0x25e2046c00f00ba 0x10dc22487411a36 0x130c3f3809d0ea6) (w 0x1e1c04c839d09f6 0x191c0468779118e 0x184007805d0bc6 0x120c33a861e80c3)) (q (w 0xa6c597861e811b 0x27624185e30cea 0x144a070c7e70e99 0xa6c597888b0096) (w 0x3c02e85e30cea 0x8ac3b4400f80c2 0x14ea007c75d001e 0xfac4dd826b0b5e)))) (q (q (q (w 0x14542ac85e30916 0x2d12025c67b09f2 0x367c619405d868a 0x15fa030c1a505ae) (w 0x9cc3f489fd00e6 0x3d6297857c80e7 0x1ca0a1c15b0889 0x19a2030c28d00c2)) (q (w 0xafc06a82f3175e 0x17946238c531a2a 0x8d45cf83c280e7 0x72663884aa82b7) (w 0x2b143a682d900c1 0x3c30785ef092e 0x18428580c880c3 0x1d94007821d0ebe))) (q (q (w 0x32603e874c80c3 0x146c03085ef0ebe 0xdec512422b801e 0x1e4040426b88ca) (w 0x16fc1ed81231a1e 0x2a943c6408181e2 0x16ec17985d884e7 0xa6e2f283f907ee)) (q (w 0x191c2f7826b081e 0x314c06a800f0a16 0x9cc115800f00c2 0x10fc2b6422b80c2) (w 0x146c11587690ef6 0x1e4a115c061001e 0x186030822b154a 0x1343378aa9061d))))) (q (q (q (q (w 0x1f041fb85bb0b86 0x1843b0422b8bca 0x20616c808080c3 0x18424d864719f5) (w 0x12c40e8426b954a 0x1cc15f80d50536 0x120c1358c4718a6 0x1d8c007850500c2)) (q (w 0x7b60f6817a83a3 0x18401981d10ebd 0xaac3048cb680c3 0x1f742e1842083a3) (w 0xa3456282d914f2 0x1da424b860f0e9a 0x9ae00780610bde 0x17bc135861d0191))) (q (q (w 0xa941bb8c3484d7 0x1a3c135427391c6 0x173c046426b8ec2 0x9ac03085e3165e) (w 0x14c3a640618ed2 0x186552806080a7 0x236007851b0ebe 0x1df2135c51b0ebd)) (q (w 0x184046828d9612 0x114c0d54061801e 0xdfc05e8a4a811b 0xa6e3b084410256) (w 0x34cc248848907c9 0x204007429d8a16 0x14c3a6829b0906 0x18c4d040818536)))) (q (q (q (w 0x9ec3b142d18f1a 0x142c33a89db057e 0x1da4123876285af 0xa6c040850b05ae) (w 0x88441a4247801e 0x3fc27583e885af 0x1da424d80bd12be 0xa6c123809d00c6)) (q (w 0x3c040825300c2 0x1863b2800f0c66 0x184146800f04d6 0x103c1154061801e) (w 0x3dc3518bf08103 0x7b204eca3f0642 0x1bdc19e4047808e 0x7b634888db0c4a))) (q (q (w 0x2a2030c0610eb9 0x32fc42040a9815a 0x288a065c1390196 0x191c272875f146a) (w 0xd2a115c0610ae6 0x163430186210a4e 0x3c287863a848f 0xa36552822a84d7)) (q (w 0x2a840da80590279 0x1d8c0a88183030e 0x2b1450d87e7072e 0x179400786470e9a) (w 0x1a94146850f00b3 0x3c32381a10d96 0x8ae115843f057e 0x240c13587e70ec5))))))) (q (q (q (q (q (q (w 0x8ac3af80990a0a 0x189a115c761001e 0x9ae21f8b8d0faa 0x28d412989e10819) (w 0x15cc272875f0c8e 0xa3611582bf00c2 0x1c0c031850f030d 0x84c0e880b7141a)) (q (w 0xc4a14dc43f19f2 0x1c3c34b86ab1bb6 0x236c2ce86090e12 0x9ae21f862504d6) (w 0x77e21f880d03bd 0x1c3c0ef80b508f9 0x60c09e86a90d56 0x2d613582911afa))) (q (q (w 0x4f665f8cdd0785 0x10fc09e829b0169 0xb2c2d686d0816b 0x189c0db818302ae) (w 0x6740cf843f027a 0x2d628780b5056a 0x2d20abc50f001d 0x3c03085730c8e)) (q (w 0x2d63b0828d0456 0x14b438486c90341 0x67619685730c46 0xa440d181d71269) (w 0xcac3018647033a 0x1da40e186690c2a 0x276c33d85e50906 0xcc030875f057e)))) (q (q (q (w 0x9220cec00f016a 0xb4400741a18292 0x1c2c09380268347 0x10bc29684b90e1e) (w 0xcb42b986250c46 0x1cc0d040278722 0xa9c12987630516 0x16a400785ef004e)) (q (w 0x19ac2ac86030b7a 0x70c33486150656 0x1d7c24185e51372 0x9e030867b0066) (w 0x120c33585590346 0xcc0ce875f13b6 0xafc03080b50cf6 0x179424189b8833b))) (q (q (w 0x6b43af81a18cf6 0x2d40198157033a 0x18205ac061057e 0xc54270419d858e) (w 0x8bc1df83c30b3e 0x272c0c181871542 0x10fc05b80cb03a2 0x54402b85ac8197)) (q (w 0x2b1402c83970d52 0x3c32380cb027a 0x273a02bc43f0bca 0x18842888c430a4e) (w 0x180c21f8061001e 0x15642c6818d0b52 0x1843b080570ec6 0x15e24b819d0c3a))))) (q (q (q (q (w 0x151417980d51761 0x5642ca8a1304be 0x287c33540598bca 0x125c065ca0f00b2) (w 0x1842b98647146a 0x2dc381418d801e 0x68e21f884503a2 0x68c3b18559048d)) (q (w 0x1643b0843f027a 0x1874007825300c2 0x125c05a8057031a 0x16616c875880af) (w 0x15c0c6c2d90e99 0x310c4f681788387 0x3dc3a38c3c82f3 0x1d8a0ebc9a102b2))) (q (q (w 0x1840eb81df82f2 0x3c0ce82530bca 0x10fc09e821b1436 0x15c05a8647033a) (w 0x1d7c3b081c3001e 0x6743af40578132 0xac4698419d8132 0x3c09b819d087e)) (q (w 0x60c0da8aa08387 0x286c3b1839702a2 0x3c32380e1158a 0x6740e1843f0bca) (w 0x15c04c875f0ec2 0x6e43104183831a 0x16343b141b98c4a 0x1d7c24b81c38c3a)))) (q (q (q (w 0x180c12c815903be 0x67421f81b90b3a 0x2640308057016a 0x1d840c1800f04a6) (w 0x60e308876880af 0x167c68141d780c2 0x27ec05e813d16c6 0x75c3b1844d12be)) (q (w 0x15642a281a1035a 0x1d7c241867b0cd6 0x15c00780610132 0x6b4013413d831a) (w 0x1d7c24181a10196 0x18433d800f0132 0x1d8c12981788197 0x4f4007827b0196))) (q (q (w 0x19ec04c875f016a 0x15e0ab806100ae 0x1d3450d8ac50101 0x1d7c0c686470bde) (w 0x206007850f0132 0x7440d181d313e9 0x2d621f8a1919f2 0x206040868f0ec1)) (q (w 0x1234250882b0655 0x2a940ce40cb88ca 0x70a070c08101c2 0xd2c065852710ee) (w 0x7dc28883fb02f2 0x10fc040855909ae 0x191c05a875f04a6 0x3c02b819d01c2)))))) (q (q (q (q (q (w 0x143c3b0809900c2 0x60c3af4081801e 0x2d6040803300c2 0x3c065c06308a1) (w 0x184c5f38ab681c3 0x35fc2a2844d017a 0xe543a685850ec6 0x15c0fb80e10e4a)) (q (w 0x1d7c00780b50cf6 0x38603080810066 0x117c15f81af004d 0x2d433d805704f6) (w 0x20401980610ebe 0x9e0708763001e 0xcc030836d0ebd 0x143c01340338102))) (q (q (w 0x3e3ae800f0066 0x329c05d8bdd13ed 0xafc3378545182a 0x9e1c08b910c8e) (w 0x2fec34c8717111d 0x1ee442289dd01ee 0xea44878931004e 0x1d8c14c8381001e)) (q (w 0x2e4430787650ec2 0x1d343b0812b0bca 0x1712013c6471436 0x2ae431f84bf0472) (w 0xce44f18479067e 0x30542bd81f70a4e 0xe045c885ef0a8a 0x119a019c413085e)))) (q (q (q (w 0x15e1798317114a 0x1fbc3628bdd03fd 0x277419281ad1b86 0x27f415f82db0fae) (w 0x24c4028805f0066 0x191c41e889d08ca 0x183c1d485e507ba 0x1d34013800f0ba2)) (q (w 0xe043b185ef0d16 0x4ac5c887610eca 0x19c00640338ec2 0x247c3b4406580ca) (w 0x1da2013c74d004e 0x9c1668847088e 0x20f444e8465085e 0x1d94019800f0bca))) (q (q (w 0x9e3b0812b0ec2 0x21e4187822d1485 0x36d412882f306d6 0x17bc44e842f158a) (w 0x1d843b282530752 0x92019cb91001e 0x49c097872505b2 0x183c2e881c50066)) (q (w 0x9c3b087650702 0x94c2f780c9001e 0x963238a1b004e 0x2a4450589191bdd) (w 0x35f41ad40278bca 0x27f42d486031252 0x1d343dc88b7057e 0x1da40e380d50c8e))))) (q (q (q (q (w 0x1794180836b165a 0x9420083a90c5e 0x3c1478765001e 0x8fc49c4033804a) (w 0xd0c01982cd06ce 0xea401281c70802 0x342c38b4025801e 0x11e43d28013197a)) (q (w 0x2ec1bf80d7111e 0x20f4487841315e6 0x1d940958647113a 0x9426b83dd0e9a) (w 0x202c01840138ec2 0x183c48e81bd014a 0x6fc0c940318986 0x8a40d58141099a))) (q (q (w 0x1984144800d037a 0xffc278830b0ace 0x1ee442280d502a2 0x51c1d485e50bde) (w 0xafc261800f0baa 0x2754018868b0c6e 0x4c27d8dbd0986 0x941d485e50bde)) (q (w 0x5440f04013801e 0x3543dc88b7057e 0x17942b2830507fe 0xe4a018c00f0752) (w 0x94200800f028e 0x99c009c00f0026 0x370c18e4033804a 0x17bc019807c80cf)))) (q (q (q (w 0x51c50a40338026 0x4c0128033038e 0x4fc0d54013801e 0xce066810504c6) (w 0xc9401981470019 0xea42f283ed1652 0xce0078013004a 0x1d8403ecc070ed1)) (q (w 0x96a019c0330eca 0xea4200834312a6 0x5bc6154081859a 0x4c0408032814b) (w 0x1da2009c00f004a 0x4c0138761106e 0x9c3b44025801e 0x16442af8a948067))) (q (q (w 0x104464d85270662 0xdcc1ba820d08f2 0x2f943958cab0e4a 0x1d843b4812b10ba) (w 0x4c013864707ba 0x1e92012c025001e 0x5a404640278e36 0x20662184c304f2)) (q (w 0x185c2d783b107f9 0xea4317855f0cca 0x23633d85e50802 0x940468515007d) (w 0x1762009c00f0026 0x1d8c2f28c531502 0x3c1d4860f0e9a 0x963b480130a1e)))))))) (q (q (q (q (q (q (q (w 0x143c3a680730ec5 0x18742f7868b0026 0x247c3a94025804a 0x1ce2ea81a6807f) (w 0x341c17980fb06c9 0x17941c088b100c6 0xc448e85d10752 0x94009800f0a1e)) (q (w 0x1d843b2874d0ed2 0x9401f8837004b 0xbcc56283fe804b 0xea42f280319162) (w 0x1d94009800f04a6 0x3c0198761004a 0x341a012c761106e 0x17943b283810256))) (q (q (w 0x4c287800f0752 0x321a019c00f0066 0x15c06b82a50ad6 0x341c4f98c8f147a) (w 0x3c1d483b70bca 0x1d34095801300c6 0x27ea01fc0130a1e 0x73c0d78201088e)) (q (w 0x5ec6ca8187030a 0xb64179804d02a2 0xc456283ff16ae 0x143c10f83a90bca) (w 0x4c12987e700c6 0x94019803f001e 0x10ac07f40258ec2 0x4c152806305be)))) (q (q (q (w 0xc0417981c701aa 0x125c00785e5004a 0x96536883c8027 0x123a018c4410eed) (w 0x29bc3538dc3093a 0xc643a54015802a 0x2572019c4a506ea 0x40c06383dd002a)) (q (w 0x129a00ac0330186 0x5401886f306ea 0x40c02d8055018e 0x563ae80130176) (w 0x52018cce70c89 0x14c42c840158256 0xfe1aa87d08067 0x15e1e4822d0bb9))) (q (q (w 0xea42018a7115da 0x2d627684cc811b 0x10bc063c18b0529 0x3862e482268193) (w 0x14d40a081cd099d 0xc04640fb8412 0x1484050408d8bbe 0x34e0698d908143)) (q (w 0x12cc1c680c10b01 0x30633c81730906 0x177c001800b01d5 0x101400180c08017) (w 0x1340b88b928183 0xfdc2dd85c316ca 0x121407884b307f2 0x171c20285df0006))))) (q (q (q (q (w 0x1da43f1817f0cfe 0x12cc6a780d281d7 0x101433c84830182 0x28605087688183) (w 0x8941cc84cb0655 0x17ac1ea40d38d02 0x4f609a8b36820b 0x4fe3b084410eb9)) (q (w 0x4fa0abc2031a8d 0xac40fe40c98192 0x5c600d82e8827f 0x2ca2064c0c90ecd) (w 0x120422e41798bd2 0xb9426c418388f6 0x1d7422680a08317 0x10bc20285df011a))) (q (q (w 0x1d72050c0c90ece 0x3ac217808d089a 0x10bc06487670142 0x35c63288e08143) (w 0x204c1558da10d6a 0x11c5ae40c98186 0x11e5e58db50b86 0x100422c818301a5)) (q (w 0x6760238122831b 0x2841ee814d0055 0x28463e414d8ece 0x676078819c8343) (w 0x5560aa81d5030d 0x1d920d1c12b0b11 0x148444c41a18342 0x6842ef87c5034f)))) (q (q (q (w 0x2d320e1c767029a 0x1f944ff80730566 0xa0c343874d0752 0x1da42ef8517034e) (w 0x71e2908d62838b 0x23423084970879 0x7142e581c70ece 0x2363b3814d0386)) (q (w 0x1da43b5893b0eb9 0x1d82046c08d0386 0x23429085c91ac6 0x2360d0814d0ece) (w 0x279422c818317d9 0xea43b08b0b0387 0x71460c8768838b 0x1d9c0d0814d0142))) (q (q (w 0x49c4cd8724838b 0x30c4458103082e 0x1874031875d01d6 0x7143b087670cfe) (w 0x3ae0a681a1011a 0x3263a680c90eb9 0x30c0788c770fc9 0x1da43b580c90eba)) (q (w 0x684050876101d6 0x3260e28767011a 0x5fa075c1a10ec1 0xbc1fa87f50242) (w 0x3ac00184830cf2 0x1d9c0a6808d0192 0x2f4c15383ac805f 0xfe01f84030eba)))))) (q (q (q (q (q (w 0x34144ff8d511625 0x1da2046c40300e6 0x1d843b5803f103e 0x1d9c01780a10416) (w 0x64c0be819a807f 0x8ec6c280fa8143 0x169c3a640c98eba 0xd5453985df0192)) (q (w 0xbc3b3803f0cee 0x28ec055808c807f 0x23601f87670256 0xfc04681a30eb9) (w 0xfc1058760807f 0x19a017c02f0ece 0x219c668821702e2 0xfe22786e90db2))) (q (q (w 0x19e13480790245 0x334203cc0bb1145 0x1e603c8ad70272 0x23621d844f0646) (w 0x2fc44785f90589 0x1b3c125879f15b2 0xf7c07f40c98d8e 0x1e7c12586b681d7)) (q (w 0x175405a412188e2 0x16e453e40b58986 0x2dec27887ad009a 0x363a091c92305b2) (w 0xe3c53241399246 0x5f627f8c74829b 0x1d7a0cdc7830ea6 0x4ac3b2802f107e)))) (q (q (q (w 0x7ea0d0c7610ed6 0xe0454483811696 0xbc3b3875f018a 0x13246cb891c818b) (w 0x19c45eb41a385b2 0x3143b38381094a 0x68c3b841c58342 0x176c00180c5038a)) (q (w 0x8740d086710b8e 0x4ac01787670ebe 0x1f441c40c58ec2 0x356203ec761018a) (w 0x7d2062c6a103f2 0x37406c8ad70d26 0xbc3af40dd86fe 0x11943d48db68343))) (q (q (w 0x2e4c15d80b3052e 0xdbc04281050ed6 0x16c42d985b50bb6 0x1d8c0d382bd0a42) (w 0x171c3e380030e9a 0x13943ae840708b2 0x1f424d87690342 0x1d744a5817f0ece)) (q (w 0x1f43b481a109ca 0x41604487650ece 0xecc56f88e70979 0x101c3e9828300c6) (w 0x1f1c3ae84591296 0x178424d84e50ed2 0x1784203851682ff 0x1d720d1c7670506))))) (q (q (q (q (w 0x68e0d081a30652 0x10bc25a837311c5 0xbe4059881308ca 0x69e20382b30176) (w 0x19e40b98c030975 0x4c420381a70ed6 0x105c39283290eba 0xc0d18ce50ec6)) (q (w 0x1d9c05d81a102fe 0x1f603e81050eca 0x22ba082c56f0ecd 0x1da20bfc5e10506) (w 0x36ec0d041a38cfa 0x5fe0bf87610e9a 0x1d9c03e83550346 0x11b414941a7805e))) (q (q (w 0x1f4c22c8070838b 0x68c0d387690eba 0x1c63b3807d06aa 0x1f41aa802f02fd) (w 0x12643b5402f8ece 0xbc33b87610342 0xbe038807d0ece 0x1d743e985e10111)) (q (w 0xd54038802f0d06 0x682017c76700fa 0xbe01780718816 0x2462044c53715f9) (w 0x172c5f988470abe 0x1d320bfca910bb6 0xbc0d0810519b6 0x364344879c8347)))) (q (q (q (w 0x30c6af83cb1976 0x1a0c0a740d9873a 0x69e461802e829f 0x1f40d3814f0ec1) (w 0x53e3b381a30bc2 0xbc08280d90eb9 0x1d82017c14f0342 0x1d740d3876b041e)) (q (w 0x1c4017876700fa 0x1c656b85cc805f 0x17fa03ec1db09c1 0x36645085b31b9a) (w 0x2a440bf8d2f181d 0x4ac27a41058cee 0x1dac0bfc0bb029f 0x2f9401241a18ec2))) (q (q (w 0x2a6c0db84a2804b 0x20c41198017015e 0x3d20d1c02f0426 0x1b0c20b81b303fe) (w 0x84c281815d0d2e 0x247c0178547140e 0x5760d88d8c81eb 0x3fc18f803901c9)) (q (w 0x85c4808dc308da 0x39634f83810466 0x272409781ff19fd 0x3940578dc3191e) (w 0x1b0c40289c30dca 0x1afc36086970d6e 0x3e43b440e58d76 0xe9a097c02f01f3))))))) (q (q (q (q (q (q (w 0x1a8c26085a5082a 0x8cc00b80af0276 0x183410a86450462 0x193200bc38101ca) (w 0x322057c54d08de 0x31e409784330886 0x1834057801708da 0x272200bc38101ca)) (q (w 0x181447e80551a02 0xe14234846f0b3a 0x5c2a781f302ea 0x8da00bc381005e) (w 0xe0400b8dc50176 0x1afc0958024802f 0x16c00d89c8804b 0x15401c831e815f))) (q (q (w 0x18f415480248073 0x69e2a78381002e 0xcdc35186df0605 0x8d405786a10276) (w 0x5d4234846f0b3a 0x18f4097802503e6 0xbc2a583850702 0x26dc0ba86b6815f)) (q (w 0x69c2a580af0c0a 0x2ec1c080170c7a 0xbc4f781a10eca 0x15418f40178ed6) (w 0x98407240af85fa 0x2bc2a38ca7068e 0x2be01785030702 0x329c057854b0049)))) (q (q (q (w 0x140c1c08547068e 0x5c3b58765005e 0x20f200bc7610342 0x961c0850f1a26) (w 0x135200bc8c3002d 0x77406b80db083a 0x2ec6848213111e 0x1408a80b6815f)) (q (w 0xe40f9818b0e0e 0x2ec07f80af1a12 0xe6017850f00c6 0x2de05d8cd718f5) (w 0x350a00bc0170ec1 0x1b8a072c1f9192a 0x23e2008c3030022 0x4be01780610026))) (q (q (w 0x2bcc081805b01b9 0x4bc3bf812b0176 0x20dc01780170026 0x1df400e879281bb) (w 0x5c009806101ba 0x11ac2ab4017805e 0x5e41b801681bb 0x1d82097c3a317d1)) (q (w 0xddc3944017802e 0x23460c417585ea 0x306421d803e811b 0x6862e980168317) (w 0x230401bc0370eb9 0x14e0298762834f 0x69e0d08017034e 0x1d7401b85f7016d))))) (q (q (q (q (w 0x6840d3801700a6 0x2bc3b540378ebe 0x174c029875d1b42 0xde01b875f002e) (w 0x1ca401c8357095d 0x30c51d80b705c2 0x3143f94039805e 0x14c21c870c80a7)) (q (w 0xe41bb84af0062 0x142468480b705c2 0xc601780c31476 0x1f3201cc485124d) (w 0x1adc4b78a01197a 0x14a421d83ef000e 0x2ec4348c190bf2 0x174c3af40078c0a))) (q (q (w 0x1404880d080a7 0x3d402a805b098e 0x126c05d8af10206 0x2ac4d64091876e) (w 0x5740d1895d098e 0x142424d8091033e 0x2461db8547005e 0xddc1be81171575)) (q (w 0x14241a3811f0ab6 0x304c18b84e2815f 0xaa438b80270366 0x14244ae8b0d0a8e) (w 0x574017810300aa 0x2443ae80c312ba 0xbc284849b015e 0x9bc11b40918a8e)))) (q (q (q (w 0x2ec062c02f1ad2 0x2443af40d182ba 0x15a048c037002e 0x2c2c4f2874d0bda) (w 0xedc20083a9098e 0x2c1c11b41178936 0xddc0d9411f8c8a 0x47c08a854b084a)) (q (w 0x45c3ae80b705ca 0x135c284841701ea 0xbc24d80af0a8e 0xbc28480d10176) (w 0xdc00b875f0a8e 0x57406240918122 0x246048876a816f 0x181449480f5000d))) (q (q (w 0x2443b5802f0a12 0x1e01b80170936 0x126c08b80310eb9 0x151c05b40318ebe) (w 0x163c26b80308123 0x1d72018c02f0a12 0x1daa05bc75f135a 0x1c01b80170062)) (q (w 0x4fc159816c8063 0xdc00380310176 0xbc009875e800f 0xbc07c8007800e) (w 0x1314136879a8063 0x743cd403787ba 0x1ada062c3dd10ea 0x8cc2ad864f0a96)))))) (q (q (q (q (q (w 0x108c04885a10b32 0xc401b80c50a8e 0x1c28480170936 0x370c0754017805e) (w 0x85c37480c9007e 0x209c63982330a52 0xbc1b085090132 0x17e444481210566)) (q (w 0x232018c1630ed6 0xc401bc02f02ea 0x24a46388bde8063 0x113c21d859d0b42) (w 0x14242fc88671832 0x1c00b8031005e 0x1ba4440831c802f 0x2ec00b4031909a))) (q (q (w 0x18400e8768802f 0xfe0038017005e 0x188c29380b50ec5 0x8cc11b859d026a) (w 0x584119408d8566 0x15f41b983828123 0x23403040c98af6 0x2ec01f802f002e)) (q (w 0x5e01f8007006e 0x62a01bc0f700e1 0x26443385a11572 0x18601782f90a12) (w 0x1a038c0bf006d 0x1e00b803f00c2 0x26da00bc1790019 0xfe35b879f0aa2)))) (q (q (q (w 0x22a003c0070ec9 0x244e981d90e1e 0x26da004ca4f01c6 0x22244b387f30b0e) (w 0x140c17f8af703e2 0x18601785f905f2 0x1ba405f85fd0061 0xbfc57b81f100c2)) (q (w 0xbc5ec82f90a06 0x279450a818e8063 0x4f40ee40618bda 0x1c3b180bb0ed2) (w 0x4c3bd408d8e9a 0x4c3b540d18f1e 0x150409c40eb8ebe 0x1d8c28a8253158a))) (q (q (w 0x1d8207ac08d000e 0x1d7c01780f5002a 0xedc03084c6802b 0x70207ac2530936) (w 0x145449180870d02 0x1d8c07a8769000e 0x563af808d002a 0x52043c17f0ec1)) (q (w 0x264a00ac02f01f2 0x614152815105e6 0x2cdc688813505be 0x18c28785cf0a62) (w 0x1d8c3af802f011b 0x3e43b48015000e 0x1d3448f8015805e 0x5440f876081eb))))) (q (q (q (q (w 0x280468e818681ef 0x203c26740f98c0a 0x3ec0a08535054e 0x14541298ac50272) (w 0x1d8c2e9875d0186 0x3d407b80070ebe 0x13041dc85a481ef 0x17e40ec808b0e12)) (q (w 0x1b4302803f042a 0xbc287806301f2 0x3dc00a80070ae6 0xfa036c0f504a6) (w 0x233201fc8890bf2 0xacc4138c73089e 0x94c2fc81210ae6 0xfc12584731112))) (q (q (w 0x3d405d857304a6 0xfe003806d002a 0x1e0a036c02f01d6 0x130c29e408b906e) (w 0x3d62ac85e30a2a 0x156407a81230e99 0x1c04585150bc6 0x22e03683dd002a)) (q (w 0x1dac045804b0ec5 0x1d82025c03f000e 0x1d32045c04b1186 0x22c3b1876b198e) (w 0x5400385730012 0x26036804b007e 0x28aa00ac3b10c51 0x4ec35486a714da)))) (q (q (q (w 0x16c1578005091e 0x2f94081895d00aa 0x21c09580bb15e6 0x1514019403f8ec2) (w 0x100422c80d28067 0x14c4217815a8097 0x1d74061861b0762 0x355c10984850096)) (q (w 0xd3c30c404b8ed2 0xbc30d842f1116 0x10044f2805680db 0x17b4036875d016e) (w 0x355c3b4804b0e9a 0x135c003803f0ebe 0xfe01780eb0012 0x1d343af828f0231))) (q (q (w 0xfc41b8761123e 0x12e5878786807f 0xc402bc4ad005d 0xc601785030132) (w 0x34f2036c5690eb1 0x1aa434686db00aa 0xec31c40558d46 0x168c5ef84e1132e)) (q (w 0x140c09d82350b42 0x15a01dc02f05f2 0x15e01785030132 0x223c0e581b50aa5) (w 0x17e45ec80df03ba 0x2f7c31c84e0810f 0x8dc11a82b10b42 0x402d831d0036))))))))) (q (q (q (q (q (q (q (q (w 0xbc2fc82f90a06 0xac402180908003 0x21c00080550076 0x140c04c82f90bf2) (w 0x602b802f17b2 0xe8c1ae807d0aad 0x1eac4cb89450b3e 0xbc5ec82f90a06)) (q (w 0x405f80370077 0x26417c85730062 0x1c01f802f0a06 0x35a463740018012) (w 0x136c20d4031826e 0x80435b86f9030e 0x230c20b82a90e2e 0xc417e870705ee))) (q (q (w 0x140c2c7806302aa 0x168450e403f805e 0x5c2021c7070466 0x34cc0a18cbf0b5a) (w 0x1c5c08a82010db6 0x10c51d84170552 0x140c03180ff0062 0xbc1528729065e)) (q (w 0xfc281806302aa 0x12140ce403f805e 0x15cc01f80ea8087 0x40048007005e) (w 0x15637385a4807f 0xe2201fc0bb007d 0x15cc57b846d0146 0xf2c19782ed00c6)))) (q (q (q (w 0xbe4281872906a2 0x1641d54057805e 0x1c842f3801d08ae 0x1b451a80c50eba) (w 0x12e1ee85730096 0x306c3ea80790e1d 0xbc04c85730096 0x28ec24f8be90062)) (q (w 0xcbc176846519b6 0x140c39483510796 0x1c4017805705f2 0xbe404c80570076) (w 0x242818001007e 0x60038573005e 0x277c53683f10dc9 0xd4081400797ca))) (q (q (w 0x4c3ca400981fa 0x10c45c2402f8efa 0xd6588891c8063 0xe2c243863515f5) (w 0x1a01dc67b069a 0x1c4c3c74007825a 0x12e00082d6807f 0x149454a80578356)) (q (w 0x130c13c83fb0ac2 0x16600082870bd2 0xa1c0a388730101 0x16e00089ed0bc6) (w 0xbe40808019006d 0x6603183cb1476 0x329c35f80070365 0xe042a38347140e))))) (q (q (q (q (w 0xde1e78358800f 0x88c13186310379 0x401b864280db 0x1b5c6e18d3c806f) (w 0xffc35c86e905e6 0x277c5f280b9015a 0x53c6a889ff153a 0x23fc3b187610256)) (q (w 0x1640c683a9076e 0xbbc16f84bf0b66 0x14c431683b109e6 0xca038c001028a) (w 0xbcc18d84dd06e6 0x6046a889ff07fe 0xc941028071007e 0x12fc16f82ef006e))) (q (q (w 0x18b42d985b90b82 0x14c41d8805909e6 0x4c1d48145050e 0x403640338002) (w 0xdc05282dc806f 0x2e442f484c3016a 0x41d4814509f6 0x11bc4268010806f)) (q (w 0x277c41e80b9015a 0x4ac303814f000e 0x741db87650702 0x2f1c0d94007806e) (w 0x281c39280af0262 0x1d9416f854715ba 0x1d8422c8bfd0ba6 0xcc01b801d000e)))) (q (q (q (w 0x1da400e80eb0ed2 0xf44066800c800f 0x87c13f80f30692 0x1c3a680118002) (w 0xce47c8768800f 0x354400b4007800e 0x4ca00bc3a905de 0x1a40bd81e300fe)) (q (w 0x674023804d16ca 0xea41778d511b6a 0xc421880f10bda 0x248201bc001043e) (w 0x12fc08483630c56 0x138409281a903c6 0xdcc1798bcb02f6 0x129c424849501de))) (q (q (w 0x28dc2178455123a 0x10c40188151006e 0x17b41d4828702ca 0x3c4298850f043e) (w 0x2744f940318002 0x4ac000850f1476 0xde08d878f02b2 0x4ac51d80ab0061)) (q (w 0xdc24d874d0ec6 0x1da40038013011a 0x9609580248027 0xea43b2874d0bda) (w 0xd5c66540318236 0x27cc41e889d007a 0x4ac2b58be51476 0x4c018802f1162)))))) (q (q (q (q (q (w 0x4e0038769003a 0x1da4009818d0ec1 0x324c2bc80c88063 0x151c4d0813100ea) (w 0x60c1eb8bff05be 0x10045fe85d30e4a 0x1d943b0837908b2 0x18c1d485ef050e)) (q (w 0x29fa01bc0010a1e 0x354400b82a501d2 0x5e2f483a905be 0x4c00380370ed1) (w 0x1843b040078062 0x1da400980070e9a 0xcc3b4801d01d6 0x428c8516800f))) (q (q (w 0x2e00585f48027 0x7620185df0025 0x1d9a018c0cf00e5 0x1d9a019c007003a) (w 0x70c4d64007800e 0x35401a8a70806f 0x18c08189f30156 0x100c1d485df0256)) (q (w 0xd401b8760806b 0xce0198769000e 0x51434083b10111 0x5ac1b340358002) (w 0x87c08783490bf6 0x148428c81450bc2 0x1440cb40378002 0xf648d831f02a2)))) (q (q (q (w 0x36201fc3cd02ed 0x429085190cfa 0x252c12082bc808f 0x17ea026c0010546) (w 0x43c27e832503d6 0x14640a285e1043e 0x22f2028c0010a42 0x18623680b305f2)) (q (w 0x4ac030883d0f15 0x66c3c2406188da 0x11c19d805100c2 0x1d7c00185190a42) (w 0x1da4003804d0066 0xadc53140618002 0x427b40698002 0xa0409583c680db))) (q (q (w 0x2cc66d87570bc2 0x1c6000846d00c6 0x11b403882d30f15 0xb3c13e40718006) (w 0xa041e88d49047a 0x336c3a985e1043e 0x18403680710f06 0xcc3af8003050e)) (q (w 0x43b48007009a 0xa8464b878e80c3 0x19f428e8047020a 0xf2023c0010006) (w 0x1e5401ec4ff0702 0x51428c85210ffe 0x417c804719b6 0x1ffc028875a80db))))) (q (q (q (q (w 0x428c85210676 0x1c6458879480a3 0x1c40cc8bc90ead 0xbe4023806d00a2) (w 0xcc3af876900c2 0x382023c001000e 0x1d4c66d80518a32 0x1e242ed86710332)) (q (w 0x1da4030804d008e 0x400380330ebe 0x1460008050808f 0x1d5409580df13e6) (w 0x305c3c186710332 0x13403080470f1e 0x1c001875f0ed2 0x1342003c0010066))) (q (q (w 0xa1c27680b500ba 0x40a280070c3a 0x243c21684f48067 0x1c09589df1982) (w 0x88c066824c808f 0x18146428046809b 0x11a02ec761000e 0x11e003860513b2)) (q (w 0x11c3c180590f09 0x360405a404780ba 0x17402387790ef6 0x3ac0008007028a) (w 0x1d846038006808f 0x7140584047808e 0x166003876101be 0x1eac37f858701b9)))) (q (q (q (w 0x1d8c17c8bd90592 0x1dac3b2805b11fe 0x11c02c80df04ca 0x1804171878280bb) (w 0x1743c4878500b6 0x10d202cc04700b2 0x2e408080ad195a 0x37c0958607162e)) (q (w 0x11e3b08059008e 0xd7a02cc1f109d1 0x35405583f714ce 0x100402f8aad0206) (w 0x1bc4ff811c80b7 0xcac528807b029a 0xe54098871f08fe 0x17653b8401041a))) (q (q (w 0x174392812900b5 0xec42db88ff14ee 0x1d7c3b2808f0c8e 0x11c0a2825301d6) (w 0x4018405b8002 0x16bc02481aa8063 0x2ac08a87ae8093 0x34024822106b2)) (q (w 0x220c63982a704c6 0x15044548527057e 0x9b43b180b5028e 0x41d88145000e) (w 0x23fc4b487628093 0x1243b5803b0cf6 0x11c02d87650762 0x17cc09380268077))))))) (q (q (q (q (q (q (w 0xc429589ff0d7e 0x1c3af8401083e 0xb0c0af84650a12 0x151c4c282bf0582) (w 0x142400384d71676 0xf9a024c0eb00a6 0x9b40f7876309da 0x14e00380490a12)) (q (w 0x5bc0ca80650e49 0x150c16e8add037e 0x148c1a2826305be 0x130c27680b50066) (w 0x15cc0a280070c3a 0x15245f440338002 0x1bfc62a8b890746 0xbe43d582c9132e))) (q (q (w 0xcc3b1850901be 0xec02480530a12 0xce00380470936 0x1d9a01dc0010099) (w 0x1bbc02a40338066 0x1e7c2aa87110dea 0x11e3028409136e 0x9540ac815301a2)) (q (w 0x404049809d04ae 0x4031850f1476 0x5540d78a088093 0x143c0ac845f1342) (w 0x33ac174404d80c6 0x324c00d879117e2 0x117c4d0804d0106 0x1814031850f02b2)))) (q (q (q (w 0x134075401b8002 0xedc02481290ec6 0x11c3b54053800e 0x54c12b82551886) (w 0x404049809d02a2 0x143c00383b71476 0x402984d700c6 0x1d7c0478760808f)) (q (w 0x11e02980470256 0x1e2c00dc01b0091 0x23c3c24049805e 0xbc3be80490236) (w 0xbe00383b7008e 0x254013c0270c91 0x95c12a89b70f3e 0x243c51d8101013a))) (q (q (w 0x18141428409076e 0x11e000850b00c6 0x126003802f0256 0xafc23280d50be5) (w 0x2cec4c283870802 0x137a029c7630ec2 0x151c09a841f08ee 0x142c143815908be)) (q (w 0x12402940558002 0x1c0178047024e 0x15cc28f80550ef6 0x11e019802f000e) (w 0x1f3468385751935 0x95c4db879f08ca 0x102451d8101013a 0x142c0318605050a))))) (q (q (q (q (w 0x32fc14e40498002 0x10bc44189fb0af2 0xd9c15288e3146e 0x3941ff817905e6) (w 0xea4031850b0c0a 0x220a029c0010bd2 0x25c456843b0aee 0x1e7c4b78a3104ae)) (q (w 0x35c00b805308ca 0x12427380ff01aa 0xa1c1d485e9004a 0x181414280e50812) (w 0x1c017850b00c6 0x106401340178002 0x9544db879f07de 0x28ec080809d04ae))) (q (q (w 0x18c3028285121e 0x324a012c0010a16 0x15d42bb829d197e 0x26c64d8413055a) (w 0x3944db879f07de 0x142c0318605050a 0x134c44140278002 0x104421d8135152a)) (q (w 0x95c14f8097030a 0x35c01382bf0582 0x9427380ff01aa 0x5c393811b0ef2) (w 0x39414280470986 0xde403186050812 0xbc00382870a16 0x5e07580010066)))) (q (q (q (w 0x233419987911925 0x143c30288830372 0xcc2498006804f 0x2f54019402f802e) (w 0x7b2023c01701be 0x2b405c81130222 0x38c5278101008e 0x5c06f803300c6)) (q (w 0x40a00bc02f000e 0x5640958063013a 0x18c08080010a0e 0x5c3b3402f8256) (w 0x9a019c74d002f 0x18c204890708d2 0x4a402c40278a1e 0x102400c82f915ee))) (q (q (w 0x12fc432404780c6 0x108c28f82df083e 0xa1c26b83cb0a8e 0x2a451d40498002) (w 0x65c0f2804080a7 0x40b5827f0326 0x46008875e8083 0x14e400080ed072d)) (q (w 0x5ac00887650ec6 0x1041d880070fce 0xf44143803b001a 0x514087821f04fe) (w 0x3402084fb0002 0x9fc087803b07a2 0x410f8287028a 0x111c01380ea8023)))))) (q (q (q (q (q (w 0x1d7c1478760804f 0xec60380268077 0x5c0198011000e 0x14c5f28c2e804f) (w 0x440138cab0256 0xee00380170066 0x375a020c0470ec5 0xdcc4dc84570a66)) (q (w 0x122c16c83ab0e4a 0x1ca416f85e70cf6 0xbe41e5876b0252 0x1f9c3b180410032) (w 0x43b08007076e 0xec3b040198eca 0x15cc02487628083 0x9c3f3803b0032))) (q (q (w 0x1c01980170022 0x4bc4cb40478002 0x19c1cb40498f56 0xcbc02480d51282) (w 0x4c424582d90e52 0x1c943b582f90796 0x11c000821f0ec6 0x641bc81750082)) (q (w 0x1f9c14380270076 0x400b80330022 0x5c01980110a1e 0x2dc455a40118ece) (w 0x162c05040178be2 0x1334175892d168a 0xda42ff85b3157a 0x51428c85210026)))) (q (q (q (w 0xc003861d050e 0x1d7a00cc0010022 0x1d8a00ec011003a 0x82c3b0874d005e) (w 0x1d7c00e80110006 0xbc00b8784804f 0x100c01885df0752 0x5e00380110006)) (q (w 0x1e2c3c1812b0089 0xc2ef83a9002e 0xe200bc0110806 0x177c00b802f93fe) (w 0x5e00884030062 0x31c2308a1b0879 0x1c008861d0936 0x177c0174017802e))) (q (q (w 0xbe00884030062 0x9c01780170ec1 0x5e3af874d003a 0x165c3b181c50ed5) (w 0x37c00182870a32 0x41c0008011002e 0x7600b80110006 0x5c17c803d0ec9)) (q (w 0x5142908519003a 0x442b780010022 0x5e66d8016804f 0x301c3c54027804e) (w 0xc003801d004e 0xb400c401d8022 0x1d8c00e80170022 0x5e3a680110006))))) (q (q (q (q (w 0x3200cc0370021 0xb643ef80e70682 0x760008281043e 0x8f4186803f0861) (w 0xa1c28e80a71a92 0xa0410f83d10bc2 0x9e00080170022 0x87c2f084030015)) (q (w 0x643af80010502 0x5c140821f07a2 0x1daa005c0010022 0xc67280070a72) (w 0x9c3b2800b0ade 0x4400b82810032 0xa041e8801d0002 0x40088017043e))) (q (q (w 0xa1c5b383e2800f 0x9c4441400b8002 0x1d72008c0010852 0x1d343478017800e) (w 0x15c459c85808033 0x41274027892e 0xbe0008286805b 0x882018c001043d)) (q (w 0x40a440338002 0xe6000830c806f 0xc9201dc0010485 0x4193403d8002) (w 0x106000833e807f 0xed2022c0011451 0x41e240478002 0x14e000809e8093)))) (q (q (q (w 0xd2a02ac0010fcd 0x41e940598002 0x176000827880b7 0x6ea02fc0010501) (w 0x429140618002 0x1b6000851880cb 0x9fa037c0010289 0x408740718002)) (q (w 0x1d6000834880e7 0xefa000c0010139 0x643b040798896 0x1f6194876c80f7) (w 0x54445838b00c1 0xec40378681006a 0x1b40238050802b 0xec403780070d06))) (q (q (w 0xec42268010806b 0x543b4801700de 0x1d9c1ee80eb00f6 0x132008c07b0416) (w 0x1c3ae80158196 0x1d8c0468768809b 0x441ee80eb009a 0x5426b801a809b)) (q (w 0x56026801107ba 0x6e003879900b1 0xcb466685630f99 0x25bc0d5804b0656) (w 0x102400d85450aba 0xfec2f480630a1e 0xbc3b184c300ba 0x5400b83dd0032)))))))) (q (q (q (q (q (w 0xf740758011009a 0x4603d820b0ece 0xbec3af8cdb0069 0x5603d8011000e) (w 0x6e3b1800305f5 0x1ec0088007002a 0x177c20280128023 0x1d340088764802b)) (q (w 0x167c03c87cc8023 0x109c26f8ae306ae 0x428585470f7e 0x33c2000c159070e) (w 0xddc2a68d61194e 0x86461a870919de 0x43421c868d0d26 0xf041df82e5022a))) (q (q (w 0xf845fb40358a1a 0x2a6a025c44d112e 0x34b42d183a105ca 0x136226895f0786) (w 0x722028c07d0ef1 0x349c173405986a6 0x11d437b86fd0d22 0x182c26e83570f9a)) (q (w 0x2aec06d85990b36 0x151c3da864f13ba 0x2f466983c080bb 0x166c65984dd04ae) (w 0xddc02c40618b32 0x151c0304059895e 0xb8456e81b280c3 0x2b8c02c407986fa)))) (q (q (q (w 0x1844a48079017a 0x643ae805d0586 0x2e440038547140e 0x1661ee80110ae6) (w 0x1afc0af8bcd0099 0x151c503841f0a56 0x16400b8b3b0586 0x1d8c00885731722)) (q (w 0x13603d80150ece 0xb60d580330059 0x55c0d580330089 0x1da43928131010a) (w 0xb7c472850915ba 0xd1417880230052 0x1c017806f099a 0x13b4032801100f6))) (q (q (w 0xcaa014c04d0986 0x13c4182816900ae 0xb2019c5e909de 0x652016c04102d2) (w 0xcc01683bb03d2 0x540148797010a 0xbc401188e50bd2 0xbc03784cd068a)) (q (w 0x15cc03d8647000e 0x130c27680650022 0x2df412c4023809a 0x112421b85091846) (w 0x181400388830eba 0x8440a887670022 0x6940d680530776 0xd14011861d0a86))))) (q (q (q (q (w 0x239426680650a4e 0x13426185e909da 0x1c017806f002a 0x1ec32380110ae6) (w 0x1d7400087628047 0x4400c80070a16 0x972000c02307ba 0x138c2d082f3148e)) (q (w 0x564202848509be 0x1d9c3b185470a02 0x1ec01180110002 0xb606b86f08053) (w 0xe7c1ff82f304e5 0x3fc01a80d50736 0xb405e8a3b07c2 0x8c2858063090a))) (q (q (w 0xa4003875d0bd2 0xc3b3801100f6 0x2f4025402d8052 0x15dc0c44033866a) (w 0xfbc2a28c9b0aea 0x181414289b70f3e 0x5c418140358a16 0x61436d86e10af2)) (q (w 0x34b412b86bf115a 0x139c21d80ff0c42 0x102401a82c1012e 0x18c01280e5050a) (w 0x142c30283dd0032 0x130c26b8023005a 0x9600880010bd2 0x181407287a30065)))) (q (q (q (w 0xb0428580630812 0x17a40128063006a 0xf7400c80010986 0x6008802d0046) (w 0x401480030ecd 0x1ec00382fa8003 0x5f41ec40238002 0x11c009802b0652)) (q (w 0x8c2f7852100da 0x4400c800700de 0x336c194876e8027 0x4c01180030ebe) (w 0x1daa000c001000e 0x1d9c0008007001e 0x1e3c06f8d5e8027 0x545d987810eee))) (q (q (w 0xc290806d00f6 0x4003802f0026 0x14340178378802b 0x118c0a5800c8047) (w 0x9c03b87d7009e 0x43b5400d8092 0xc003800c8003 0x5cc33c84050bbe)) (q (w 0x120c06080110ae6 0x1ec017810b0042 0x142000c0010026 0xe0008019000e) (w 0xc3af8cdb0035 0x1d3400380150002 0x3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,182),(2,3173083187703512612868),(3,213),(4,2147647495),(5,76473782525639218102042709),(7,17114497145),(11,84),(14,140204444147844),(17,136347025481745),(23,245),(24,1499315),(27,1417381),(28,9076897063741529702548),(29,136901815623813),(30,16980091054),(31,1107986675685253270),(33,69521536631052732615360553),(42,1892535),(45,968375087236694166),(47,16711622839),(51,4665503911648129457602633107906601),(52,140754468872379),(53,8389304380),(55,1351720),(56,12416639016),(57,12617965608),(58,101167351889960),(179,100617059360808),(189,1035923583015108649),(200,472950223541218124266982146088),(243,1080943082385776678),(259,132503634845841),(270,16979255381),(290,4464607518428148318249),(348,14363033704),(388,9445818456959444811921),(392,16912130108),(404,712789),(433,42540285934638239735802494555430191254),(466,62871669742819887916654734),(536,12819292332),(552,5704392712),(626,8322211925),(655,1117024664621465641),(668,455617247499303317252655079511),(693,2751725573),(747,41875671909497197328798857572949999657),(968,68727664648261),(1008,828760198038405174),(1093,139103322218702),(1104,1153058410315260088),(1187,68725181661204),(1203,38387490413869084560539692),(1216,1153060609606951100),(1236,14228299911),(1290,118209782145156),(1378,14429642806),(1427,69825498636373),(1437,572025879736934462),(1453,1139543211977179324),(1457,50583239294995),(1474,968378385771675814),(1707,141303419248764),(1754,999917328870719671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x9d450a801f0321 0x1c40188167007e 0xf418840038bda 0x1bc003875d0006) (w 0x1cc153807100ea 0xca43af40038002 0x19a001c003002e 0xe2c1b1400d8262)) (q (w 0x2d6c4c0888b0b76 0x14c434080010bda 0x402a800c8023 0x1c4d4400d8006) (w 0xe402d803f02f6 0xc02a802f01e2 0x4e000805f0bda 0xb6407685d70075))) (q (q (w 0x141415c4015803a 0x1200cc7630ece 0x110407e800916c6 0x94c09580bd0ad6) (w 0x1d840018001002e 0x441b883a4800b 0x81c2c9888b08b6 0x1c9409383950612)) (q (w 0x18c05e84510206 0x355c3b4853100d2 0xc0008253158a 0x912004c765090a) (w 0x1e446da896705e6 0xf0c1cd859f073e 0x11344a382ad056a 0x2430280bd00d6)))) (q (q (q (w 0x402a8763002e 0x1d7c00284850006 0x14fc301800a8013 0x10c4327803d006e) (w 0x4c402182bf05aa 0xc28f80230e4a 0x1543b185470ae6 0x340f3400b8002)) (q (w 0xafc5c2827702a2 0x15cc00587691676 0x17b400284850012 0x1d8c3af8ac50a0a) (w 0x402a803104a6 0x3c3b58003002e 0x62002c0070ece 0xc0008055000e))) (q (q (w 0x4c002c00507ba 0x2c9c3b040098ebe 0x17c2f088a10d06 0x1d740048001000a) (w 0x140429c400b800e 0x17c001800b0eca 0x1c3ae84e5000a 0x402a87630012)) (q (w 0x1dac00a87e08017 0x1d74004821d0016 0x1540188253000e 0x1402f85e10006) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h32 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613238 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1206 u32 32),Z2250,Z3104⟩,⟨(R Z349 u69 69),Z1424,Z2413,Z3304⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1785,Z2654,Z3767⟩,⟨Z992,(R u36 Z2028 36),(R (R Z2885 u64 64) u184 184),Z4132⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1268 121),(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u85 Z1490 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩,⟨(R u79 Z774 79),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u114 Z2688 114),Z3900⟩,⟨(R u21 Z1050 21),(R u57 Z2074 57),(R u57 Z2927 57),(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1326,(R u14 Z2342 14),Z3208⟩,⟨(R u12 Z474 12),Z1566,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3525⟩,⟨(R u114 Z922 114),(R u101 Z1935 101),(R u114 Z2798 114),Z4039⟩,⟨(R u85 Z1107 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2943 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1368,(R Z2379 u78 78),Z3252⟩,⟨Z528,(R u36 Z1723 36),(R (R Z2618 u59 59) u179 179),Z3649⟩,⟨(R Z957 u17 17),(R Z1983 u167 167),Z2841,(R (R Z4070 u32 32) u96 96)⟩,⟨(R Z1154 u151 151),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3029 121),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1221,(R (R Z2271 u76 76) u100 100),(R u57 Z3112 57)⟩,⟨Z402,(R (R Z1443 u76 76) u96 96),(R u79 Z2417 79),(R Z3315 u96 96)⟩,⟨(R (R Z669 u69 69) u78 78),Z1810,(R u36 Z2664 36),Z3810⟩,⟨(R (R Z1015 u28 28) u148 148),Z2035,Z2895,Z4140⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1280 121),(R u101 Z2320 101),Z3186⟩,⟨Z455,(R u14 Z1506 14),Z2467,Z3495⟩,⟨(R u14 (R u12 Z788 12) 14),(R u101 Z1895 101),Z2767,Z3909⟩,⟨(R u85 Z1066 85),(R u121 Z2093 121),(R u121 Z2931 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1336,Z2346,Z3225⟩,⟨(R u14 Z478 14),(R (R Z1576 u15 15) u32 32),(R u114 Z2586 114),Z3606⟩,⟨(R u114 Z927 114),(R u101 Z1939 101),Z2812,Z4048⟩,⟨(R u85 Z1111 85),Z2152,(R u121 (R u114 Z2974 114) 121),(R u85 Z1111 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1375,Z2385,Z3260⟩,⟨(R u79 Z551 79),(R (R Z1737 u33 33) u50 50),Z2630,Z3665⟩,⟨Z969,(R u101 Z1995 101),Z2851,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u85 Z1159 85),Z2197,(R u121 Z3039 121),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1235,Z2276,(R u121 Z3137 121)⟩,⟨Z406,(R u21 Z1449 21),(R u79 Z2424 79),Z3319⟩,⟨(R u14 Z683 14),(R u36 Z1819 36),(R u114 Z2674 114),Z3820⟩,⟨Z1036,Z2051,Z2908,Z4162⟩⟩,⟨⟨Z87,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3193⟩,⟨(R u12 Z463 12),Z1518,Z2480,Z3501⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),(R u114 Z2790 114),Z4025⟩,⟨(R u21 Z1078 21),(R u121 Z2106 121),(R u121 Z2935 121),(R u21 Z1078 21)⟩⟩,⟨⟨Z141,Z1340,Z2356,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z506 u76 76) u78 78),Z1592,(R u114 Z2591 114),Z3611⟩,⟨Z936,(R u37 Z1959 37),Z2823,Z4055⟩,⟨(R u21 Z1130 21),Z2164,(R u121 Z2978 121),(R u21 Z1130 21)⟩⟩,⟨⟨Z289,Z1384,Z2394,Z3291⟩,⟨(R u79 Z557 79),(R (R Z1760 u97 97) u100 100),Z2642,Z3689⟩,⟨Z979,(R u101 Z2000 101),(R Z2858 u117 117),Z4120⟩,⟨(R u85 Z1170 85),Z2205,Z3085,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1248 57),(R u37 Z2287 37),(R u121 Z3150 121)⟩,⟨(R Z429 u137 137),(R u85 Z1482 85),(R u79 Z2428 79),Z3325⟩,⟨(R u79 Z759 79),(R u36 Z1831 36),Z2680,Z3825⟩,⟨Z1040,(R Z2060 u100 100),(R u57 Z2923 57),Z4166⟩⟩,⟨⟨(R u1 Z92 1),Z1315,(R u14 Z2336 14),Z3204⟩,⟨(R u14 (R u12 Z470 12) 14),Z1544,Z2485,Z3519⟩,⟨Z897,(R u37 Z1913 37),Z2794,Z4032⟩,⟨(R u21 Z1085 21),Z2124,(R u121 Z2939 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2367,Z3242⟩,⟨(R u12 Z516 12),(R u79 Z1598 79),Z2604,Z3635⟩,⟨Z945,(R u37 Z1970 37),Z2837,Z4063⟩,⟨(R u21 Z1141 21),Z2168,(R u121 Z2982 121),(R u21 Z1141 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1391,(R Z2408 u15 15),Z3296⟩,⟨(R u12 Z570 12),(R u36 Z1773 36),Z2646,Z3755⟩,⟨(R Z983 u81 81),Z2019,Z2875,Z4124⟩,⟨Z1189,Z2219,Z3100,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1214,Z2252,Z3105⟩,⟨Z373,Z1429,Z2414,Z3307⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1791 u33 33),(R u36 Z2655 36),Z3769⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z2029 36),Z2887,Z4134⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1271 121),(R u101 Z2310 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R u85 Z1493 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u79 Z775 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2691,Z3901⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2076 57),(R u57 Z2928 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z117 65),Z1328,Z2343,Z3209⟩,⟨(R u12 Z475 12),Z1571,(R u121 (R u114 Z2516 114) 121),Z3545⟩,⟨Z923,(R u101 Z1936 101),(R Z2803 u117 117),Z4041⟩,⟨(R u85 Z1108 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1369,(R Z2380 u78 78),Z3257⟩,⟨Z532,(R u36 Z1725 36),(R (R Z2619 u59 59) u179 179),Z3651⟩,⟨(R Z959 u17 17),(R u101 Z1985 101),Z2842,(R (R Z4072 u32 32) u96 96)⟩,⟨(R u85 Z1156 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3036 121),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1224,(R (R Z2273 u76 76) u100 100),(R u57 Z3117 57)⟩,⟨Z403,(R (R Z1445 u76 76) u96 96),(R u79 Z2418 79),(R Z3316 u96 96)⟩,⟨(R u14 Z672 14),Z1811,Z2665,Z3813⟩,⟨Z1017,Z2045,Z2900,Z4150⟩⟩,⟨⟨(R u65 Z69 65),(R Z1282 u81 81),(R u101 Z2322 101),Z3187⟩,⟨Z459,Z1507,Z2473,Z3496⟩,⟨(R u14 (R u12 Z790 12) 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2768,Z4017⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2096 121),(R u121 Z2932 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z128 65),Z1337,(R u14 Z2347 14),Z3231⟩,⟨Z479,(R (R Z1577 u15 15) u32 32),(R u114 Z2588 114),Z3608⟩,⟨(R u114 Z928 114),(R u101 Z1941 101),Z2813,Z4049⟩,⟨(R u85 Z1112 85),Z2154,(R u121 Z2975 121),(R u85 Z1112 85)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1376,Z2387,Z3261⟩,⟨Z554,(R u114 Z1755 114),Z2636,Z3666⟩,⟨Z970,(R u101 Z1996 101),Z2852,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u85 Z1166 85),Z2198,(R u121 Z3040 121),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1239 57),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨(R u1 Z408 1),(R Z1470 u157 157),Z2425,Z3321⟩,⟨(R u14 Z684 14),(R u36 Z1821 36),(R u114 Z2675 114),Z3821⟩,⟨Z1037,Z2052,Z2909,Z4163⟩⟩,⟨⟨Z88,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3198⟩,⟨(R u14 Z465 14),(R u14 Z1519 14),Z2482,Z3505⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u37 Z1908 37),(R u114 Z2791 114),Z4027⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),(R u121 Z2936 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1341,Z2358,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z507 u76 76) u78 78),(R u79 Z1595 79),(R u114 Z2592 114),Z3612⟩,⟨Z941,(R u37 Z1960 37),Z2824,Z4056⟩,⟨(R u21 Z1131 21),Z2165,(R u121 Z2979 121),(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1388,Z2399,Z3292⟩,⟨Z558,Z1765,Z2643,Z3697⟩,⟨Z980,Z2011,Z2859,Z4121⟩,⟨(R u85 Z1171 85),Z2211,Z3090,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1251 57),(R u37 Z2290 37),(R Z3155 u117 117)⟩,⟨(R u65 Z434 65),(R u85 Z1484 85),Z2435,Z3327⟩,⟨(R u79 Z771 79),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2682,Z3854⟩,⟨Z1041,Z2064,(R u57 Z2924 57),Z4167⟩⟩,⟨⟨(R u1 Z102 1),Z1316,(R u14 Z2339 14),Z3205⟩,⟨(R u14 (R u12 Z471 12) 14),(R (R Z1547 u78 78) u96 96),Z2486,Z3521⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1932 101),Z2795,Z4033⟩,⟨(R u85 Z1103 85),Z2135,(R u121 Z2940 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3245⟩,⟨(R u12 Z520 12),(R u79 Z1599 79),Z2613,Z3639⟩,⟨Z946,(R u37 Z1971 37),Z2838,Z4064⟩,⟨(R u21 Z1142 21),Z2169,(R u121 Z3026 121),(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z335 79),Z1392,Z2409,Z3298⟩,⟨(R u12 Z576 12),(R u36 Z1774 36),Z2647,Z3756⟩,⟨(R Z985 u81 81),(R u36 Z2022 36),(R (R Z2880 u64 64) u184 184),Z4126⟩,⟨Z1195,Z2220,Z3101,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1215,Z2255,(R u57 Z3106 57)⟩,⟨Z400,Z1435,(R u79 Z2415 79),(R Z3312 u96 96)⟩,⟨(R u79 Z656 79),Z1808,Z2656,Z3773⟩,⟨(R (R Z1013 u28 28) u148 148),(R u36 Z2030 36),Z2888,Z4137⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1274 121),(R u101 Z2313 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),Z1496,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3489⟩,⟨(R u79 Z776 79),(R u101 Z1889 101),(R Z2698 u100 100),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1331,(R u14 Z2344 14),Z3210⟩,⟨(R u14 Z476 14),(R (R Z1574 u15 15) u32 32),(R u114 Z2579 114),Z3547⟩,⟨(R u114 Z924 114),(R u101 Z1937 101),Z2806,Z4043⟩,⟨(R u85 Z1109 85),Z2145,(R u121 Z2945 121),(R u85 Z1109 85)⟩⟩,⟨⟨Z173,Z1372,Z2382,Z3258⟩,⟨(R Z538 u15 15),(R u36 Z1727 36),Z2626,Z3661⟩,⟨(R Z962 u17 17),(R u101 Z1986 101),Z2849,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u85 Z1157 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3037 121),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1227,(R (R Z2274 u76 76) u100 100),(R u57 Z3118 57)⟩,⟨Z404,(R (R Z1446 u76 76) u96 96),Z2420,Z3317⟩,⟨(R u14 Z675 14),(R (R Z1813 u97 97) u100 100),(R u36 Z2666 36),Z3816⟩,⟨Z1020,Z2046,Z2906,Z4152⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2325,Z3188⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1510 14),Z2477,Z3498⟩,⟨(R u14 Z792 14),Z1905,(R (R Z2776 u50 50) u53 53),(R (R Z4019 u32 32) u96 96)⟩,⟨Z1076,(R u121 Z2100 121),(R u121 Z2933 121),Z1076⟩⟩,⟨⟨(R u65 Z129 65),Z1338,(R u14 Z2348 14),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z495,(R (R Z1578 u15 15) u32 32),(R u114 Z2589 114),Z3609⟩,⟨(R u114 Z929 114),Z1957,Z2814,(R (R Z4050 u32 32) u96 96)⟩,⟨Z1128,Z2158,(R u121 Z2976 121),Z1128⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1378,Z2388,Z3262⟩,⟨(R u79 Z555 79),(R u114 Z1757 114),Z2639,Z3668⟩,⟨Z971,(R u101 Z1997 101),(R Z2855 u117 117),Z4115⟩,⟨(R u85 Z1167 85),Z2200,(R u121 Z3041 121),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1242 57),(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨(R u1 Z415 1),(R u85 Z1475 85),(R u79 Z2426 79),Z3322⟩,⟨(R u14 Z687 14),(R u36 Z1822 36),(R u114 Z2677 114),Z3822⟩,⟨Z1038,Z2057,Z2910,Z4164⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2333 14),Z3199⟩,⟨(R u14 Z466 14),(R u14 Z1520 14),Z2483,Z3506⟩,⟨Z883,(R u37 Z1910 37),(R u114 Z2792 114),Z4030⟩,⟨(R u21 Z1081 21),(R Z2112 u97 97),(R u121 Z2937 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1355,Z2361,Z3239⟩,⟨Z512,(R u79 Z1596 79),(R u114 Z2593 114),Z3613⟩,⟨Z943,(R u37 Z1961 37),(R Z2829 u53 53),Z4058⟩,⟨(R u21 Z1133 21),Z2166,(R u121 (R u114 Z2980 114) 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1389,(R Z2404 u15 15),Z3293⟩,⟨(R u12 Z566 12),(R u36 Z1770 36),Z2644,Z3703⟩,⟨Z981,(R u36 Z2016 36),Z2862,Z4122⟩,⟨Z1180,Z2217,Z3097,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1256 u17 17),(R Z2299 u173 173),Z3158⟩,⟨(R u65 Z440 65),(R u85 Z1487 85),Z2439,Z3328⟩,⟨(R u79 Z772 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u114 Z2684 114),Z3866⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),(R u57 Z2925 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1317,Z2340,Z3206⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R Z1550 u78 78) u96 96),Z2487,Z3522⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1933 101),(R u114 Z2796 114),Z4034⟩,⟨(R u85 Z1104 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2941 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2372,Z3246⟩,⟨(R u12 Z521 12),(R Z1601 u96 96),(R (R Z2615 u59 59) u179 179),Z3641⟩,⟨Z954,(R u37 Z1972 37),Z2839,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u21 Z1143 21),Z2170,(R u121 Z3027 121),(R u21 Z1143 21)⟩⟩,⟨⟨(R u79 Z343 79),Z1393,Z2411,Z3301⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u36 Z1775 36),Z2652,Z3757⟩,⟨(R Z988 u81 81),(R u36 Z2023 36),(R (R Z2881 u64 64) u184 184),Z4129⟩,⟨Z1201,Z2221,Z3102,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1218,Z2261,(R u57 Z3111 57)⟩,⟨Z401,(R (R Z1441 u76 76) u96 96),Z2416,(R Z3314 u96 96)⟩,⟨(R u79 Z660 79),Z1809,(R u36 Z2657 36),Z3774⟩,⟨(R (R Z1014 u28 28) u148 148),Z2031,Z2889,Z4139⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1277 121),(R u101 Z2316 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),Z1500,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3491⟩,⟨Z777,(R u101 Z1891 101),Z2753,Z3908⟩,⟨(R u85 Z1062 85),(R Z2086 u33 33),(R u121 Z2930 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1335,(R u14 Z2345 14),Z3211⟩,⟨(R u14 Z477 14),(R Z1575 u32 32),(R u114 Z2580 114),Z3560⟩,⟨(R u114 Z925 114),(R u101 Z1938 101),Z2811,Z4046⟩,⟨(R u85 Z1110 85),Z2148,(R u121 Z2973 121),(R u85 Z1110 85)⟩⟩,⟨⟨Z179,Z1373,Z2383,Z3259⟩,⟨(R u79 Z550 79),Z1730,Z2627,Z3663⟩,⟨Z967,(R u101 Z1987 101),Z2850,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u85 Z1158 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3038 121),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨Z35,(R Z1230 u96 96),(R (R Z2275 u76 76) u100 100),(R u121 Z3132 121)⟩,⟨Z405,Z1447,(R u79 Z2421 79),Z3318⟩,⟨(R u14 Z681 14),(R (R Z1814 u97 97) u100 100),(R u36 Z2667 36),Z3817⟩,⟨Z1024,Z2047,Z2907,Z4153⟩⟩,⟨⟨(R u65 Z71 65),Z1305,Z2329,Z3192⟩,⟨(R u12 Z462 12),(R u14 Z1517 14),Z2478,Z3500⟩,⟨(R u12 Z795 12),(R u37 Z1906 37),(R (R Z2778 u50 50) u53 53),Z4023⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),(R u121 Z2934 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1339,(R u14 Z2349 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z505,(R u79 Z1591 79),(R u114 Z2590 114),Z3610⟩,⟨(R Z930 u81 81),Z1958,Z2815,Z4054⟩,⟨Z1129,Z2161,(R u121 (R u114 Z2977 114) 121),Z1129⟩⟩,⟨⟨Z285,Z1381,Z2390,Z3263⟩,⟨(R u79 Z556 79),(R u114 Z1758 114),Z2641,Z3670⟩,⟨Z972,(R u101 Z1998 101),(R Z2856 u117 117),Z4117⟩,⟨(R u85 Z1168 85),Z2201,Z3052,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1245 57),(R u37 Z2284 37),(R u121 Z3144 121)⟩,⟨(R u1 Z420 1),(R u85 Z1481 85),(R u79 Z2427 79),Z3323⟩,⟨(R u79 Z755 79),(R u36 Z1825 36),Z2678,Z3823⟩,⟨Z1039,(R Z2058 u100 100),Z2911,Z4165⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2335,Z3200⟩,⟨Z469,Z1533,Z2484,Z3517⟩,⟨Z894,(R u37 Z1911 37),Z2793,Z4031⟩,⟨(R u21 Z1083 21),Z2117,(R u121 Z2938 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 Z151 36),Z1358,Z2366,Z3240⟩,⟨(R u12 Z515 12),Z1597,Z2594,Z3632⟩,⟨Z944,(R u37 Z1969 37),(R Z2830 u53 53),Z4061⟩,⟨(R u21 Z1140 21),Z2167,(R u121 (R u114 Z2981 114) 121),(R u21 Z1140 21)⟩⟩,⟨⟨Z333,Z1390,(R Z2406 u15 15),Z3295⟩,⟨(R u12 Z567 12),(R u36 Z1771 36),Z2645,Z3752⟩,⟨Z982,(R u36 Z2017 36),Z2863,Z4123⟩,⟨Z1182,Z2218,Z3099,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1265 121),(R u101 Z2304 101),Z3178⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),Z2444,Z3425⟩,⟨(R u79 Z773 79),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u114 Z2686 114),Z3868⟩,⟨(R u21 Z1046 21),(R u57 Z2070 57),(R u57 Z2926 57),(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1325,Z2341,Z3207⟩,⟨(R u12 Z473 12),Z1553,Z2488,Z3524⟩,⟨Z920,(R u101 Z1934 101),(R u114 Z2797 114),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u85 Z1106 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2942 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2377 u78 78),Z3251⟩,⟨(R u12 Z522 12),Z1712,(R (R Z2616 u59 59) u179 179),Z3642⟩,⟨Z956,(R u37 Z1974 37),Z2840,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u21 Z1144 21),Z2188,(R u121 Z3028 121),(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z346 79),Z1422,(R u79 Z2412 79),Z3302⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1782,(R u36 Z2653 36),Z3765⟩,⟨Z989,Z2025,(R (R Z2884 u64 64) u184 184),Z4131⟩,⟨(R Z1203 u32 32),Z2222,Z3103,(R Z1203 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
