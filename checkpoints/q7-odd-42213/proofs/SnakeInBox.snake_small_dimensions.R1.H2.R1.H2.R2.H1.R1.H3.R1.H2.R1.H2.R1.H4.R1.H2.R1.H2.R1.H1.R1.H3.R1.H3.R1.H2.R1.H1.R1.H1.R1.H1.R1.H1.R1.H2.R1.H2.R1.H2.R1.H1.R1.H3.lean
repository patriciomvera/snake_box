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
private def s2610890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767363) (lf 57349) (lf 57349)) (lf 11879686285) (lf 123709085573265) (lf 1153058409375531192)) (node (node (lf 9887797121270329483268) (lf 16912449643) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1499191) (lf 53332555702301) (lf 3162395)) (node (lf 1543675913) (lf 1144019321196298414) (lf 13060772241828601151522) (lf 3244383)) (node (lf 30239724216359) (lf 876623) (lf 16980484269) (lf 548899))) (node (node (node (lf 872488965) (lf 16912449603) (lf 872488965) (lf 872488965)) (lf 4058562945784431820814) (lf 414377900465750036) (lf 140754468831420)) (node (lf 7674638256168252850316) (lf 136351858458792) (lf 139103053717709) (lf 3326247)) (node (lf 33537319477269) (lf 1614019) (lf 495453140528414790) (lf 3285391)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 132507192058031) (lf 16644333688))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 3288670225) (lf 51682885550102) (lf 141304358969569)) (node (lf 46732801122323) (lf 8389107771) (lf 123710025162959) (lf 3277117)) (node (lf 2214830097) (lf 56630687899719) (lf 66527500509225) (lf 9664266256)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 508966138500743216) (lf 136350717116456))) (node (node (node (lf 1122313) (lf 15033262176) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 6376087579) (lf 3293443)) (node (lf 3691175955) (lf 103916332548268) (lf 436900847076114464) (lf 3195211)) (node (lf 1368227) (lf 44535120453641) (lf 1941739) (lf 14227767324)) (node (lf 1532067) (lf 53331750412361) (lf 811059) (lf 139650057355316)))) (node (node (node (node (lf 548871) (lf 15033172035) (lf 548871) (lf 548871)) (lf 15906218149) (lf 132506252353681) (lf 8523833435)) (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 34088551858198) (lf 68725718556701) (lf 3293467)) (node (lf 1476558856) (lf 4094042145) (lf 15839592644) (lf 3342687)) (node (lf 56627600613383) (lf 1695949) (lf 69826572574823) (lf 1335368))) (node (node (node (lf 4630618117) (lf 14227767368) (lf 4630618117) (lf 4630618117)) (lf 16040452239) (lf 121510330671253) (lf 2089087)) (node (lf 1812127763) (lf 4094124059) (lf 69825498701915) (lf 3260715)) (node (lf 51129237020685) (lf 42336097181701) (lf 495452590436827174) (lf 3187075)) (node (lf 26940786663433) (lf 14027432133) (lf 8855513644349823500462) (lf 98967321215016))) (node (node (node (lf 4764803079) (lf 136353669906516) (lf 4764803079) (lf 4764803079)) (lf 97318524493969) (lf 136903762043093) (lf 141304224686305)) (node (lf 3556941829) (lf 4094074909) (lf 17114603743) (lf 3350935)) (node (lf 6509830173) (lf 56630151012359) (lf 132506789404841) (lf 15771762704)) (node (lf 876589) (lf 7449862223) (lf 141303419347121) (lf 12080144436))) (node (node (node (lf 1140924421) (lf 138553498501216) (lf 1140924421) (lf 1140924421)) (lf 29140480991253) (lf 122060556427418) (lf 3178761)) (node (lf 5838921751) (lf 8523341883) (lf 141302345490641) (lf 3342667)) (node (lf 10773096719422698307588) (lf 57729259970569) (lf 68727060930605) (lf 876572)) (node (lf 3288703013) (lf 53331750395977) (lf 2040039) (lf 116560447045686)))) (node (node (node (node (lf 1597573) (lf 876611) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 5704933395) (lf 68726792364093)) (node (node (lf 1187857) (lf 139654620758136) (lf 1187857) (lf 1187857)) (lf 855785096552431766) (lf 105181121531399715726917660) (lf 3260709)) (node (lf 1270064574820999186) (lf 34088887386144) (lf 15839297700) (lf 3342691)) (node (lf 88859811084653856798556166) (lf 1695939) (lf 69826572574767) (lf 15033720928))) (node (node (node (lf 2508919334607006007301) (lf 876616) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 62125695688745) (lf 120960574849172) (lf 69827176546366)) (node (lf 10134659219) (lf 4501284810151336230938) (lf 69825364451415) (lf 3211569)) (node (lf 3394471143134332141588) (lf 11953832472922519257092) (lf 62129454243913) (lf 3342715)) (node (lf 468400752277356552) (lf 15906480325) (lf 62129856946225) (lf 11274879016))) (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 132503030833297) (lf 136354476007638) (lf 1157564758855909600)) (node (lf 46732801187861) (lf 8389107741) (lf 17114587351) (lf 3260741)) (node (lf 6509830161) (lf 98531217821735768159698950) (lf 16712016041) (lf 286748)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 8892402629997261095088) (lf 117659824472116))) (node (node (node (lf 2751602697) (lf 131956831289446) (lf 2751602697) (lf 2751602697)) (lf 29140413874196) (lf 53332555816989) (lf 3326217)) (node (lf 12282159251) (lf 69823216705591) (lf 141302345441489) (lf 3178845)) (node (lf 11611218085) (lf 468418346611163144) (lf 13429734148749316948012) (lf 16912449564)) (node (lf 4094009381) (lf 62128917192777) (lf 2089175) (lf 12214689846)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 3154436111) (lf 51132995510293) (lf 68726725247036)) (node (lf 2951695242168969035784) (lf 136901614280873) (lf 139103053766869) (lf 3211559)) (node (lf 14698111123) (lf 565315) (lf 61029808365639) (lf 3309933)) (node (lf 96218610196615) (lf 1679437) (lf 110620845065368920025317422) (lf 1925283))) (node (node (node (lf 10000375941) (lf 16912449608) (lf 10000375941) (lf 10000375941)) (lf 26941055115281) (lf 52232641372183) (lf 141304359002361)) (node (lf 1946329107) (lf 104466222637210) (lf 12913288357382577635406) (lf 3162419)) (node (lf 999887088542466190) (lf 954875284410613892) (lf 57731273269289) (lf 98965710602256)) (node (lf 128105521225897) (lf 15906480269) (lf 508967238281003088) (lf 126455112319016))) (node (node (node (lf 13355835527) (lf 136353804124246) (lf 13355835527) (lf 13355835527)) (lf 1080961229026328720) (lf 6241869907) (lf 3195139)) (node (lf 117110136283269) (lf 68723570745373) (lf 53332690051105) (lf 3227975)) (node (lf 319523) (lf 44535120453701) (lf 893035) (lf 12214255644)) (node (lf 1925293) (lf 13893165199) (lf 1007715) (lf 15772057652))) (node (node (node (lf 92918464454791) (lf 16107044971) (lf 92918464454791) (lf 92918464454791)) (lf 103366442524836) (lf 53332555767885) (lf 3277077)) (node (lf 14429642887) (lf 17114325179) (lf 9445746397716005191840) (lf 3293533)) (node (lf 12148121765) (lf 745549) (lf 16175177901) (lf 12080021539)) (node (lf 7315365933) (lf 101553310987325458780586000) (lf 1761463) (lf 138550679928886))))) (node (node (node (node (node (lf 155653) (lf 14228676692) (lf 155653) (lf 155653)) (lf 15906250925) (lf 132505178595473) (lf 8523849851)) (node (node (lf 112161729912964) (lf 16913358972) (lf 112161729912964) (lf 112161729912964)) (lf 34638307680295) (lf 68725987057693) (lf 3195163)) (node (lf 2214780937) (lf 4228358193) (lf 15906709701) (lf 3277151)) (node (lf 56628003282983) (lf 745539) (lf 15906480301) (lf 1335363))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 50583239688212) (lf 140754468700348)) (node (lf 7674638256168252850312) (lf 1531963) (lf 1135030266232520908) (lf 3162411)) (node (lf 51129505521685) (lf 1630403) (lf 495453140528414758) (lf 3309935)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 140203907735759) (lf 16912769148))) (node (node (node (lf 1105927) (lf 14227955796) (lf 1105927) (lf 1105927)) (lf 7583703081) (lf 423386199232135190) (lf 141304358904033)) (node (lf 1946329093) (lf 68723570860085) (lf 15101321431) (lf 3211583)) (node (lf 270365) (lf 47833655336967) (lf 16175145191) (lf 116557896908816)) (node (lf 8560118009301034107016) (lf 6375989319) (lf 132507192107185) (lf 138549740404776))) (node (node (node (lf 2751537159) (lf 15772418144) (lf 2751537159) (lf 2751537159)) (lf 3691405331) (lf 14967087323) (lf 3318163)) (node (lf 5838659603) (lf 138551150198956) (lf 53332622934048) (lf 3244363)) (node (lf 1351717) (lf 57729259986953) (lf 1958123) (lf 14362001436)) (node (lf 1925307) (lf 62127843434569) (lf 679987) (lf 12214362166)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992653) (lf 1080978823360118928) (lf 8523833403)) (node (node (lf 13892722831) (lf 138554572243056) (lf 13892722831) (lf 13892722831)) (lf 30239925518358) (lf 68725718491165) (lf 3326235)) (node (lf 2147663880) (lf 34088887386144) (lf 15839592612) (lf 3162467)) (node (lf 56628540203047) (lf 1679555) (lf 62129856897103) (lf 14228414548))) (node (node (node (lf 2483200005) (lf 14362001480) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715618958) (lf 120960776315076) (lf 69827243532351)) (node (lf 3422740499) (lf 8254890043) (lf 53332690001999) (lf 3309867)) (node (lf 51131384569877) (lf 46734143692805) (lf 1071984270166769830) (lf 3219847)) (node (lf 468400752277372964) (lf 14832771277) (lf 9372022478413690945710) (lf 100066832859176))) (node (node (node (lf 2617434119) (lf 138552693194836) (lf 2617434119) (lf 2617434119)) (lf 132503030849705) (lf 136904298930391) (lf 141303956250849)) (node (lf 5704425477) (lf 8389107765) (lf 14967070935) (lf 3178821)) (node (lf 270353) (lf 56630687883271) (lf 136904835915945) (lf 136349106503696)) (node (lf 483375) (lf 6375989263) (lf 141303419314353) (lf 13087703092))) (node (node (node (lf 2751537157) (lf 139653010145376) (lf 2751537157) (lf 2751537157)) (lf 33538661720085) (lf 1810525) (lf 3211529)) (node (lf 47832446984211) (lf 4228309039) (lf 123709890961617) (lf 3178833)) (node (lf 10773132748219717271556) (lf 468418346611163204) (lf 62129722466349) (lf 1925148)) (node (lf 4094042157) (lf 62127843418185) (lf 2040023) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 1925187) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 6107619411) (lf 68727664902236)) (node (node (lf 44533509398541) (lf 139654889193596) (lf 44533509398541) (lf 44533509398541)) (lf 101717107974313) (lf 105181121517887267174711324) (lf 3309861)) (node (lf 1270064576834273307) (lf 4161142816) (lf 1892455) (lf 3178861)) (node (lf 88859811120682653817520134) (lf 1794255) (lf 62129856700463) (lf 15435874339))) (node (node (node (lf 9463472261) (lf 1925192) (lf 9463472261) (lf 9463472261)) (lf 3288719377) (lf 990910679573102740) (lf 69827176415294)) (node (lf 10403094675) (lf 12819341499) (lf 69825364418639) (lf 3244337)) (node (lf 3394471143134332141580) (lf 11953868503918561476612) (lf 62129454243881) (lf 9663905808)) (node (lf 97318121824421) (lf 13758931085) (lf 62129856716849) (lf 116559507521576))) (node (node (node (lf 11208302727) (lf 14362173526) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 136354476007636) (lf 1157563659344281824)) (node (lf 46732801122309) (lf 33538661785629) (lf 17114587343) (lf 3293509)) (node (lf 15100813457) (lf 118211393151111) (lf 136905372803241) (lf 1335324)) (node (lf 1433773) (lf 14966989007) (lf 9445818464107209818288) (lf 123157382692916))) (node (node (node (lf 4899086345) (lf 136354877866086) (lf 4899086345) (lf 4899086345)) (lf 32988905898004) (lf 68725718605909) (lf 3178765)) (node (lf 14429642899) (lf 69823216672815) (lf 141302345375905) (lf 3195229)) (node (lf 99517145063557) (lf 468418346611146760) (lf 13429788191944845393964) (lf 17046683676)) (node (lf 3020201997) (lf 53331750363153) (lf 2089143) (lf 15772074038)))) (node (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 50583239802948) (lf 141304224653501)) (node (lf 6493974569610265067656) (lf 101717040857256) (lf 123709890928845) (lf 3227943)) (node (lf 14698373275) (lf 581699) (lf 61029808365607) (lf 3342701)) (node (lf 127005338443943) (lf 5436448837) (lf 110621361578709332567638062) (lf 16107044899))) (node (node (node (lf 13221601413) (lf 17046683720) (lf 13221601413) (lf 13221601413)) (lf 62125695672361) (lf 51682885648454) (lf 141304359002353)) (node (lf 3556941843) (lf 1548349) (lf 123710025195735) (lf 3227955)) (node (lf 999903581619568790) (lf 1630279) (lf 66528037642313) (lf 100065222246416)) (node (lf 6789194545579406164104) (lf 1695823) (lf 508967238281003056) (lf 11275165736))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 3691421747) (lf 8255152219) (lf 3227907)) (node (lf 98966046916740) (lf 95509714816837451367415836) (lf 53332689952801) (lf 3293511)) (node (lf 417827) (lf 57729259987013) (lf 909419) (lf 548892)) (node (lf 1433763) (lf 16040845519) (lf 1007699) (lf 131953475846196))) (node (node (node (lf 92918464454789) (lf 16108052592) (lf 92918464454789) (lf 92918464454789)) (lf 103366442524820) (lf 68725987057749) (lf 3227927)) (node (lf 14429905047) (lf 12819292335) (lf 9445746397716005126304) (lf 3342685)) (node (lf 12148056197) (lf 876621) (lf 139104396091597) (lf 12080930868)) (node (lf 3984766962290204639244) (lf 101553901283135817486237712) (lf 2039929) (lf 139650191573046))))) (node (node (node (node (node (lf 548869) (lf 14362001475) (lf 548869) (lf 548869)) (lf 12684992677) (lf 132506252353741) (lf 8389615707)) (node (node (lf 9731956871) (lf 17046683755) (lf 9731956871) (lf 9731956871)) (lf 34638307581975) (lf 68725718556749) (lf 3244315)) (node (lf 2214764553) (lf 4228358177) (lf 15637979301) (lf 3293535)) (node (lf 30239321546759) (lf 876635) (lf 9298240007368015970476) (lf 1597603))) (node (node (node (lf 2483101701) (lf 17046683715) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 121510599237829) (lf 139104060407996)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 1826911) (lf 3195179)) (node (lf 51131384602653) (lf 1613893) (lf 468430992672604198) (lf 3342703)) (node (lf 1384489) (lf 7315628109) (lf 140203907735727) (lf 17046683683))) (node (node (node (lf 1543577607) (lf 15772319828) (lf 1543577607) (lf 1543577607)) (lf 7583703057) (lf 999917878962077846) (lf 141304224751857)) (node (lf 3557007381) (lf 68723570860061) (lf 140202833862863) (lf 3277119)) (node (lf 6509830173) (lf 56629748359175) (lf 16712016103) (lf 117657408552976)) (node (lf 385069) (lf 7449731143) (lf 141303419363561) (lf 139649252048936))) (node (node (node (lf 4899020807) (lf 131956428636256) (lf 4899020807) (lf 4899020807)) (lf 92484965266054652776169490) (lf 14832853147) (lf 3326211)) (node (lf 3691175943) (lf 1564735) (lf 53332622835744) (lf 3260747)) (node (lf 29140078370853) (lf 57729796874309) (lf 1941613) (lf 15033171996)) (node (lf 1053944579064430754) (lf 62128917192783) (lf 67076786634802) (lf 13087719478)))) (node (node (node (node (lf 1106053) (lf 15435874371) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 5839167571) (lf 114248139091603012690067514)) (node (node (lf 13892706439) (lf 139654083887216) (lf 13892706439) (lf 13892706439)) (lf 34088551759894) (lf 105181121531399715726983244) (lf 3178789)) (node (lf 2147647496) (lf 4161241136) (lf 129757942939812) (lf 3228003)) (node (lf 56628540137479) (lf 1794253) (lf 62129856897071) (lf 14362001443))) (node (node (node (lf 4630683653) (lf 15033172040) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 120960776315028) (lf 69826438225983)) (node (lf 5570224147) (lf 4228341811) (lf 69825498701911) (lf 3326251)) (node (lf 2213753419977885646860) (lf 46734412128261) (lf 1908841) (lf 3277179)) (node (lf 468396903785332744) (lf 15906513101) (lf 1974385) (lf 11274838056))) (node (node (node (lf 4764917767) (lf 139652204838996) (lf 4764917767) (lf 4764917767)) (lf 132503030849681) (lf 136904298930389) (lf 1157564759124410608)) (node (lf 5704687637) (lf 4094009373) (lf 17114587355) (lf 3195205)) (node (lf 6509830161) (lf 98530627489893313900199942) (lf 16712081641) (lf 138548129792016)) (node (lf 876591) (lf 7449731087) (lf 9445818464107210014928) (lf 12080185396))) (node (node (node (lf 4899020805) (lf 15435915366) (lf 4899020805) (lf 4899020805)) (lf 32988906012708) (lf 53332555817045) (lf 3227913)) (node (lf 47832446984199) (lf 8523341879) (lf 123709890961569) (lf 3211601)) (node (lf 10773132750418740527108) (lf 360328107062231048) (lf 68726792233005) (lf 16107044892)) (node (lf 3288702989) (lf 62128917192781) (lf 2039991) (lf 123157516910646)))) (node (node (node (node (lf 1335431) (lf 1597547) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 5839151123) (lf 68727664902204)) (node (lf 44532435656713) (lf 136901614297269) (lf 123709890978005) (lf 3326245)) (node (lf 1270064576834265106) (lf 4026925088) (lf 61029942616135) (lf 3195245)) (node (lf 88859811120685952352403462) (lf 1794243) (lf 69826438291535) (lf 15436374118))) (node (node (node (lf 10000343173) (lf 16107044936) (lf 10000343173) (lf 10000343173)) (lf 7583703087) (lf 1761367) (lf 69826371108926)) (node (lf 84672462880915) (lf 12685107355) (lf 12913153249393756520526) (lf 3309873)) (node (lf 3394471143134332092428) (lf 14295867589) (lf 66527500755017) (lf 10939924496)) (node (lf 128104984289447) (lf 15906611405) (lf 62129722695729) (lf 117659019165736))) (node (node (node (lf 13355786375) (lf 15772336214) (lf 13355786375) (lf 13355786375)) (lf 797232803100295312) (lf 1794139) (lf 3162371)) (node (lf 83418980840616371454885892) (lf 68723570810925) (lf 1843297) (lf 3342661)) (node (lf 15033704592) (lf 127008023044231) (lf 1117024664621465768) (lf 11274616860)) (node (lf 1417379) (lf 16040730831) (lf 9445818464106941382832) (lf 126455917625396))) (node (node (node (lf 4899282953) (lf 138553901154406) (lf 4899282953) (lf 4899282953)) (lf 103916265447573) (lf 51133398294557) (lf 3244301)) (node (lf 118209782145171) (lf 11732696719070832541742) (lf 9445746397716005191888) (lf 3244381)) (node (lf 12148088997) (lf 647245) (lf 16980517101) (lf 11274616867)) (node (lf 7315234853) (lf 62127843385361) (lf 1892567) (lf 131953610063926)))) (node (node (node (node (lf 873787397950718084) (lf 16643981379) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243471) (lf 50583239802900) (lf 139104127525053)) (node (lf 7674566190327676371080) (lf 136351858475188) (lf 139103322218709) (lf 3260711)) (node (lf 119859250946194) (lf 680003) (lf 56631493189671) (lf 3211631)) (node (lf 100616656707719) (lf 6241787981) (lf 110621361574202983892762670) (lf 16107462768))) (node (node (node (lf 11074183301) (lf 117661971955796) (lf 11074183301) (lf 11074183301)) (lf 3288702993) (lf 51682885648406) (lf 141304359002337)) (node (lf 5704425491) (lf 4094124085) (lf 140202833862875) (lf 3277107)) (node (lf 999903581619536014) (lf 47834058006599) (lf 66528037642281) (lf 9664225296)) (node (lf 8560118009301034123428) (lf 5436465223) (lf 4169459615997977296944) (lf 15771959336))) (node (node (node (lf 13356032135) (lf 139652339056726) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 6376087635) (lf 3252619)) (node (lf 116558232961156) (lf 139100906021045) (lf 53332555735073) (lf 3342663)) (node (lf 811043) (lf 40136939708425) (lf 876643) (lf 1597468)) (node (lf 1532079) (lf 8781650092566125265038) (lf 1007667) (lf 136351522422836))) (node (node (node (lf 92368171745412) (lf 16643981419) (lf 92368171745412) (lf 92368171745412)) (lf 101167217803412) (lf 53332555767837) (lf 3277079)) (node (lf 118209782145159) (lf 17114325175) (lf 9445746397715736690848) (lf 3162463)) (node (lf 6641602578041397330052) (lf 647235) (lf 139104396091565) (lf 12214255651)) (node (lf 11879686309) (lf 101553901350691461298487312) (lf 17249018041) (lf 589891))))) (node (node (node (node (node (lf 155655) (lf 14362894422) (lf 155655) (lf 155655)) (lf 11611185293) (lf 123709085556881) (lf 8389615675)) (node (node (lf 113809185431687) (lf 17047576702) (lf 113809185431687) (lf 113809185431687)) (lf 34088551858214) (lf 51132995575837) (lf 3277083)) (node (lf 2147663892) (lf 4228259873) (lf 15906414757) (lf 3318163)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 1957999) (lf 589859))) (node (node (node (lf 4630585349) (lf 17047249022) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 119311307415701) (lf 1153060608667254972)) (node (lf 1543675923) (lf 4094124083) (lf 53332690034775) (lf 3244331)) (node (lf 33537050976269) (lf 46734412161093) (lf 495453140528185382) (lf 3252619)) (node (lf 22542605918217) (lf 7315496973) (lf 132507191861423) (lf 17046986878))) (node (node (node (lf 2617319431) (lf 131955623329876) (lf 2617319431) (lf 2617319431)) (lf 91882494582086001678942224) (lf 123709622509781) (lf 141304224751841)) (node (lf 5704491029) (lf 4094074925) (lf 15101321423) (lf 3326271)) (node (lf 2214830097) (lf 56630687948871) (lf 15638257833) (lf 123154966773776)) (node (lf 483373) (lf 5302181903) (lf 141303419347177) (lf 100067638165556))) (node (node (node (lf 40134925950983) (lf 136354475212896) (lf 40134925950983) (lf 40134925950983)) (lf 1482805) (lf 14967070875) (lf 3350935)) (node (lf 5838659591) (lf 4228341815) (lf 53332488618016) (lf 3293515)) (node (lf 29139809902597) (lf 44535120437257) (lf 68727060930637) (lf 15435874332)) (node (lf 1417261) (lf 53331750412305) (lf 2089209) (lf 12214403126)))) (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 6107603027) (lf 2072701)) (node (node (lf 13892968591) (lf 138555109113976) (lf 13892968591) (lf 13892968591)) (lf 12416639143) (lf 105180088500219139439820828) (lf 3227941)) (node (lf 1269787) (lf 4161241120) (lf 15570862244) (lf 3309923)) (node (lf 88858040197222780681601030) (lf 1925325) (lf 69826572574799) (lf 14362632278))) (node (node (node (lf 4630814725) (lf 15435874376) (lf 4630814725) (lf 4630814725)) (lf 3288719401) (lf 118761551593620) (lf 69827176546398)) (node (lf 3025491222364862709779) (lf 4228341787) (lf 69825498701903) (lf 3178801)) (node (lf 3394345040695296950284) (lf 11953868503918762827842) (lf 66528037642343) (lf 3309947)) (node (lf 468400752277372936) (lf 14832738501) (lf 62129856946257) (lf 13087604776))) (node (node (node (lf 4765048839) (lf 123159664394326) (lf 4765048839) (lf 4765048839)) (lf 132503030833321) (lf 136354006221012) (lf 1157564759124410592)) (node (lf 46731190509573) (lf 8389107757) (lf 14967038159) (lf 3227973)) (node (lf 794657) (lf 98531217785703672605851654) (lf 16175145129) (lf 139647641436176)) (node (lf 876603) (lf 4058707078566841466894) (lf 9445818464107210014896) (lf 116560312827956))) (node (node (node (lf 40134925950981) (lf 15772467302) (lf 40134925950981) (lf 40134925950981)) (lf 32988906012692) (lf 68725987057755) (lf 3260681)) (node (lf 10256777044238822162438) (lf 8523341871) (lf 141302345474257) (lf 3293521)) (node (lf 99517413531813) (lf 468414498119122952) (lf 13429788193594314408012) (lf 16643981340)) (node (lf 7315267629) (lf 53331750395921) (lf 2089191) (lf 126456051843126)))) (node (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 1744981) (lf 68727664771132)) (node (lf 44533509398537) (lf 136901614297257) (lf 139103322218715) (lf 3162407)) (node (lf 12550627475) (lf 1597507) (lf 57731273252903) (lf 3244397)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 69826438291503) (lf 1335403))) (node (node (node (lf 13221568645) (lf 16643981384) (lf 13221568645) (lf 13221568645)) (lf 3288703017) (lf 52232641470535) (lf 1153061708313116862)) (node (lf 1220629) (lf 12819325083) (lf 12913288357932669026382) (lf 3326257)) (node (lf 10805797015) (lf 14295801989) (lf 66527500754985) (lf 92368640737296)) (node (lf 128104984289445) (lf 14832738445) (lf 62129722499121) (lf 123156577386536))) (node (node (node (lf 11208351879) (lf 131955757547606) (lf 11208351879) (lf 11208351879)) (lf 1080961229026328744) (lf 6376104027) (lf 3187075)) (node (lf 117110136283283) (lf 68723570810909) (lf 53332690051153) (lf 3211591)) (node (lf 303139) (lf 1035941177349128326) (lf 1925227) (lf 12080021532)) (node (lf 1532077) (lf 16040714439) (lf 9445818463007429755056) (lf 12080472116))) (node (node (node (lf 79791760605864921497911300) (lf 139653412798566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 846777897163456660) (lf 68725718605853) (lf 3227925)) (node (lf 12282159239) (lf 12819325111) (lf 8302034753247350751392) (lf 3277149)) (node (lf 11342749829) (lf 630851) (lf 16175177933) (lf 11275624488)) (node (lf 4094009357) (lf 62128917192721) (lf 1892535) (lf 136351656640566)))) (node (node (node (node (lf 1089541) (lf 16644595832) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 46734747664404) (lf 140754468831452)) (node (lf 7674638247921714299016) (lf 136351858475176) (lf 139103322218701) (lf 3309863)) (node (lf 51131384569883) (lf 811075) (lf 61029808136231) (lf 3244399)) (node (lf 127004935774343) (lf 7315529805) (lf 140203907735783) (lf 16643981347))) (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (lf 7583703085) (lf 47834259308566) (lf 141304358969585)) (node (lf 46731190509587) (lf 4094124061) (lf 15101321435) (lf 3309875)) (node (lf 1318945) (lf 56630151028807) (lf 62129453998121) (lf 13087408144)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 508967238012370992) (lf 131952670539816))) (node (node (node (lf 7305658333200028598407) (lf 126458870415456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557187603) (lf 8255168603) (lf 3260675)) (node (lf 1237015) (lf 139100905971885) (lf 53332622934096) (lf 3162443)) (node (lf 1351843) (lf 57729796874311) (lf 1007723) (lf 589852)) (node (lf 1925295) (lf 1712209) (lf 811091) (lf 138550545711156))) (node (node (node (lf 1155085) (lf 16644923512) (lf 1155085) (lf 1155085)) (lf 103366241058964) (lf 68725987057741) (lf 3293463)) (node (lf 2214780949) (lf 17114325167) (lf 9445746396616225063072) (lf 3211615)) (node (lf 1368103) (lf 745551) (lf 16980484301) (lf 12215148598)) (node (lf 12685025453) (lf 132506252353743) (lf 141303956054201) (lf 1597512))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ea306c55f0c19 0x12ac21d48958682 0x14bc3fa4897868e 0xb243b748998fde) (w 0x227606681069137 0x10f244fc6030c65 0x176c20d48a1881a 0x176c31948a38c26)) (q (w 0x229e066826e914b 0x178414548a984b6 0xd0422048ab8a4a 0xbcc0c08286915b) (w 0x1a34353816903a2 0x195432d86570cba 0x3a408348af8016 0x22ce2c486309163))) (q (q (w 0x27a45ac17504fd 0x21e1cb8083010e 0xa2245bc5750c3d 0x178c21e48b98bba) (w 0x22f612d82889177 0x9ba45fc40d0839 0x230e16488c1818a 0x1c8434e48c58bc6)) (q (w 0x1f6c2ba87de8d3b 0x232639586e0918f 0x1f82465c72b0d49 0x14bc2df48cd8be2) (w 0x23462ed862e919f 0xbb431948d38876 0x235e31e862291ab 0x1a0e37f872b0d05)))) (q (q (q (w 0x86610e8219050d 0x189210ec25b04e1 0x236e23588d98aca 0x177412e862f05e9) (w 0x179c2f5885c91bb 0x23862ba862691bf 0x1b9a331c6630cfd 0x7441c386ab0e0e)) (q (w 0xf1c1e688d28cff 0xf3615d8622878f 0x199c35648d388d6 0x1c9c33d46ad83a2) (w 0x1e8440f801c8cf7 0x238e25684e4903f 0x107a472c1970521 0x182431948e7881a))) (q (q (w 0x23ae2ba85cc91d3 0x107a476c49f09e9 0x1aac0e848ef8bc6 0x23c624e88d68d57) (w 0x185a479c4830269 0xc4a47ac48305ae 0x23e617688f78486 0x185a47dc5650a15)) (q (w 0xeb428448fd8c06 0xbb418943ad8752 0x240619a842a91ff 0x23f2481c2ed050d) (w 0x5243b049058596 0x242612d826c920f 0x74433987290d45 0x177430b490b8102))))) (q (q (q (q (w 0x243e256843a921b 0x12b4488c3f109c9 0xe1c464871c9227 0xdaa48bc599122b) (w 0x177446a4919864a 0x247625689031237 0xa1a48fc2c90629 0x1c9c32d492184b6)) (q (w 0x249600586a71247 0x1b7c32b86cb0665 0x8242c24927870e 0x792104c5090a1e) (w 0x1b8a494c2dd05be 0x248e1c3800b1246 0xa1a495c5650c29 0x120c273492d85ca))) (q (q (w 0x24c6206890e925f 0x142a499c3250835 0xadc180493582ea 0x199249bc13d0272) (w 0x2dc21146658cce 0x24e647d86128ccf 0x24ee32b86cb0661 0x184a49ec3870dbe)) (q (w 0xbb4490493f8c06 0x11f4068841c9283 0x2516192850e9287 0x240a4a3c5dd050d) (w 0x90c18a494982fe 0x253611683149297 0x185a4a7c14f09c5 0xfc427349518596)))) (q (q (q (w 0x25560a7830e92a7 0xa324abc2d10ead 0x5fc146495981d2 0x2576241876092b7) (w 0xc524afc4a50881 0xfc41b849618596 0x259603a89638a7e 0xa2a4b3c0e90881)) (q (w 0x12b44b3496984b6 0x18524b6c7f512d7 0x314086496f8ad2 0x25ce29f81ae92e3) (w 0x1f9a4bac5b10c29 0x3143b949779222 0x25ee063875692f3 0x22a24bec3df09cd))) (q (q (w 0x196c005497f8596 0x53c086465b8cba 0x26060a788f88cbb 0x10344c1c0e9087d) (w 0x261e3568724930b 0xc4a4c4c3a30c25 0x15c24c5c631042a 0xe1c36f86570e26)) (q (w 0x263e0638758931b 0x1d620cdc19b03c9 0x33410e4991828a 0x26560a287569327) (w 0x7424cbc0cd0845 0x1d41b84925924a 0x25160b189449333 0x3344cdc5dd04dd)))))) (q (q (q (q (q (w 0x9ba4a8c9510596 0x267e165899d84b6 0x139a4a8c47b12a1 0xfc41b549a188f6) (w 0x1a9e35381d09347 0x184a4d2c5e1050d 0xdba4d3c41d0bb6 0x1b8c1c349a980ea)) (q (w 0x26ae1f9874e8dc7 0x106c4d6c5db0c2d 0x18e431f888a935f 0x224c322888c9363) (w 0x5143b949b19362 0x26d647782709367 0x1d7a4dbc2c90ebd 0x31c21149b9818e))) (q (q (w 0x81413d49bb88fa 0x26fe0668270937b 0x25ea4e0c0c70ed9 0xb243b5497b819a) (w 0x27160a784e49387 0x5144e3c0c70219 0x160431249c980ea 0x1d403987369397)) (q (w 0x273e2c0850a939b 0x18ca4e8c325083d 0x11e420d49d38bba 0x195c32a800a93ab) (w 0x275e23e87708caf 0x1dc24ecc47d0839 0x24ec32a49db828a 0x275c45f46558016)))) (q (q (q (w 0x11f4271493b819a 0x277606f844093af 0x10724efc0cd117d 0xb443ac49e1931e) (w 0x279623d84e293c7 0x1dca4f3c0e50215 0x11f43ab49e98592 0x27b6206843e93d7)) (q (w 0x1d8c4f7c2c91151 0x10344a1877293e3 0x27d623e875893e7 0xb824fbc9d90ead) (w 0x261a170c2b5041a 0x18cc10f859905d2 0x3143b649f98c5e 0x27f6064810c93f7))) (q (q (w 0x1ec24ffc06d0219 0xb243b04a019222 0x281616487629407 0x281e05b846b0859) (w 0x2152504c14f1221 0x11ac4a7491d923a 0x10fc2f1828a9417 0x283e19b850e941b)) (q (w 0xc52508c0e91419 0x12b42714a13829e 0x24ae165892a942b 0x232e0e888cb0dfd) (w 0x1d6250bc90d04dd 0x9ba50cc3f1125e 0x1a0250dc0c50596 0x243450d46818e52))))) (q (q (q (q (w 0x28761658483121b 0x286a0d9c1b30a15 0x28863b98a1f84b6 0x25c247ac60311e9) (w 0x10c2511c075029e 0x12b43e24a25866e 0x120c3ab4a278f6a 0x28ae121876c9453)) (q (w 0x22fa516c4830ed5 0x28c60688a2f88fa 0x4e2519c1490ec5 0xb5430a4a358166) (w 0x232437f4a378ad2 0x28e625c88c9870e 0xc5251dc9430ed9 0x8141714a3d848a))) (q (q (w 0x29060bd827c947f 0x290e0e981dd05c5 0x143c522c16304e5 0x29260a18772948f) (w 0x1d44b94a4b862a 0x293606688e692e7 0x293e28783b10a15 0x13da528c2d10ee5)) (q (w 0x15942dd4a5387a2 0x295e0a188b094ab 0x1d40d74a59818e 0x2976062876494b7) (w 0xc5252fc1430ec9 0x298e15d8a618286 0x185a532c2d114c1 0x22fa533c2d70912)))) (q (q (q (w 0x29ae0688a698912 0x10fc536c5df0a41 0x29c60638a6894df 0x1072539c3f506e1) (w 0x2240514a758912 0x29e62c4862e94ef 0x1c603a80710e81 0x1b3253dc3250a21)) (q (w 0x165c33f46cd8e56 0x177c2924a7d8b2a 0x2a060c3852694ff 0x1482541c5870a4d) (w 0x180c3174a858bb2 0x2a261ff84fc950f 0x13fa545c505085d 0xb9444f4a8d87be))) (q (q (w 0x2a462358432951f 0x9f413d82b3147d 0x2a4e53f843e947f 0x20ba54ac48911f9) (w 0x144254bc5410a6e 0x15d43104a998aca 0x2a762c48a869537 0x10fa332c6650015)) (q (w 0xd042934a9f8682 0x2a8e044813c9543 0x2a961fa85890b7d 0xa424dec9bd04f9) (w 0x2aa60bf8aa785ca 0x4f2555c5890b75 0x89e17d8291044e 0x29d2556c49d0859))))))) (q (q (q (q (q (q (w 0x180c3184aaf81a2 0x278e4f187f89563 0x2ace43a82d10ecd 0x2ad641c82d10ebd) (w 0x2ade2a0853d1069 0x16a22d5c5630b55 0xc8c1ab45a98ac6 0xce6190833886af)) (q (w 0x6820d1c1610345 0x15842c241a182c2 0x5f60af817c8b0b 0x15ca2b7c5590add) (w 0x15642b845738ab2 0x64e0ac81928ae3 0x6520c7c159031d 0x5640c8419582b2))) (q (q (w 0x9960ad82648323 0xcca197c319065d 0xc6419843338632 0xd3618d834c8663) (w 0xd3a1a8c31b06a1 0x156c2cd434f8636 0x16762ad859c8b37 0x14022ccc55b0b31)) (q (w 0x55c0b445018aba 0x5b60ab816c82d3 0xf1a0b5c15702d5 0x156c53e43c78966) (w 0x2a962988aa494fb 0x2372043c017010d 0x55c45748dd84b6 0x1986330800a915f)))) (q (q (q (w 0x2a32cc6590015 0x1a8c0e8400b8cbe 0x1a8e35281d08cbf 0x9920e8c6a903a1) (w 0x1af413246a58d76 0x1aee35f82648d53 0xe1a132c6b904c9 0x1b841c346b98dbe)) (q (w 0x1afe37283868d7b 0xe1a36fc6e7070d 0x1c3428043878dd2 0x1b9638885008dc3) (w 0x1402373c70f0a01 0x1cb430645018e16 0x1c2e398860c8dd3 0x1a5a306c72f0c19))) (q (q (w 0x1ca437e46978e52 0x197e394865e8dfb 0x1ae2132c72904c9 0x1ca428046b98e52) (w 0x1bce39586f28a03 0x1962386c72b0e29 0x1cac35146598e56 0x1af639586bc8d47)) (q (w 0x19da336c7270cd9 0x1c9c34746778e4e 0x1a6e393869a8d1f 0x1b62367c7270d9d) (w 0x1c9c35246d98e4e 0x1b8639386e08d4b 0x19ba348c7210d21 0x1c84368466f8e42))))) (q (q (q (q (w 0x2e390800a8da3 0x1afa0e8c72103a1 0x1c1c34446bf8e42 0x1b4e38386d28d13) (w 0x1bba36dc7070db5 0x1c1c37c46ef8e0e 0x1c1638387048df3 0x1b7a330c7070cc1)) (q (w 0x1b2436346df8e0e 0x1a5636486948d8f 0x1a82345c6c90d15 0x1b2433846a18d92) (w 0x1ade36486b68ce3 0x72364c8170039 0xc8400e43918722 0x1c1e40a801c8643))) (q (q (w 0x7218bc3170039 0xe2c00e43238646 0xe561ca801c8717 0x72387c7af0039) (w 0x200c00e47118ffe 0x1c86411801c8e2b 0x72393c8270039 0x201c00e47299036)) (q (w 0x1cb63f2801c8e57 0x72397c80f0039 0x1f2c00e47319016 0x1cfe39f801c8f5f) (w 0xe5a00ec75d0039 0x1e141cb401b8036 0x4600883968ebb 0x1d7200bc017072d)))) (q (q (q (w 0x1e6436443978f32 0x1c1e3cb87068d93 0x1b9218bc783062d 0x57437346e582ba) (w 0x14060ae85008dcf 0x1c3a370c15d0dc1 0x1e24388470f8eee 0x1c563c587148ebb)) (q (w 0x1c9a390c7a30e41 0x1e7439447278f4e 0x1cae3c7872a8e53 0x1cba396c77f0e59) (w 0x1e44398472f8f2a 0x1e163bd87ae8e63 0x7239ac7350e7d 0x34043401d8ea6))) (q (q (w 0x1cfe2f08270810f 0x1e6612f825d1249 0x1ebe139826f02ce 0x4400b801b103d) (w 0xd043ea47cb90fe 0xd0c32d47e58f9a 0x1ffe21e8441082a 0x200e3ed85890fa9)) (q (w 0x9f2403c2450625 0xb2c4ab480b82e6 0x20561ff84f4901f 0x254a40bc3250861) (w 0xf413c481b829e 0x104420789229047 0x255e1f88372904f 0x2492477c8ef04dd)))))) (q (q (q (q (q (w 0x16ea55cc1830312 0x196a55dc5650b0e 0x12a44744abd81c2 0xf941f6838691d3) (w 0x2b060548110957f 0x1702561c0c30219 0x6ba46dc4e711b6 0x16ea562c10b050a)) (q (w 0x2d2563c5590ab6 0x2c33e4ac981e6 0x2dc13f467d81de 0x1b7c38c85729597) (w 0x2b3e1318288959b 0x12a42714ad181c2 0x6aa56ac46d15a7 0x178c1444ad7832a))) (q (q (w 0xb6c0e886c095b3 0x19e6005867885b7 0x20a360c47115a5 0x61c29243b38766) (w 0x35c06c831695a7 0x2b7606c842c95b7 0x1c9a56fc0b90cc1 0x2b864438011002e)) (q (w 0x16e2571c46b0839 0x16242904ae58aca 0x2ba61f684e695cf 0x2bae2ac855b0b71) (w 0x2af2576c3c90b71 0x1d40854abd81ca 0x6a60d4810a95df 0x15642af86151101)))) (q (q (q (w 0x2bce05b842c95e3 0x185a57ac55f0c25 0x8543184af78c0e 0xc6420d4af98426) (w 0x85431a4afb863a 0x156c3184afd8426 0x2dc0864aff8abe 0x8444a38af89603)) (q (w 0x197c35749478426 0x2c1635c86ea9607 0x1a943534b0787f6 0x178429246a5855a) (w 0x84c108828c9613 0x2bd62ac8af49617 0x2c360ac81570359 0x2bda587c1eb0c31))) (q (q (w 0x19e406a4b118582 0x2c4e02685248cf3 0x2c5603580cb0219 0xf0c58bc3c90a41) (w 0x2c4e0258b129633 0x1b8a359c65b0d65 0xde41fd4b1b87c2 0x2e42494b1d86fe)) (q (w 0x1afc32d86f7017a 0x156c3174b1f8dc6 0x182c3194b218abe 0x187a592c2e91647) (w 0xf043174b278aca 0xc3a594c4af09ca 0x29c33c4b2b85d2 0x2cbe0208320965b))))) (q (q (q (q (w 0xdca598c0750219 0x18c4f34b3387e6 0x2cde01581ac966b 0x2b605e80ad0839) (w 0x2c3a59cc5710c25 0x69c1454b0f83de 0x2cee06c8720834f 0x1112597c15f165d)) (q (w 0x18ca59ec33b094a 0x182c3184b3f895e 0x15f62be86209683 0x228a5a1c63b0c45) (w 0x15c25a2c39b073e 0x1c942cc4b478e32 0x2d2e16789249693 0x2caa5a6c6050c2d))) (q (q (w 0x8dc3554b2b8582 0xbbc1894b4f845e 0x4400b872a96a3 0xbd25a9c8550036) (w 0xb443b746c58d8a 0x2d5e592867e96ab 0xa225acc40f0835 0x61c0d6491b9236)) (q (w 0x794494857c96b7 0x2d7600b8b2e8afb 0x185a5afc48309c5 0x1b7a5b0c48305a2) (w 0x1b8a5b1c4af0952 0x12e25b2c4af0952 0x6c5704b6788ae 0x13444124ae1910e)))) (q (q (q (w 0x2dae1f784e696d3 0x1fe25b6c15f04f1 0x36400e4b6f88f6 0xc525b9c0f916e3) (w 0x35c5b84b75859e 0x246e176891a96e3 0x6aa411c82304f5 0x26a5bbc163030e)) (q (w 0x1cc5994b79810a 0xdac1e184e49667 0x1940854b7b87c2 0x2dfe1b0810a96fb) (w 0x200258bc33f162d 0x1941a84b8195f6 0x13921a8c37306d6 0x13c1a64b199632))) (q (q (w 0xcc436987189707 0x7e40168b858ae2 0x2c0c1234b87883a 0x2e2603081be9607) (w 0xa1a5c5c1a3037d 0xa2a5c6c2eb0316 0x1a9c3308abd031a 0xef42904b8f8d56)) (q (w 0x2c6658c8b918782 0x1ff25c9c3670219 0x2e5618d831906d6 0x18525cbc23d0629) (w 0x1c4c2b84b998596 0xfce1f984e49737 0x28405180330105 0x2e760a489d68067)))))))) (q (q (q (q (q (q (q (w 0x1d525cfc0df0521 0xedc0414ba18912 0x27405182010072 0x276324861e8073) (w 0x159428640a38aea 0xede1928a988403 0x2e8e2c5833f0a41 0x1ee25d2c5890c69)) (q (w 0x22525d3c7b10a6a 0xa440bf8a7f94fe 0x2ea645682e501be 0x2eae2bc81790a15) (w 0x29025d6c53b0f7d 0x33420e4baf81b2 0x2ece2c7862e9763 0x1ffc07180e70cc9))) (q (q (w 0xf3a3ffc6e3070e 0x163c19e83c7878e 0x2ed624e8626879f 0x138a533c60314cd) (w 0xc525dbc46f094e 0x10725dcc2cf161e 0x1cf25ddc45708ba 0xf7c204836d00e6)) (q (w 0x260a5dec3190636 0x107a5dfc31d0636 0x2f0618c831d019a 0xc7420f80c70eb5) (w 0x3144ce4bc38632 0xbb44124bc58592 0x2f2630185e4978f 0x2f2e215803f0859)))) (q (q (q (w 0x1d6a5e6c2d11529 0x139a5e7c3191376 0x11ec57d4bd1828a 0x514062810697a7) (w 0x2f5e0a7810697ab 0x2f6627c8641178d 0x22c25edcbbf1009 0x25d43184bdd818e)) (q (w 0x2f7e12d85e492eb 0x180c5f0c31f063a 0x17ac5ed87e297c7 0x2f9e16888fc97cb) (w 0x2bea5f4c4ad1739 0x169431b4afb8912 0x2fb62238bda97d7 0x10ac059803f01b5))) (q (q (w 0x20125f7c465085a 0x14ec4d14bf19306 0x1ff44d1c3190636 0x7a40e886e897e7) (w 0xc5417582ed05ce 0xb240a4830f04da 0x96c1c188110f02 0x18ec5e3830e8dd3)) (q (w 0x2f1e312861f0576 0x2f1a5fac1490eb5 0x2fcc40c8bf50aea 0x28a5fbc82108ca) (w 0x12dc21d4bf988ca 0x1ab42f88709100a 0xbb4173823f104a 0xaec187831505d6))))) (q (q (q (q (w 0x1e0418e837d0636 0x2e525fdc3831022 0x2ff61ef87fd0a76 0x1f2445ac0b71169) (w 0x111c4008bc1083e 0x13da5ffc319063a 0x2ff45ff8c0182a6 0x1eb439e8bbf100a)) (q (w 0xbb41898243048a 0x119c5fd88d7104a 0x20245fc881908ca 0x1d6a5fbc82117ee) (w 0x102427d4bfb8286 0x2fda5ffc64917fb 0x2f9440e87e317f6 0x2fb456e8bee97ef))) (q (q (w 0x1f8c2328afb1002 0x46418b875b17ee 0xbac049890a8233 0x2c445dc830f062a) (w 0x120c16884e70266 0x4644048bf50eb6 0x14408878117ee 0x1608787e306ee)) (q (w 0x166c29485ef1019 0x209418f837d0636 0x1e04122823d130e 0x2fac2be40939022) (w 0x46640987830c76 0x8f618e831b121d 0x10fa1bbc4c114a5 0x6a485c31d0636)))) (q (q (q (w 0x131431b498787fe 0x4418b4a538b46 0x2fbe1ff8afb8036 0x2fd64108be70eb5) (w 0x3445fbc2c904dd 0x300e2a0836e97f7 0x2b4a602c3190636 0x2fba569c31f0636)) (q (w 0x1d46024bef880a 0x1eb4603c7fd180b 0x18da605c1751813 0x134c31b4c0d8992) (w 0x1482608c5a3181f 0x304e40685890a5e 0xbb460ac5f11049 0x50c1688c17861e))) (q (q (w 0x30665df88050eb6 0x2ef43fe4c1b8fc6 0x306e60d8820977b 0x9ec13f8175053d) (w 0x2efc2f88804983b 0x2004063841e983f 0x308618c831d088e 0x2efc40285f51825)) (q (w 0x261a609c31f0636 0x192430f84f50af6 0x11ac24e8b80930f 0x204c2618c21130e) (w 0x2094609881917b6 0x306c3ad87e3183e 0xaec60e4987800a 0x206260ec5fb061e)))))) (q (q (q (q (q (w 0x2da408c8bf397e6 0x307417282ed104a 0x50c3f18bbf100a 0x1d6c4c38809022e) (w 0x1d6a08cc0b31836 0x230c3ad46e98dd2 0x1f8c08c87c904b6 0x2f2c2238bf08233)) (q (w 0xc5c24e831d0636 0x9fc0b9829e9187 0x2f0c400498784f6 0x46460d87e31186) (w 0x261e56d89869187 0xad44c38bc50f91 0x20042fd8005023a 0xc5c4618809179e))) (q (q (w 0x163ad87e30232 0x41a08cc49d1795 0x1cc08648c3818e 0x306e5e0880096d3) (w 0x11ac24f894f1011 0x110e0748442983b 0x202260fc5510f59 0xbb41874c23847a)) (q (w 0x309e52c875a984b 0x2ab2614c1451161 0x2f9440e4c2b889a 0xebc2174005800a) (w 0x14e45694c2d885a 0x2fbe4098bee985f 0x2094618c60311a9 0x1ff4617880c9867)))) (q (q (q (w 0x22cc2f4880c986b 0x2fc261bc8210c06 0xbb461b444b8896 0xc6c2214bf19032) (w 0x130c4024443863a 0x22ca221c4a50886 0x126c2194c3785da 0x30ee2a2880c9873)) (q (w 0x30ea61ec15309f9 0xd4c2224ad395a6 0x30ee24f801701f2 0x1ff261fc5310a41) (w 0x142a617c7ad185e 0x2efc3f14c418aea 0xc7418d843a9887 0x311e3018c36988b))) (q (q (w 0x180431182751559 0x4c06d4c49893a 0x1cc0854c4b801a 0x309c6248800989b) (w 0x31260748288984f 0x30c2627c0e90215 0x7b44654c51895a 0xc5427181330972)) (q (w 0x18ec410848305a2 0x20944d188190eb6 0xdf417382ed05d6 0x53c1c188110f02) (w 0x1abc4d182468973 0x2c2c0f582610cbe 0x12e4189830f0512 0x42c3fe8c0500e6))))) (q (q (q (q (w 0x310c08788110f02 0x53c5f2881d0fc6 0x14242e283dc8973 0x11140aa84250806) (w 0x7741a9808d126e 0x1194250811d002e 0x37c4098575178e 0x53c5e788010ca2)) (q (w 0x12e426a86290c9e 0x1f8c5f28c43100a 0x201460a80050026 0x12845e341dd9886) (w 0x275c3ad43dd8af6 0x193c32883dd1002 0x119c26784d1002e 0x204c0a781dd094a))) (q (q (w 0x13543f18be5000a 0x1d6a0eecc43100a 0x17c4412860316c2 0x20843f18bbf100a) (w 0x5c60e862287bb 0x119c08e84cf056a 0x119e0098813094a 0x1e41298403010d)) (q (w 0x30144d187ad1032 0x23409e81550ffa 0x5c07c81d7056e 0x188423283b5023a) (w 0x135400988130c46 0x187c2ba8bf2810f 0x21c15a811d08ca 0x7741ee84670026)))) (q (q (q (w 0x2f6c0028be5103a 0x23409e40878fc6 0x47400b80f9056e 0x119461d84ed093e) (w 0x5a046c0130986 0x111431283530afe 0x47407c82b51842 0x23400984c30eb6)) (q (w 0x304c40c40139026 0x4c2f8882517f2 0x21c4048c43100a 0x1f8c0028be5103a) (w 0x4e0a1830e800b 0xbb43ad808785a2 0x55660c8820811b 0x2ef45ca853b1031))) (q (q (w 0x20320ebc7fd07be 0x5520eec5350bea 0x2ac2002c7e3000a 0x308422741558b12) (w 0x13ea15ac75b17da 0x11ac30f43b58992 0x17ec15a43dd8aea 0x2c0421642b58fc6)) (q (w 0x4fc0a9873d00e6 0x2082232c8010ffa 0x129432486431866 0x2fba233c4f709fe) (w 0x75c23344b9802e 0x75c5e1846483af 0x20320ebc2b50fc6 0xad62a1854f185e))))))) (q (q (q (q (q (q (w 0x1d6c16888fd1829 0x12744108bbf100a 0x1f8c0eb846b1702 0x119600b8afa83af) (w 0x12e2233c1470629 0x119225cc3ff1026 0xc6c1b744659026 0x304c41244d18632)) (q (w 0xc6c4c188050be2 0x1f8c0eb8819063a 0x13b6176830c83af 0x18da2e2c4bd08d1) (w 0x1192465c3d307aa 0x2bee2638465897e 0x2e0618f831d1791 0x20825dec3a90855))) (q (q (w 0x25ba5e3c82517c6 0x234410496f859e 0x20743208647104a 0x1082046c7e303ae) (w 0x126c400875b018e 0x110c04684f508d6 0x2363f18319063a 0x75c40e8ad30fc5)) (q (w 0x75c40e8c1f0a5a 0x2b4e17682888887 0x2f3e0748bc984b6 0x61c3d682990f92) (w 0x201440685890a52 0x179c2f585e9104a 0x110c300831f0636 0x110e0eb881d0fc6)))) (q (q (q (w 0x16fa294c4c91879 0x2fd21fac24507ea 0x17ac4128805184e 0x2f1a5f1c54d0bce) (w 0x10825e3c49d0bce 0xc745e38801019a 0x11ac0eb881d0632 0x11ac5f187e30f92)) (q (w 0x110c40c8afb09ea 0x1f8c0eb881d011a 0x10861068584811b 0x208430188b31031) (w 0x19045f888248887 0x23432387e30c96 0x30d2046c1d7103a 0x75c40e87e30bd2))) (q (q (w 0x11961e984648c83 0x162418f831b187d 0x17a440685e7104a 0x75c40e87fd15f7) (w 0x1d6c53387c8978f 0x125414c88211002 0x154c2348601092e 0x145e388190972)) (q (w 0x209432087ad011a 0x12e60eb881d0bce 0x13bc2798bd90885 0x1f8c25c86470c96) (w 0x20342f38825011a 0x11940eb881d0bd2 0x2bec40c4443811a 0x10143fe81d7103a))))) (q (q (q (q (w 0x2074225808d0886 0x1f8c18e831b03ae 0x75e12185be811b 0xa6a221c2cb04d9) (w 0x11ac273429b84ce 0x261c15d8c168897 0x20245e18801029e 0x11965f287e3011a)) (q (w 0x12e640887811605 0xc5a279c2bb061d 0x1456d84651592 0x2072002cbc31002) (w 0x2032232cbe51816 0x6fc0bf819f0a4a 0x2ccc030873d04a6 0x1ff415a81dd09a2))) (q (q (w 0x1f8c18f83190636 0x2344048be5103a 0x20746048465000a 0x163f18bdb17ca) (w 0x20243f1860f0dd1 0x5fc04941dd811a 0x58c0f481bd0972 0xc5413682eb045a)) (q (w 0xb2c3018607061e 0x16b415a81dd1042 0x20245f0829d029e 0x143e4825b011a) (w 0x30240d287e317ca 0x20245f98be5103a 0x165f2881d011a 0x1752046c149061d)))) (q (q (q (w 0x232c2e940938b46 0x24a44e581e483bb 0xc7c18d8ae6856b 0x190632488e088cb) (w 0x187a374c5f91009 0x166a39ec5750c76 0x127421547818436 0x232e31e861e8fc7)) (q (w 0x1a6c0ca4987893a 0x299e29a85209397 0x2032564c5f31049 0xa4c13d4adb8bee) (w 0x2bee2fc800495cf 0x2c0e149817504f9 0xa2a5e1c4270a1d 0x6c38a4bc79176))) (q (q (w 0x2f6642280170022 0xa2c17380a71249 0xe1a492c287171a 0x19fa5edc3a508ae) (w 0x22825f1c2f105e6 0x1040be4be581d2 0x2fbe32288b697db 0x1484292821b031d)) (q (w 0x184c1d0836a97e3 0x13925f9c56707d6 0x2e8a5fac3710206 0x34c3324ba38a62) (w 0x11ec4d74bf98182 0x302e06b80b49813 0x28d2609c2cb0ae5 0xbdc15a4a358162)))))) (q (q (q (q (q (w 0xadc08e42b585f6 0x14d429d8870823b 0x305e45d8288856f 0xacc0f24c1981d2) (w 0x836311861f041a 0x1854015866517b5 0x3076136861704de 0xd601e80350375)) (q (w 0x4e201ec79904dd 0xb5430b411d823a 0x9b40fa86188273 0x13c21f479985aa) (w 0xd3a60fc0ed0516 0x12b44504c21877a 0x30be0a1894a984f 0x1e1c586c0751619))) (q (q (w 0x30d6192850c9867 0x1e6c3c985890a45 0x1e6e23588fc8f27 0x1dd42a3854f0f25) (w 0x5740ac8787161a 0x364405415d8a5a 0x5742f987a481b3 0x1e4e619877482bb)) (q (w 0x41a405c0610219 0x1840e14b0d8286 0x50c18a810d045a 0xaec05b815d0ea2) (w 0x2c0c0ba829304f2 0x23ae32488ea82bb 0x5743ba85410f0d 0x10f23bac5ed0f3e)))) (q (q (q (w 0x5743c9478791a2 0x17c43d2415d8eea 0x1dd60ad81591206 0x1dd414580e90f19) (w 0x5743be815b02b2 0x5760bc89ce82b3 0x11ac2b282bb0c49 0x54427385c1062a)) (q (w 0xdaa1fbc24507ee 0x129431b47758746 0xce23c6c5870efb 0x12b431747938762) (w 0x12b446a479f8c06 0x23460748c268f4b 0x148a619c5710c29 0x5040864c3b8a6e))) (q (q (w 0x9c40628750987b 0x30fe0748bc68ea3 0x2a6a621c47915d1 0x19c455f4c538c76) (w 0x56c3a84c5580ee 0x55e0ac877902ae 0x25920acc34112cd 0x45c05a415b8682)) (q (w 0x1d461e984fe816b 0x124a3bcc6090bc9 0x12b44a74965873a 0xef42ed890e929f) (w 0x10419c4c579652 0x15ec20285d698b3 0x31762238aac98b7 0x1b82373c31f0dcd))))) (q (q (q (q (w 0xc7c37246e1863e 0x140618f85008dcb 0x2f6a5dec3ab1779 0x126445b4bdb8ab2) (w 0x2c60588b7298bf 0x304a566c5591599 0x8fc5ba4b7383e2 0xf3e25983ce9827)) (q (w 0xf3a5a2c4851689 0x11e41c343cf87c6 0x30c56f4c6188da 0x6c5ae4adf82ae) (w 0x2e9e54b8ba696bb 0x318e0c480630359 0x2ff232ac1570ca9 0x2b8c30f4bfd8c86))) (q (q (w 0x319e377871898cb 0x2f1a313c3b10c4d 0x1d40844c69830e 0xebc62c4c6b81d2) (w 0x2fbc284850b18b3 0x38c21f4c6d8aea 0x31c61a08c6f882a 0x1aca639c44f09f1)) (q (w 0x12e60ab82470972 0x1ace15282a7050d 0x85410989a50a45 0x31d61a08520934b) (w 0x107263bc0e90211 0x11c0c74c798bbe 0x31f6071843c98f7 0x10ec07183471245)))) (q (q (q (w 0x12da491c1571142 0x221463fc6bd0dfe 0x24642194c81904a 0x11cc20d44338896) (w 0x55c3328655070e 0x3ac131828a8897 0x12144c4841a9907 0x185c0168b4a990b)) (q (w 0x2d2e0ab841d0836 0x5b2643c21b0b39 0x1a340b64c8983d2 0x1d463a884f89917) (w 0x1074211832b104d 0x32360ab86110ace 0x323e108821b0b7d 0x1f8a5d9c5db1765))) (q (q (w 0x7bc5664c91888e 0x185a649c5b90b7e 0x52c5cb4c95859e 0x16c02e8444972f) (w 0x14402a844480b7 0x1824258862e80ab 0x325e45c863080bb 0x19fa64cc6dd069d)) (q (w 0x326e0ab84b10966 0x138a453c25d114d 0x27e264ec4e5073a 0x55c53e49f982ae) (w 0x1ebe0ab87ae94fb 0x195a55cc1571571 0x55c005465782ae 0x19660ab86588017))))))))) (q (q (q (q (q (q (q (q (w 0x1992413c157104d 0x55c32d466582ae 0x19860ab86608cb7 0x1ab2355c1570d55) (w 0x55c35346ad82ae 0x197e0ab865e8d4f 0x742351c1570d45 0x55c33e41d182ae)) (q (w 0x2d5e0ab8b568cfb 0x1a9233fc1570cfd 0x55c5a746a582ae 0xb6e0ab82da969f) (w 0x19e258fc157163d 0x55c596467982ae 0x2af60ab8abc965b 0x1ffa5c7c157171d))) (q (q (w 0x55c49247ff82ae 0x2f8e0ab8be2924b 0x307201ec1570079 0x55c5fc4c1d82ae) (w 0x2fe62ba85d082af 0x17b464fc5e90fdd 0x198434f81909943 0x329635f86f69947)) (q (w 0x19843554ca792ca 0x32ae1a285249953 0xd0c2cc865b0e3d 0x32b644a890f078a) (w 0x19a603b86570cd1 0x32be0b486610d25 0x32c6353869b031d 0x16fa659c4b30c69)))) (q (q (q (w 0x17a443b4cb587e2 0x5c3984cb78bce 0x32e6431801b0022 0x2d3a65dc665070d) (w 0x32f6187831505ce 0x148a65fc14916bd 0x61c660c28b0bc2 0x33162a785ce9987)) (q (w 0x1d82313c3af0c4d 0x66a663c0cd018a 0x1bc4247419b82c2 0xd5c2224cc98d72) (w 0xac6574ccb8bea 0x16e2666c26d04de 0x333e2c7862f077e 0x3346259833d0875))) (q (q (w 0x39c01281e90079 0x334e083810d04e6 0x9e20e8c1d10d89 0x129c37146c58526) (w 0x8542cc4cd58956 0x12240688a1699af 0x336e1938cba99b3 0x312206cc29301b1)) (q (w 0x15843104c4984b6 0x337e2fb87f299bb 0x227a670c47b0839 0x2a341b54ce3895a) (w 0x339653a876a951b 0x339e37186d9069d 0xa1a370c6e10dc5 0x61c0d74ce9830e))))) (q (q (q (q (w 0x33a612d8ce899d7 0x221a676ca7d0c61 0x32d42c48cef8be2 0xdcc0b18a7a99e3) (w 0x42253dc5610362 0x2c141fc4cf3819a 0x17425684b3073e 0x162455587870b7e)) (q (w 0x1fca67ac8130aae 0x303267bc85517ca 0x15542854cf98ac6 0x127430f4cfb8ac2) (w 0x33fe65a883299fb 0x25a2680c5690cfd 0x34160748d03830e 0xa32683c5e7110d))) (q (q (w 0xcec2954d098c5a 0xdbc0b18c349a17 0x3262686c0750362 0x150c4374c998cca) (w 0x29ee03a8a7a9a1f 0x2fb62858bed0a11 0x10f2688c56103b2 0x10242e64d1381d6)) (q (w 0x1daa68ac8630c96 0xbb41868d1785a2 0x220c11685f70fe6 0x173432188870c92) (w 0x95c2b185610812 0x34660ef81d904aa 0xc8a61ac5611869 0x246a68dc03f0166)))) (q (q (q (w 0x218c48dc4ad01d2 0x34663f988871a32 0x346468ec5f510a9 0x220a68cc5ef0bee) (w 0xc5415d82d119ba 0xefc65d4d1f845a 0x95c2a18d189a43 0x1daa68cc1df03b2)) (q (w 0x158430f4d238292 0x24d62b089349a4b 0x1fcc1768d230625 0x34a64e982869a4f) (w 0x3a456ccad91305 0x34b649a8d189a57 0x34be11689c30619 0x34c617685ef110d))) (q (q (w 0x34c46968d2f0fb1 0x337e66f8d190a8e 0x19fa68cc9350fb1 0xe7c0fc8b91171a) (w 0x2d042ee85d90c12 0x16244598aab0b7e 0x8b440985570a5e 0x34b61768cdf10de)) (q (w 0x94c3a481470ed5 0x13b41898d2d10f6 0x33d2696c22d05da 0x176463a85210872) (w 0x14bc2c488b30c6a 0x8b43a4825310f6 0x33d2697ccdf10de 0x14bc1168a6f0682)))))) (q (q (q (q (q (w 0x33d666f886f0b12 0xc54699c1430ed5 0x346269bc22d1a6b 0xa3269bcd371386) (w 0xbb46774d398872 0x34ee165830c99df 0x22524eec9dd0521 0x24744314d3d914a)) (q (w 0x2476300864b0bd6 0x102443184ad1389 0x17f442a85cd07be 0x24742b085630bd6) (w 0x1ef466f886f030e 0x77c0ec825704aa 0x24762f687f28bfb 0x2d922fecd370bfa))) (q (q (w 0xa5468849c58cb6 0x34fe0a783129a23 0x10244318d111a4d 0x15842b185ff0b9a) (w 0x76412b8255045a 0x17ac42a45ff83be 0x238e0a788e31a23 0xd043f98a8f13b9)) (q (w 0x220c688891b095a 0x238c1ef85cd0c8a 0x21bc2b085631066 0x95c2fe85ff19be) (w 0x34540ef81d91a6e 0x95c12a85610ac6 0x17f60ef81d91a6e 0xd0411685611a19)))) (q (q (q (w 0x14dc2ffccdf10de 0x3252471ccdf10de 0xba435186bd08e6 0x2d141fe8ab10dda) (w 0xdbc1b9833f0a3e 0x6c40c18163186a 0x111c4228075035e 0x204c2ab88e310aa)) (q (w 0x14dc3018863045a 0x1112471ccdf10de 0xdba4eec33b01f6 0x1fcc0b189dd186a) (w 0x130c03a8ceb0362 0x337c4378537045a 0x21524eec87f1066 0x21bc29b89dd0bfe))) (q (q (w 0x220c41988e319be 0x158420485cd0c92 0x17f443f88630ac6 0x95404882570b5a) (w 0x34dc3de81df03b2 0x61c584890284ab 0x238e33286dc8bff 0x19f24eec0c70ed5)) (q (w 0x4340c480a70056 0x33ac0d781b10216 0x2a3e29b814f00ea 0x20cc409822d086a) (w 0x21fc69b87bd04aa 0x2c2666f886f0bfa 0x1ffa61ac1670361 0x327408681b10056))))) (q (q (q (q (w 0x18bc2ca814f00ea 0x12b444a85db0826 0x9544198b0910aa 0x155c2fe887f0a6e) (w 0x337c437822d1026 0x221a12acd370f7a 0x2c2612a85fd8be6 0x296a53fc34114fd)) (q (w 0x8b458487f3030e 0x337c43787bd0a6e 0x3b45494b099a6e 0x7c418a4a938696) (w 0x2c2658488329a1b 0x221c58485e710fd 0x61c53f425584aa 0x129442a87f314ff))) (q (q (w 0x158c31b85f10be6 0x2c241728d3e9613 0x14b466f886f045a 0x1fca584c83304aa) (w 0x17cc252885502b2 0x21bc2b186370be2 0x129c42a415999be 0xb0433f84df19e2)) (q (w 0x220c0fc85670c22 0x162c66e85c10b1a 0x94c43d83f1196a 0xc4c15d81510e92) (w 0x20cc0ac82e5061a 0x21bc11688130aae 0x2c243de852d19be 0x8b4189415984aa)))) (q (q (q (w 0xaec21486249613 0x114418a85110866 0x2f7442285e70ca6 0x1fcc67788550682) (w 0x21bc11685610be6 0x6dc26a852d19be 0x77c12b8d231612 0x20cc1f8876b03b2)) (q (w 0x9540ac85cb10f6 0x10ce34786a682b3 0x2c2630284730c25 0x1584288803f04f9) (w 0x33c6532876a97bb 0x345631e8883045a 0xd044ce810506dd 0x144442a87f3064a))) (q (q (w 0x21bc2b085f10be6 0x34544314d2799be 0x17cc3f94d1582b2 0x3506165899d1a6f) (w 0xc9421484271519 0x1f645ee85110672 0x15841c780b71a82 0x20cc66f886f0682)) (q (w 0xc521c7c5f110aa 0x9f43ec82cb1a4e 0xe3e419822d071e 0x8b466e82bb1a69) (w 0x4fc68f876a884f 0x6e42138883071e 0x345412a852d036e 0x34da0acc15910c6))))))) (q (q (q (q (q (q (w 0x21bc116807519d6 0x345c44141b799be 0x8b418682bb19ba 0x109e1728c0c871f) (w 0x6dc4194a8d8ac6 0x95429681590f7a 0x7642a6825682b3 0x9542a8825503be)) (q (w 0x2f766998312836f 0x221c0db8d2d10fd 0x58c13c4d1582b2 0x33a40d582bb0fb2) (w 0x954296822d09da 0x61c0ac888705da 0x337c4378d150f7a 0x349e2a787bc9a2b))) (q (q (w 0x6e412b85cb071d 0x77c0ec82ed1a2a 0xe3e0ac888704aa 0x1fca68ac0750361) (w 0xe3e1c78d2d8bf2 0x172c3b581431a3d 0xb945cf45cb84aa 0x6e46978cf5173f)) (q (w 0x21ec12c82570122 0x9540ef81d90b96 0x56444381b710fe 0x21520dcc38f10aa) (w 0x24412b838f1a5e 0x21fc0ec81df04b2 0xbb40ac8887036e 0x56444381b90fe6)))) (q (q (q (w 0x2442a782548123 0x17fc69c8d288123 0x1ef40dbc18705da 0x14b40dc87f30122) (w 0x221c66f886f04aa 0x2461c7885502b2 0x2442b081b50365 0x6ce356872482b3)) (q (w 0x9b20dac4370bc9 0x163433f41b982c6 0x956135831483b3 0x8b4419853914b5) (w 0x337c048886f02fe 0x3372048c1590f7a 0x17b43f982ed09e6 0x34cc44185e7110e))) (q (q (w 0x9661768d0682b3 0x21bc2f38155110d 0x21ec0ac82590bd2 0x15842b180910b9e) (w 0x18520acc5ed0fe6 0x3a453742598c06 0x11021c7c3410b12 0xfc41a0853117ea)) (q (w 0x21ec48988328b97 0x53c31c88870c8a 0x34440ac864710c6 0x337e504883297eb) (w 0x218c32588b310f5 0x1fcc42a82ed0f4a 0x17a42f685eb10de 0x5642f388870c06))))) (q (q (q (q (w 0x5520accbf51106 0x177c63a47a585ca 0x153443d4bf5912a 0xa9433f4cf582b2) (w 0x344625684de9a0f 0x10aa68fc0cd11dd 0x15443de4d2f8946 0x58c0d8415982b2)) (q (w 0xc4615d83109a6b 0x221c18982ed1239 0x56467a82430bce 0x5144a941599a66) (w 0x16602c8356923b 0x2e3a1abc06d1579 0x111442a4cf58176 0x350607081069a73))) (q (q (w 0x9b26a1c0bb1975 0x9841434d4584ba 0x12bc2ca862e9a8f 0x11445798cd29a93) (w 0xc3c10985f110aa 0x204c2ab82cb062a 0x11ac68c8af382b2 0x211426a860f0c9e)) (q (w 0x5640a784e708f6 0x2cb60168b2c9a33 0x42c0868373068a 0x34643de80751332) (w 0x11ec241884515e6 0x17441ef84e708d6 0x24440985610ac6 0x1354327814f10f6)))) (q (q (q (w 0x56443f85350c1e 0x34662a7887a95e7 0x352e33286d50665 0x17c442a80e91a6d) (w 0x34643de80750216 0x1354327814f15e6 0x21ba579c1590c1e 0x13543278af30bde)) (q (w 0x34e2579c1590c1e 0x14d41b8833b0682 0x347268cc15910fe 0x21bc2fb87f301d2) (w 0x52c08580df1a32 0x13c4204874900e6 0x158c2e883df09d2 0x13da274c0910ac2))) (q (q (w 0x2d62278c4c3088e 0x153c2744d1988e6 0x32a2274c87b10c6 0x13c177802b014e) (w 0x2cac085810d059e 0xc5452d83130362 0x26643a482410296 0x204c2ab83df0812)) (q (w 0x1d40ac887f0a82 0x34e632f87129a3b 0xe940f7857115f2 0x155c47e8615062a) (w 0xdba6a6cb2b0c06 0xc0c0168ab10a3e 0x58c0d681b11572 0xb2c16787d904fe)))))) (q (q (q (q (q (w 0x29c05b8d4d0576 0x155c595810b021a 0x56443f85411026 0x19f26a6c7bd00ea) (w 0x34cc6a64d4f84be 0x2c141fe4d4d910e 0x17446a68d0e960b 0x221c27487bd1a3a)) (q (w 0x158c57988630c86 0x13a643d80910ac2 0x20ca579c4b3070d 0x10243a444e989d2) (w 0x35360a7814b10c6 0x221c1208a8d0625 0x35342048d1d0e92 0x2442b085630ba6))) (q (q (w 0xf0c3714d1d9066 0x139c272846f08fe 0xb432d8d1d10c6 0x42c086804d014e) (w 0x20cc4cc807506e6 0x173c29688130aae 0x158c2e98d4d07be 0x173c69380910ac2)) (q (w 0x2442b0856309d2 0x205c42244e990f6 0x253c498836f08d6 0x27740864d1d8682) (w 0x53c3de883300ea 0x13a4441864910c6 0xafc3b54d2790f6 0x139a6a8c2e9061e)))) (q (q (q (w 0x354e1f483730742 0x155c5b18b4f151d 0x2a3e0ac887f1026 0xbb41a2866301dd) (w 0xc54187836f169e 0x189421882bb064a 0x354454784e308d6 0x155c68e8d27108a)) (q (w 0x2dc31d88870ac2 0x354c085810d014e 0x20cc3de80750a82 0x218c0a7815910fe) (w 0x21ec27488830c92 0x2712547c87b1a1e 0xdcc272804d005a 0x2a3c2e883df1332))) (q (q (w 0x42c08680a71aa6 0x53c41980750a82 0x18ec324888710c6 0x204c2b085570ac6) (w 0x56443f887b0122 0x27163de84e91106 0xbbc135812705b5 0x6c404c82a503e2)) (q (w 0x155c18a8313021a 0xc4466e40998482 0x90404c8887151a 0x220c204874900e2) (w 0x173c29687bd09d2 0x27142e98d4d07be 0x21ec04885610ac6 0x218c1ee84e68133))))) (q (q (q (q (w 0x174c1ef8d4d0132 0x2442b08563138a 0x266274888310f6 0xc3c42a82ed1a59) (w 0x1f6427289c3095a 0x153c2e8893507be 0x49e04885610ac6 0x1b403286590d61)) (q (w 0x49c4434311848e 0x1924431814f0c76 0x264662887b1106 0x15842b1887b09d2) (w 0xba45a040998122 0xef45d9843a824f 0x114056867c89d3 0x31c461810d117e))) (q (q (w 0x11ac24e8845162a 0x204c2b086250ed6 0xc5418982bb05da 0x1ef412188631a66) (w 0x33c444140ad8132 0x2643de8243015a 0x16bc53d8832815b 0x56443f80990a7a)) (q (w 0x43403586608ac7 0x21ee03a83728d63 0x6ba461c6ad157d 0x61432d49c3842e) (w 0x194469249c58d4e 0x18a42d684e308d6 0x348c0ac84d50132 0x17d44374a7b9106)))) (q (q (q (w 0x14f42df8a8f8b12 0x33c60ac887f0132 0x215467883f11065 0x90c04c8a7b095a) (w 0x29ee04c87bd015a 0x26431785b10ac5 0x158c67f4cf18c06 0x56443f80990a7a)) (q (w 0x2ac41788d2c8ac7 0x158c11885b10cfe 0x12a425784ad10aa 0x155c2b4856719e2) (w 0x184a2b1c0991026 0x29ec3018563145a 0x33da056c7bd015a 0x33ea2b1c5f10be6))) (q (q (w 0x17bc3f9886f16ee 0x16b43de81590be6 0x1ef429e80ad110e 0x90c0ac887f0132) (w 0x184a056c0990f7a 0x2afa3dec60508ae 0x29ee27184e508de 0x2dde07180e70cc9)) (q (w 0x33c630382c30c29 0x162467bc5f710dd 0x33fe04c85bf19f7 0x2643048a7919ed) (w 0x34761f588329a1f 0x19fa693c2cd0ed5 0x33fc2748d271a3a 0x155c6878d33062a)))))))) (q (q (q (q (q (q (q (w 0xba417780991026 0x33da67fc2ed0fe6 0x1fcc67f8d0f8a5e 0x2640ac887f05da) (w 0x2a3631e8a8c99ff 0x33fe4318cff110e 0x306431a8cfb0fe5 0x158c4224cfb8132)) (q (w 0x33ec443863d19fa 0x33ee431856119fe 0x220a67ec49d1a49 0xe7c2b94cfb99f6) (w 0x34766778d2c99ff 0x2640ac8d0f10fd 0x34962c886a69a1f 0x33ec42a8d1d17b9))) (q (q (w 0x39c658852297bb 0x162453c87870bb2 0x155c1748cfb99ee 0xa0405681a50132) (w 0xbb43f98d2d9a1e 0x33ea546ca8d110e 0x69404c8557164a 0x2b460c87f31a1e)) (q (w 0x158c67e884499f7 0x2a3467d88870c7a 0x220c04c823f046a 0x26454786348ac7) (w 0x2a362f888871a3a 0x2152547c1eb0cfd 0x218c5ee8563151a 0x1fcc4b78d2c8ac7)))) (q (q (q (w 0x264618860305de 0x19fa546c5630bfa 0x147c1a385bb0ace 0x34c44b7886f0a5e) (w 0x110421e85db0826 0x3a41738bc705d6 0x204c2ab8a8d0fe6 0x158c0ac887f0132)) (q (w 0x1054011865a97bb 0x42c08386a7009e 0xb9c5e38441087a 0xc1c54687f301d2) (w 0x155c5ee823f046a 0x221a546c0991026 0x2a3444f8c191a6e 0x17e442a4a8d8ac6))) (q (q (w 0x215267dca8d17bb 0x33ec3f98a8d19de 0x33ee699830e951b 0x33ea687c1750a21) (w 0x8fc1864d179a2e 0x2a3468b85629a3b 0x2a360f785b88ac7 0xc944734d2d8b7e)) (q (w 0x353629d88329a6f 0x158e04c8cdf0ac5 0x38c07380270cc9 0x337e0a18107021a) (w 0x1afc1c386f70922 0x204c2ab84b30962 0x33e26a8c3a10ac6 0x27746a888870c7a))))) (q (q (q (q (w 0x326a67cc88310c6 0xc4c69382bf046a 0x1bdc2488143061e 0x204c2ab84b30d7e) (w 0x33e417285630132 0x277447388bf0742 0x158c2f988870962 0x33241ce85be99f3)) (q (w 0x204c2ab8143060e 0xe942dc4d278132 0xc5411f8c9b073a 0x18b417782e91a4e) (w 0x12cc04c88130aae 0x33ec693c5630962 0x189415d85f3110e 0x33e4422849d0ac2))) (q (q (w 0x196a6a8c8631106 0x1944194d558686 0x2ec32d80e70216 0x204c2ab8cd30192) (w 0x12742b086250576 0x41c05481149aaf 0x1dac58180b70262 0x1a9c3448d570fb2)) (q (w 0x34cc18a823f0d56 0x2642ab82ef05d2 0x17cc44384b1015a 0x158431282bb0ac6) (w 0xaec6a88cfb093a 0x33e4422849d0c4a 0x2a643188830ac2 0x1bdc03b81410921)))) (q (q (q (w 0xe8437186bf0cda 0xf0c013835d0092 0x22c463b88e7117e 0x155c4ee89ed1776) (w 0x158c05681a51026 0x1a2605487f301d2 0xaec44382ed19f5 0x127467e86250c7a)) (q (w 0x2a43f98689108a 0x2a643188830ac2 0x2f72344c2350d55 0x1fc0524bdd8152) (w 0x1dac23584ef025e 0x2442b08cdd0c4a 0x1d240a9813b021e 0xc0418788070576))) (q (q (w 0x2640f181df05da 0x18406f8563094a 0x221c4ee8107021a 0x17c45ee8d330fe6) (w 0x218c44180a910aa 0x17e461287f280ff 0x127431282bb1a66 0x17c4443807f108a)) (q (w 0x220c2b080a910aa 0x12b42fe407f90c6 0x43e23c84e68153 0x3a402480471419) (w 0x2c7c40d807683bf 0x204c2ab8cd50cda 0x12ac05681a50132 0x78e0118563094e)))))) (q (q (q (q (q (w 0xfb427384810ed5 0xfdc0ef81e28603 0x1fcc07481070216 0x348c18085630152) (w 0x2a604c888300fe 0x1894235881b1065 0x1584677830f0576 0x17e43f98d230132)) (q (w 0x1fc44180a910aa 0x2640ac887f1a9a 0x19941a58cf680ff 0x3fc05e80cb13da) (w 0x11ac63940a99026 0x32141c380a9117e 0x193430184b30962 0x204c2ab85f3110e))) (q (q (w 0x183c2b184a50b5a 0x105c0ac809900fe 0x2a609f8855081a 0x339405680b71605) (w 0x78e42a840d00fe 0xc06409855718fd 0x115c5ac83251a1d 0x13be2b180ad0ac2)) (q (w 0x2bc2b0c2af0225 0x1a2c3328ad104c6 0x12140ef8027070e 0x29d447388bf18ee) (w 0x3a44c183c313ba 0x204c2ab81e30fe6 0x1fc277840d0ac6 0x2b20f1c7d910aa)))) (q (q (q (w 0x1a8c34c44ef9606 0x13c0c882610cdb 0x2ac414682890b22 0xbb44b78d2b02aa) (w 0x2b40d285570c06 0x16fa3a4c09900fe 0xf0c1e48d2b060e 0xe742e04807877e)) (q (w 0xc1418386191107 0xb9418749dd8ace 0xb440ce8291141b 0x41c3b586c901be) (w 0x13bc06c80b701ae 0x13be03f80ad0526 0x151c4198a9f10dd 0x158c056845d126a))) (q (q (w 0xf0c1e48a6e88bb 0xc06698830110de 0xc3c56882d10cf1 0x1dae5cb80768d93) (w 0x1a8c3378c71059e 0x12dc37f87030cb2 0x34c4180886f06ea 0x117436482e705d6)) (q (w 0x41c085802303be 0x13bc3f980e90e92 0x2b40d288130aae 0x2114699807f0ac6) (w 0x78e42a81e30fb2 0x23f430a85671991 0x221c30184b30962 0x204c2ab80a90be6))))) (q (q (q (q (w 0x26442a88630ac6 0x78c03f82cb0286 0x6343028c1c8153 0x277405d886f0602) (w 0x201c4ce828b1a62 0x96c0748c490e92 0x155c16580a90fe6 0x1fc42a85631026)) (q (w 0x16e2054c1e30132 0xc062b38613073a 0x17f403f8d2711f9 0xc3c11a8cd3019a) (w 0x204c2ab82cb062a 0x78c04c807f10aa 0x6e40dd445d8152 0x5fc030829d0596))) (q (q (w 0x96c074828b0216 0x99c054845d0fe6 0x2b4048885503c6 0x345a048c15900fe) (w 0x1fc2fc87f319de 0xf0c1b540918122 0x2b619280a9877e 0x254a0f1c66d0321)) (q (w 0x2444198d23145a 0x1aaa03fc09900fe 0x1fa048c2ef05d2 0x56443f80991a9a) (w 0x162454288b280ff 0x5662068c848133 0x11760bf8aa71165 0xe1a277c60b1165)))) (q (q (q (w 0x17642914557878a 0x17f62c48a790ac7 0x16fa336c47f16d5 0xb943be466f843e) (w 0x1d260c68a928d93 0x1df610b821f0a45 0x17023ecc47b0c2d 0x178c4a147f383f2)) (q (w 0x34c32d480797f6 0x18c07381089027 0x12402781ae9067 0x16fa42ac34f108b) (w 0x242431c3c9077e 0x21fe18a886f859a 0xc32443c02f0361 0x308249ac3130242))) (q (q (w 0x7c435548e391c6 0x6c43308217054a 0x39c1898315035e 0x5b24eec0ff0202) (w 0x6bc0d581051a1a 0x2f6c32a841a945b 0x147c46785bb073e 0x19843328693145a)) (q (w 0x228421f88630696 0x2f4065840d13ba 0x10fa549c243158e 0x2a9e5bb86650696) (w 0xcc45b5c45716b1 0x32ca5eec6d5070e 0xa9c1864c1d8122 0x1dca659c6bb055a))))))) (q (q (q (q (q (q (w 0x33763ac8cd38be6 0x157c0e786a90bc9 0x17842cd8522839f 0x1c94146828b05da) (w 0x1aa60748aa7030e 0x2a1a672c45b0bc9 0x12cc21d8cef878a 0x33e60a5807699ef)) (q (w 0x33ee35f86f70921 0x2ddc5dd86fb0921 0xe8418c843f0876 0x33f6206841d083e) (w 0xd3a686c37f0921 0x1bec67e849106fe 0x39c5bb81430dba 0xe8418c8109021a))) (q (q (w 0x343e206841d083e 0x1f125fec4c917f9 0x211421f4d178c86 0x2d02422cb770cca) (w 0x15740e74d2399ae 0x1c7c69186a6839f 0x349e2398b4c9a47 0x652698c2ad0d75)) (q (w 0x34ce0d681b10422 0x33f437883c30d71 0x107c1d08bbb0922 0x318267ec40d083a) (w 0x1364255810716ee 0x4226a6c40d083a 0x35465bb866500c6 0x18c21f804f0359)))) (q (q (q (w 0x1bc42484d5781ce 0x5b40e386ba9ab3 0x1a4c22d8d330bca 0x1d419e87ff0d32) (w 0x195432c86610dca 0x39c07180e916ee 0x356e1d0843b0636 0x147c183863519b9)) (q (w 0x2c540d681b10286 0xd0432a8027005e 0x8dc3534d5d8636 0x34cc0d882110d36) (w 0x356c013802f035a 0x39c0748b21164a 0x2c0e78d5a9abf 0xc6c07380e301d2))) (q (q (w 0x50c2484d5b8876 0x1bcc36d834f06fe 0x34cc0a786990d3e 0xcac013802f162a) (w 0x99c3078d5d1ab6 0x38c074840d0876 0x30ca6aec3a101ce 0x19fc3898c338c0e)) (q (w 0x224a6b0c4730d72 0x35846b1c7f90be6 0x8dc183863515e2 0xc240c1851f0486) (w 0xbc58a81ad0362 0xd041a38655004e 0x18526b2c3a10636 0xdfc2488d678c0e))))) (q (q (q (q (w 0x73c2b8834f0d46 0x8dc379870d0db6 0x1a6434f869d0486 0x53c0a183090422) (w 0x2c540d68d330362 0x356c1958027005e 0x107c1d08d5d1aca 0x103421d8267083a)) (q (w 0x228407380e301d2 0x6bc0e281948e1b 0x35766998c8902da 0x19845928b4f13b9) (w 0xc2a6b2c0e301ce 0x71c0e281f105ea 0x3372185cc8902da 0x32c00581cf1aca))) (q (q (w 0x3a4133870d018e 0xc6c45080e701c6 0x1952386c40d0876 0x39c0718d5b0682) (w 0x356e1d0843b0636 0x73c4cc83bf070d 0xc645bb800b0caa 0x35a621c80e301d2)) (q (w 0x33742598aff0d71 0x183c24886f1060e 0x146c2f24aff89b2 0x356228dc2a71682) (w 0xac26acc6b91ac2 0x1c4c340865f1582 0x17842ec86150ae2 0xf2425985211ac6)))) (q (q (q (w 0x8dc1838af11ab2 0x10e457f83090486 0xc640a1821109b2 0xbc0d881ad01d2) (w 0xe846b48b15004e 0x99c20f8bbb1066 0x2b06386840d083a 0x1af4259814319b9)) (q (w 0x34cc34c869d039e 0x38c07483191582 0x35a4013802f162a 0x2eec419841d0742) (w 0x103420f82670e1a 0x2bfe2dc88789583 0x1d403588311279 0x2b0421f81090786))) (q (q (w 0x107c5dd83190742 0x2b06386840d083a 0x2d3c11b82c11865 0x33542488a9313ba) (w 0x1bc438c865b018e 0x103400581cf0cae 0x1a6433086931aba 0x39c06580bd0cb2)) (q (w 0xdbc22b826701d2 0x2a4e21c81010832 0xba4305851b061d 0x27746448b4f035a) (w 0xdd423c851b896e 0x3fc38684571526 0x103400581cf0dfe 0x1a6433086931aba)))))) (q (q (q (q (q (w 0x32c08080bd0cb2 0x99c07480e71582 0x90412183fc93bb 0x12c44cc830b0362) (w 0x35a466a865506fe 0x1bb4361865b0872 0x1984349800b039e 0x99c07480e70cb2)) (q (w 0x1bfc07f851a8617 0x1a4c6ae800b039e 0x40432c86990cc2 0x139c13380e901ce) (w 0xc2c1ba83790736 0x1c3420689dd0836 0x40407f80bd0196 0xe6c273430b9582))) (q (q (w 0x1d6c185451b8836 0x355a185cac1018e 0x1a5442286651912 0x2c0b68d56908b) (w 0x2e0e481cf0d22 0x6b4305851f0c61 0x1a4c6448b4f060e 0x7c4315830c8393)) (q (w 0x32cc28e816d0bca 0x1a4c0e481af0362 0x7261e186611932 0xc1c121868f1a45) (w 0x21540f4822f1912 0x42c0e4834b1aae 0x211436e843f0786 0xa9c2f241c98016)))) (q (q (q (w 0x182c5a0830f0a32 0x1a4611b8b4f0122 0x18ac42ac51d0bc9 0x1a441898a2d1966) (w 0x4143308c990d26 0x12dc0e4c1c900c6 0xe1c1ce887b0e12 0x2f448588450016)) (q (w 0x10fc1e182670196 0x1c3422b840d0616 0x2c6308ac10832 0x2114386843f0786) (w 0x32c05e830b1216 0x1a4620682671582 0x6dc14681851931 0x10641ce887b05da))) (q (q (w 0xf0c22b84b70d22 0x2114384870d087e 0x32c05e830b1216 0x277620682671582) (w 0x156c516c2ed0c61 0x27741c38a938abe 0x1c2421f83c3096e 0x2f4185890b108a)) (q (w 0x10341338ac10196 0x2776348870d08ae 0x21ec2dc86a91931 0x135c59a81cd0ab6) (w 0x1a444ee84d918c2 0x2f44228bdb0832 0x242c1338ac10196 0x1034185843f0786))))) (q (q (q (q (w 0x1a4c6ae46918e1a 0xd0c32c86610d32 0xde45ee80750682 0xc9c0e446a9896e) (w 0x10fc1e184b1070e 0x2f4485800b108a 0x2c354840d0196 0x2114384843f0786)) (q (w 0x103406580bd1216 0xe1c1938c988017 0x325c146855b030a 0x242c25882ed036e) (w 0x6de206843f0786 0x2d3c0d8816304f9 0x1b9433085e504c2 0x2f7403a83410686))) (q (q (w 0x12dc1c2837908be 0x2c140829f036e 0x10fc1e180b70bf6 0x242c42287090e1a) (w 0x2b0406580bd0616 0x1034348841b04ce 0x1d41cd83308017 0x2c0a7810b09ce)) (q (w 0xc2c48588450daa 0x99c56080cb017a 0x2e20686910836 0x6ba0dbc4f710c1) (w 0x1d520e4c1ad1912 0xd7432a430b8016 0x50c1854691804e 0x38c0738691021a)))) (q (q (q (w 0xe843d688a10876 0x2c206841d083e 0x9c1ae893c8617 0x1aa621f81090786) (w 0x1364386c0270219 0x103420f841d1a9a 0x2ddc57987c489b3 0x50c08680270be6)) (q (w 0x1aa407487ab0eaa 0x1eec3d6830b1776 0x103420e841f0742 0x2eec354430b8016) (w 0x107420f83a11142 0x147c1464845881a 0xbb4560cc9713bb 0x196464c86ff096e))) (w 0x31c3aa4c338786 0x2e005830b1913 0x2e62185c5f30fc1 0x659c5590abe))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(5,6678478025947689443413),(8,1053962173398220933),(9,4161241117),(11,1053962173398220935),(13,1053962173398220947),(14,80273342496796),(25,62871669684270893737582734),(26,6789194545579406041221),(28,66800826099900788803485832),(30,2150098844208105591415719610859524),(42,999917878961578119),(44,126457663250575),(45,999917878961823879),(46,69826371084375),(56,9664012297),(63,235),(67,8389115933),(70,53330475188253),(72,1819524075560099884),(73,77380661380308926557970608),(76,4685981958661636407358),(78,1139543212715417820),(81,139104395993308),(84,468426593351049284),(86,887266307572621385),(88,7933059317931674083356),(90,102814404739219),(108,959367338091946117),(135,436895898468458528),(140,1139534415280119941),(142,67103426629303556386209934),(147,8523726907),(156,563017029805056045),(170,572025879736934462),(171,15089819494550180372486),(172,563017029469773901),(173,4169428084752130842665),(174,139103791653037),(180,1315075283132653572),(181,1315079681179164676),(182,1315079681447600132),(190,810742502202318980),(199,10846928735012546469894),(200,10847144907794660253702),(201,10847144912192706764806),(202,10847144912193109417990),(205,8634116660276118233255),(208,1035923583082487942),(209,1035927981531652230),(211,2029367050631890780169),(212,220698924347031574),(217,1652879341253935148),(218,4501446958981254275122),(219,67103500528896230858514528),(220,90713736257586),(228,88255421988844984502124548),(231,14757877189211370979346),(232,38085074311363111413989420),(235,508967238012370985),(236,18777597050402363529304283675741339692),(238,633902378027517763353822347440),(239,47832446869511),(241,262474118076930293647676858374),(256,127556503502957),(260,9298240005718614311108),(262,77380587561800836117282978),(268,30239925592079),(270,30240126828564),(275,8191183131675536392342),(286,69825498636355),(298,238717171012993045),(300,69827377856572),(306,14351828127814722674706),(333,101717040758837),(346,76473192157748725034688674),(347,1080990362527146057),(365,307041168527758110209454997532),(368,130304812941467),(384,4612235519711716900941),(389,100617394569268),(392,18610672720312785016853357643666948105),(395,80273342496835),(400,887298196832829572),(401,896305396087570564),(407,1459212463857270853),(408,1459208065542299652),(409,1459212463857246212),(412,116561924366468),(422,12027664488512367419398),(423,12027736546106405347334),(424,807168341448901064183173947460),(427,14647043593585756921865),(443,68010194893611054185111712),(451,15053020595190753755202),(453,923326993851793540),(455,38387564205356126590017591),(456,932334193106534532),(458,986377388634980484),(459,119860593524899),(470,15570968781),(473,108313439215748),(474,9445881507354093682848),(475,11006746693),(483,38387453479846891496267846),(486,140754468700221),(487,572019280922140745),(494,140754468872285),(505,436900845800652817),(506,508967238012313617),(507,1139472835111821329),(528,1135039063399170237),(531,1153061708313141311),(537,1319612968828518444),(545,68723033915428),(549,170158797455621243920695779439963656994820),(558,455617248347862556790955499559),(562,572019282063188035),(563,32988570296337),(604,18610368442077862137924355328336510980),(616,57179504140296),(620,32040113316027771843526676),(628,4685981953163004616783),(630,69823015346224),(631,572019281995743291),(632,8302025743299115614368),(633,12684083232),(640,26106183779),(653,3579082728200118837280),(660,9445881507353825247377),(683,123314529255307582965866562),(688,1270064577169817627),(689,554003234286264358),(695,1639378441600868428),(696,1639371844329504812),(697,1639378441399271468),(702,633901773564589914151189856418),(706,1135039063399170220),(716,13503521126143398363182),(717,13503584177088541343790),(718,13503584176538181550126),(724,1080995317645164718),(725,1144045712428351662),(738,1148541614803345562),(741,4169428084752600719433),(766,4685981958661636603942),(767,4685941425713019543593),(774,14905536733288342437946),(787,1153060606586691772),(800,1139543211977179324),(810,22972247214609227875139588),(811,1751936540138848260),(812,1769950938648330244),(813,1787965337157812228),(814,6509723656),(815,1751958533056086060),(816,1823994134176776196),(817,3318039),(818,1842008532686258180),(819,81919790981188),(820,178283314408939000453610389508),(822,563003284902903825),(823,4169432579004298559535),(824,3350793),(827,3252501),(828,207993875794555023565875363844),(829,3252503),(830,25994340335139282386731012),(831,262470492037476332793191841836),(832,3186971),(833,2875675),(836,14905478176593219559468),(837,3350811),(839,3252517),(840,22972210321121080456060934),(842,3350821),(843,3186983),(845,3252519),(846,3285287),(848,3350823),(849,1769972931565568044),(850,262462330902642123870004674578),(851,1783483730447679532),(852,17614197995917986458219125801606103060),(853,1819512527466643500),(854,1842030525603495980),(856,122406174390864111850373126),(857,33539064520742),(859,3350833),(860,14352044320389790793794),(861,14905230450026009223186),(862,14499618272979467206722),(863,14794766178158820032578),(864,572010485097168925),(866,846777347407683748),(867,3350847),(868,1153061708312076351),(870,3219781),(871,3252549),(872,3285317),(873,3318085),(876,3252551),(877,3318087),(879,14942340130748496445506),(880,32040297801484556246286402),(881,14610298737421724516418),(882,27381252195),(883,27112816739),(884,12281626691),(887,3318097),(889,3219805),(892,3318109),(894,3187039),(898,3318111),(899,80273342496875),(901,15053110685878018850874),(902,37935298805765),(903,756685010740740136),(904,729663412976517192),(906,954843394345042004),(912,1134987379439861884),(915,1143994578694602878),(916,1080944183911415920),(917,963850593599782998),(918,819735405523927094),(919,1035908187637710950),(920,1008886589873487968),(922,657604719426961424),(926,140204713058524),(927,54429382639636),(932,468430991934283783),(936,9445746396616225054880),(942,80273342496840),(949,653654103621245821291096752132),(954,4021858626415561875526),(956,572011034853392434),(958,468430992672546863),(960,13503584177088541343783),(962,810728206269186100),(963,572017632124526614),(966,1153061705090981983),(969,130306356584580),(972,563000534513369133),(973,121504558719036),(975,572025879535558743),(978,860257356205662311),(983,2150098844208105591415721020260358),(990,68726725271643),(997,1117012568181407864),(1004,563017030140862524),(1009,1139534415280120004),(1010,1035926876180766772),(1017,4169432579004164341805),(1023,2150168177918503742550628840783876),(1025,8855473082259450224692),(1027,53332018634781),(1029,9194176532),(1031,12080619581),(1033,119989023840511190087385094),(1034,77380144799411771899838671),(1035,120960574455877),(1037,62128917282889),(1039,1116972980930379896),(1041,103366442524805),(1043,262468981064678267941168398340),(1049,47831507435527),(1058,3911101603527679721492),(1066,4501469469831491633191),(1073,508963938873499696),(1079,14905541226988338389021),(1085,468418346611146793),(1087,122106193731488467210469405),(1089,4169450606598961078320),(1091,3837233542096905895941),(1098,463922444504809545),(1099,463924093772251215),(1100,8855473083358559150134),(1101,136347495407669),(1102,46732801212438),(1103,69827377741886),(1104,51682885672982),(1105,563009333223923780),(1106,69825297276990),(1107,46733271195701),(1108,46733271162933),(1109,3837386676579804168214),(1110,463922444504735766),(1111,172881056005563541084852520398541734068228),(1112,47832447057940),(1113,572024230469492798),(1114,103366241099797),(1115,140754468872412),(1116,67624126308374),(1117,51682885394454),(1118,34088551882774),(1119,50583374045204),(1120,32988906012701),(1121,2292174757820739162940200808988716),(1122,5570469917),(1123,1067452076055724084),(1124,12950091770787864870978),(1125,1148557009039925468),(1126,118209580613684),(1127,4464621033075656753200),(1128,572010484829167671),(1129,140754467659837),(1130,69827176415287),(1131,1148557008301686972),(1132,139102986403949),(1133,626454483561356895021456293920),(1134,96113661366432238636785710),(1135,16711139414),(1136,1153060609002799292),(1137,252564251418715710793019604996),(1138,7010591510958125162646),(1139,47834460618772),(1140,69825498669118),(1141,9335137999664684212432),(1142,77380587521269540660576461),(1143,382843355748802580),(1144,1148557008301629628),(1145,37782510801541033137176588),(1146,572025878662783005),(1147,62126568054816),(1148,572019278774345760),(1149,15570600045),(1150,69827377725500),(1151,69822679744544),(1152,120960776315085),(1153,69822679760934),(1154,69827377725493),(1155,116554742792225),(1156,32989040255012),(1157,5839020054),(1158,563000534983155741),(1159,572010484829143110),(1160,508960090515644448),(1161,4685981954812271992864),(1162,13540387581146570522690),(1163,2271904730338006202848682145497134),(1164,887266306565939270),(1165,69825498636343),(1166,508960090381426717),(1167,29140279623709),(1168,34088551882790),(1169,144296839291692997547935750815164783443972),(1170,17614360195764021198591594200123359236),(1171,262470492258846274375257702404),(1172,9335106447525834768546),(1173,130300517498933),(1174,105007051849766),(1175,563003285104230429),(1176,572010484829167686),(1177,108308070047826),(1178,34088081924117),(1179,76774980719648480066453646),(1180,1044925281893040220),(1181,9297717512835561070645),(1182,262470492037476336092465086468),(1183,69827377856604),(1184,69822679785510),(1185,436895898602479645),(1186,15569821733),(1187,69822679752751),(1188,91817744195634),(1189,62126433837088),(1190,11878760480),(1191,69825498677335),(1192,68725986992181),(1193,508960090381426720),(1194,6510067772),(1195,4169432588350818648072),(1196,47832917008422),(1197,91813382119446),(1198,954831846989602900),(1199,122601385541654),(1200,68723033899040),(1201,4169401049959085973512),(1202,105181121517887267174752284),(1203,51682885550135),(1204,30240126844950),(1205,572010484829044791),(1206,72542264363739312596639814),(1207,68727664943149),(1208,29139205857288),(1209,508946893288841254),(1210,38388007008284184792236081),(1211,6715123802920792277024),(1212,139646432878613),(1213,12080291861),(1214,114905475416096),(1215,68725181440053),(1216,572019281593032745),(1217,47834259308599),(1218,47834460635191),(1219,1148557009039925461),(1220,563017029805252677),(1221,572024227046481952),(1222,277331515939624790701357154348),(1223,100061262823445),(1224,100062068129825),(1225,46732935602212),(1226,98962556485665),(1227,50583239688245),(1228,468418346611163177),(1229,67623992074260),(1230,32989040254996),(1231,68723168157716),(1232,563003285440167968),(1233,544997683828957251),(1234,3837386668333064380454),(1235,563009333223923732),(1236,468414498119122985),(1237,9371594577066536345673),(1238,68725651431484),(1239,563000536661000252),(1240,1157562001888608368),(1241,139646433239073),(1242,382843355278901268),(1243,4832337973),(1244,5704843285),(1245,53332018757661),(1246,101167217877140),(1247,46732801359908),(1248,131948912222229),(1249,3837206520499544596488),(1250,17613609726801645310645872814238875652),(1251,46731391901704),(1252,436895897998401565),(1253,14647174191377277050886),(1254,92368641007625),(1255,139103791587492),(1256,108307600261140),(1257,69825297104947),(1258,436895898602676292),(1259,436900846605959197),(1260,436895898602283028),(1261,138546787393569),(1262,4095641094161963606038),(1263,50583374045237),(1264,819705715421233206),(1265,138550679412790),(1266,563003286044188704),(1267,30238717313031),(1268,139646432944181),(1269,810701265482457140),(1270,47834460635158),(1271,46732935602205),(1272,963817604961984565),(1273,9371513496329654018101),(1274,819708464737198134),(1275,6641264762434041053204),(1276,314473646348532946167048814636),(1277,131948911960085),(1278,29139205685253),(1279,40134322061317),(1280,6198614968856924717088),(1281,116553870188597),(1282,117653516034101),(1283,118761550749717),(1284,62128917299273),(1285,14831853662),(1286,12818284576),(1287,127557644353669),(1288,47833453879334),(1289,6510051376),(1290,572010485164728352),(1291,563000534983155732),(1292,55010736987444143943237664),(1293,68723033915421),(1294,68725986730013),(1295,68723168157725),(1296,1143983582973714485),(1297,436889299586457629),(1298,120960574455941),(1299,9371909852130196578344),(1300,810716658913746996),(1301,131944684003356),(1302,69827176546359),(1303,436896998315237396),(1304,436896998315434013),(1305,117654254436385),(1306,999887088206897294),(1307,563017031214342189),(1308,311992929939422362203222278210),(1309,8854941611870869143605),(1310,62126433763345),(1311,1135012121807331476),(1312,101167217672325),(1313,16912982191),(1314,90713736257556),(1315,1044942869716443156),(1316,17046683681),(1317,139646432935984),(1318,47834460618805),(1319,15570935972),(1320,139646433468477),(1321,9445881516150522241214),(1322,1067415241476603952),(1323,47832447033364),(1324,47834460512285),(1325,468414496642506790),(1326,123151745196053),(1327,15033172001),(1328,4026925085),(1329,12683968541),(1330,8389001245),(1331,4464607518428148342854),(1332,562997787881611284),(1333,562997787881807901),(1334,495453140528291910),(1335,4058752127208035762198),(1336,68725315903517),(1337,4169432575156477370376),(1338,562996688168656916),(1339,7674638264415596716168),(1340,572024230469492830),(1341,1010196855158174857030877593632),(1342,314470321470415540720478142508),(1343,31435871762645741338026025),(1344,4058752127206894788649),(1345,1076417492458979366),(1346,554003234286264390),(1347,69827377872990),(1348,77380144799411771631329440),(1349,1049457474728665236),(1350,4169459613797343174701),(1351,2150158270771006118243477641109550),(1352,972894630654935133),(1353,8523702327),(1354,572025877857533981),(1355,126451958226985),(1356,13154680941),(1357,140754468872380),(1358,572025879736934494),(1359,463918595878494230),(1360,4058752127208035786790),(1361,8191210148874247389329),(1362,4685981958109867147281),(1363,123616465476733269268643844),(1364,828762946816958503),(1365,4685981960860727042096),(1366,1139534415280119956),(1367,562996688168853533),(1368,69827377872958),(1369,138553900974141),(1370,16912023613),(1371,131949516365865),(1372,2150190453584585897409895756611588),(1373,1076490610653593648),(1374,1787965339640979460),(1375,123314603042287727034376258),(1376,4685936904520669257750),(1377,17594132267013),(1378,31434395847458016482033672),(1379,62129588469808),(1380,12281954371),(1381,103366241058837),(1382,37480722203628425615786028),(1383,34088551628819),(1384,4161200147),(1385,69822679760918),(1386,572010485097603104),(1387,5963285945831363328468749115490310),(1388,391851654649405462),(1389,12281757763),(1390,990910679572979845),(1391,1823994134915096582),(1392,1144034165945630846),(1393,121501739794452),(1394,1067415241476603984),(1395,846777347407683732),(1396,508960090381459488),(1397,62129588469840),(1398,4169450606599095320655),(1399,40134926139414),(1400,16912310332),(1401,1010197459362780703868869771330),(1402,8389484636),(1403,68725651243067),(1404,69827176046639),(1405,1761347),(1406,69825296998447),(1407,8854932610720404930640),(1408,9999482888),(1409,100617462030484),(1410,2271892347914856037619194541916176),(1411,2271892346101135253292025345753104),(1412,68726725238869),(1413,30239858483222),(1414,1946337300),(1415,68725651152941),(1416,8389361723),(1417,468430992672219143),(1418,46731995906053),(1419,3837386691975651647561),(1420,3837386691975785865248),(1421,980480551227314684194674253890),(1422,12396716470724299653136),(1423,20605184100368234123130393486312914948),(1424,8523702366),(1425,69825297104955),(1426,8523595835),(1427,140754468700269),(1428,572024229395554336),(1429,69827377455136),(1430,207994783005536658841307095046),(1431,108312969494662),(1432,40134926139412),(1433,468427692459982865),(1434,30239321489415),(1435,3837107435808439205893),(1436,110016861820450415651160108),(1437,76170185763930494244798588),(1438,972895727079120967),(1439,572024229395554366),(1440,69826370846779),(1441,1148557009375428796),(1442,68725181653069),(1443,1819515829424324652),(1444,15053047628335000698926),(1445,170161456337568176345753891790966115942406),(1446,68725651497020),(1447,1819512527466668073),(1448,69822209974304),(1449,981902380337037398),(1450,136347831435325),(1451,2576128491365168170659189658861612),(1452,50583642480708),(1453,3837386668332527419400),(1454,8634058124478226407589),(1455,563003286043754525),(1456,68727664812061),(1457,122408425186410819356295234),(1458,119688342092277903713206338),(1459,12913288357382778961998),(1460,40134322061329),(1461,52232909922372),(1462,103366442524835),(1463,9297978721614351212598),(1464,959366236432547868),(1465,13429720619805472890917),(1466,68722698330144),(1467,1842020080779714564),(1468,6493974569610130817159),(1469,3837359659931050475552),(1470,40134322077703),(1471,364831706756415510),(1472,69827377520690),(1473,12027664488512367419431),(1474,33853944681730844303654916),(1475,2271899774345981467347977513771069),(1476,8560081976655523119113),(1477,4706088535477877643381044008779910),(1478,56628540227631),(1479,17614360195764928077450771906454241284),(1480,468430992672694351),(1481,364831706622197780),(1482,6979977283),(1483,4026900497),(1484,68727664902197),(1485,1747458235386396716),(1486,53332622876701),(1487,828762947890700311),(1488,756673463116800040),(1489,508963389319012425),(1490,572019281996005438),(1491,126455112474729),(1492,3732416484562157569832648654241855),(1493,132506721886381),(1494,8855193826645483528232),(1495,117110337872005),(1496,50583239802933),(1497,572019281391935567),(1498,9445872506202488479932),(1499,563003285842878496),(1500,68725651120160),(1501,52232909922324),(1502,118761551700173),(1503,5839020087),(1504,5704802357),(1505,1044954424857100437),(1506,3691421725),(1507,423386197419933718),(1508,69822679785494),(1509,120960776315013),(1510,69827377668125),(1511,69824827285557),(1512,53332488618013),(1513,68725986992195),(1514,53329870954518),(1515,6509740052),(1516,981901280825409620),(1517,15053034108739421585474),(1518,8275485590293334547251287871209476),(1519,549493036112338997),(1520,67074706038837),(1521,2576128490155799620174094440783916),(1522,51682885673015),(1523,69827377725469),(1524,572010484829167645),(1525,9445881516150320775343),(1526,1062977067489263784),(1527,139104932995292),(1528,727940178971584252433408524294),(1529,37783433377475084505653318),(1530,4058752127208505663561),(1531,29140413816852),(1532,9335137999664684073136),(1533,46732801359901),(1534,9408924968811890999441),(1535,76473450434700800018350225),(1536,8302034753247350751377),(1537,4464440867097980248072),(1538,66525352976425),(1539,8120721449),(1540,563003285440069692),(1541,959366236768223379),(1542,1153061708313141438),(1543,1153061708312993982),(1544,1153061708514320574),(1545,68727060406304),(1546,14429438019),(1547,423386197889835030),(1548,51682885484599),(1549,14227628085),(1550,122106193749526507837579308),(1551,391858251249369095),(1552,12027736547755672788998),(1553,123153825849411),(1554,69823015346208),(1555,572010484829167638),(1556,436896996301971476),(1557,1139547610023633044),(1558,118761551667348),(1559,62126433837085),(1560,69827377741879),(1561,130684215305685465001102530964950765060100),(1562,3837161484502867968005),(1563,572024230469492791),(1564,8302007727800557535380),(1565,4464607518428148080678),(1566,15944260919304),(1567,51682885427238),(1568,139104396050596),(1569,508960089911697440),(1570,6308945987),(1571,572025879736934455),(1572,47832917008437),(1573,12080816263),(1574,40134322077713),(1575,47832447057928),(1576,572025878663061559),(1577,140204713058492),(1578,1260136399559269751729759626670037723579990020),(1579,4685909891720273322016),(1580,121510263562405),(1581,77380587593332632860598448),(1582,1139534415213011092),(1583,1153060609002791125),(1584,123314344747336099095494722),(1585,468430988847120391),(1586,9445872506193092165652),(1587,2990417),(1588,3800452665381587591190),(1589,391853303446970388),(1590,1139547611097530580),(1591,5839044627),(1592,56630687899667),(1593,633900261816965561004399952032),(1594,4058752127208774099017),(1595,47832446959624),(1596,54432000286740),(1597,10846928735012546469897),(1598,51682885648403),(1599,311992929976338370547801489474),(1600,76771438557433324471173196),(1601,47832447107091),(1602,563017029335531597),(1603,13503584176538181550119),(1604,92364681314325),(1605,1747425245675167748),(1606,170159961016954809447304334504568998232070),(1607,508963937866604583),(1608,1139534415213011140),(1609,2515298598550982996049172416266306),(1610,68727664771117),(1611,572017629976780822),(1612,252563344724350999821138575364),(1613,2576128491667288936085707345477676),(1614,53332622811168),(1615,136901412306998),(1616,16710942774),(1617,252559716987521837668862312452),(1618,12876304794493026664514),(1619,20605184100368234344513846969725632540),(1620,262463237744553761983627837444),(1621,3837386691974174916615),(1622,1416249785052081217925436198531683246273609732),(1623,19948899517284195091136516),(1624,262460819745340580137078677510),(1625,8389484597),(1626,4169459613798484222000),(1627,16711139430),(1628,1008926177124515936),(1629,262470492037476332790507159556),(1630,14905446626106859135008),(1631,68725987065885),(1632,4058752127205888016406),(1633,4058752127205888040982),(1634,9445818464107209556137),(1635,14227513365),(1636,2150173130585465956269840052797468),(1637,8191327264457878585478),(1638,163426221028544491710826299398),(1639,4686022496006420889679),(1640,572004986935435337),(1641,12281954332),(1642,119687567288493311217205314),(1643,13503521126143398363185),(1644,562996686692458525),(1645,17614096571487847391846150224063021060),(1646,8456159260),(1647,15089828503399575035924),(1648,563003285440184340),(1649,572025878663061566),(1650,441403896880578610),(1651,2150187984958800258232302042628102),(1652,463904850171043881),(1653,3837386668332997222408),(1654,2576168108166508387948204992708652),(1655,572025878461669447),(1656,68726724976693),(1657,46732801130504),(1658,144296838723706290810587421937615167987716),(1659,572025877991931983),(1660,79791760605874267346747396),(1661,2515281263158786803703400460992540),(1662,20605184107797385848199119146064183300),(1663,1639378441399312428),(1664,20771479616327491572077834781940203566),(1665,463901001746030614),(1666,463918594066391081),(1667,2150158270771006118244577354039340),(1668,4685972946511357853718),(1669,1071984270166507591),(1670,105181121531399714988720156),(1671,2515271359638251137211016323072004),(1672,572010485164728400),(1673,423386199232012307),(1674,468414496642506788),(1675,9482711945103239266344),(1676,68725584339012),(1677,7342691439533838475398),(1678,62126568210477),(1679,46733808074805),(1680,2150170653798360943369593620054020),(1682,119688342123810798424244268),(1683,68725584339004),(1684,572008833883758630),(1685,47833453936695),(1686,508967238012370989),(1687,76170591758970140204040388),(1688,14905252968024146075666),(1689,727940178934492589958258294790),(1690,743151116342337544),(1691,108307734503444),(1692,1643872141999194156),(1693,68723637919792),(1694,4685936917166730846270),(1695,6510067760),(1696,30238717411347),(1697,2150158270771006118239077111218180),(1698,32989308690468),(1699,34088820334630),(1700,572024229798355023),(1701,25390246427791075900964868),(1703,212945636025596127444004290564),(1704,123615875086324775312834564),(1705,3837359658831538552840),(1706,119989097659022580941733892),(1709,17281870721989794074003497193761333252),(1710,48855051566222282389220541967431155716),(1711,172880724428820483756333493643482421862423),(1714,21103644626023467697563645397610700804),(1715,68726724984891),(1716,1159768072578602085236933277283186641096196100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610890,get4 s2610890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fe5a7887f0625 0x18ca691c30b0f8d 0x17cc22d87730122 0x35363ac87690922) (w 0x1da46a68473070d 0xcf469981650286 0x1a4432a810d0682 0x198437d86991ab6)) (q (w 0x38c0748d510cb2 0x10ec18d88a101ce 0x103420e841f0742 0x357c28f86349a9b) (w 0xc1c18482731a46 0x9ca6a8c0e90876 0x35444504d57824a 0x6c4206841f083a))) (q (q (w 0x9c0178b15035a 0x3536206841f1a9a 0x1f5c3e38d650615 0x3a46a680cd0196) (w 0x103421d831b1142 0xe142484d4d8016 0x1f5c6b486a89aa3 0x17926acc3191066)) (q (w 0x1a442af855d04be 0x356e21f8109108a 0xefc09f81b7070d 0x2664227810d07be) (w 0x10e45bb865500ea 0x20cc252843501c6 0x105c6ac8d5b0632 0xc642358bbb1066)))) (q (q (q (w 0x103420e841f0742 0x2ddc5798d22836f 0x2c0db4af38fae 0x1aea0dbcd4d0bf6) (w 0x5641c346bb8cc2 0x353625884b30c06 0x6de005897b036d 0x1f32534ca690ead)) (q (w 0x1034065841f0656 0x9ca6acc1b70016 0xbc0d88d590612 0x32c0358b15083e) (w 0x27da0dbc40d036e 0xe6c32a49f7881a 0xd1c630841b09c2 0x1a643498d5d0682))) (q (q (w 0x4045bb86590cc2 0x1f5c4fb80cb01fe 0x228407380e301d2 0x1386206843b0636) (w 0x2ddc32a833d070d 0x27de18d80e701c6 0x11e46acc6910cb9 0x1384066841d083e)) (q (w 0x10ec07180e70636 0x139a270c40d1142 0x25ec26c4d5b829e 0x2c27087c90fae) (w 0x1da426c4d5d836e 0x35744a18bc1019a 0x2c20681b709c2 0x18d422d8556836f))))) (q (q (q (q (w 0x138633080910c66 0x1eec4fb84750ea9 0x4943aa45578742 0x4342ab802f04e6) (w 0x10ec07180e70d22 0x107c1d087ad1142 0x10343d480cd083a 0x33e22abc1b70016)) (q (w 0x10fc08481070092 0x124267cc67116ee 0x27f413981430596 0x2ddc3788027005e) (w 0x1f1425983870d72 0x211407487ab0be6 0x107c1d087bb0f5a 0x155c5dd840d083a))) (q (q (w 0x2c0db87a9019a 0x38c0738d588aaf 0x155c26c88a10876 0x33420e841f0742) (w 0x6dc3d487ad0f76 0x20ea005c40d0016 0x17922abc7e70be6 0x116c02e834f0a32)) (q (w 0x1a543724d5986fe 0x357e0b681aa9abb 0x32ea6b0c2c11acd 0x2b1a6b1c32b067a) (w 0x19942704d658486 0x272e4e586a689c3 0x2e92443c027110d 0x32ea554c5fd1552)))) (q (q (q (w 0x35a60678475090e 0x6c259bc023166d 0x17926b5c0230056 0x16e26b6c55f0aba) (w 0x7226b7c3bd078a 0xb1c1394d718d26 0xf1467d4d7382ca 0x35d631986350c12)) (q (w 0x22ba591c2f11645 0x1d92457c25b02ca 0x21402f4d7781a2 0x34c41e286de80bf) (w 0x2c842ee89d30c5e 0x182c15286329a63 0x6bc10d85bc9af3 0xcf419845bd8462))) (q (q (w 0x1bc437b86b90da2 0x3542368c3a10922 0x8c435346f786f6 0xe942b94d518476) (w 0x121423986e29af7 0x35161618d449afb 0xc3a1bac3751a19 0xe8432a4d0d857e)) (q (w 0x184a6bfc41d083e 0x17cc3fa4d818bba 0x21926c2c8b71b07 0x358a6c3c63d0c76) (w 0x1fb26b1c3270686 0xe944414d898be6 0x3624435488399f6 0x36362f987589b17)))))) (q (q (q (q (q (w 0x220e43184571105 0x363e0b282d304e5 0x1d9a6c8c0eb015d 0x19c1b74d938bde) (w 0x17cc4424d958686 0x36660fa81b09b2f 0x35a26cdc0810259 0x150c2844d9d817e)) (q (w 0x2b3e0758ace9b3f 0x1f846d0c5ef0fa9 0x369601183729b47 0x17020bec58102f9) (w 0x61c1a74da78486 0x178449686369b53 0x61c54085250b0e 0x79603f81e4925b))) (q (q (w 0x24a2104c07f0411 0x1fc008492980fe 0x5e03f80168023 0x15f200dc07f0035) (w 0x1fc15a457d80fe 0x83603f820c856b 0x66a5aec07f16b9 0xa0c2f2407f80fe)) (q (w 0xa0e57a88808337 0x5b256bc1f115ad 0x17bc3ca4dab83ea 0x8c42e04dad8f4e) (w 0x1e126d7c5b90b3a 0x3dc1484db18022 0x32540ac867e9b67 0xf0c63f4db59622)))) (q (q (q (w 0x36e617586aa9b6f 0x2d3c65e8313059e 0x6de0d281b69b77 0x1cb26cecd9d083d) (w 0x1cba6dec0110036 0x36fe008801b002e 0x55c60fc25b183d 0x370e06387649b83)) (q (w 0x36c26e2c0c70ee5 0x1d526d8c01b002e 0x15e42864dc781a2 0x1dca6e4c54f02e2) (w 0x6c3874dcb81a2 0xbfc5f54dcd8022 0x7926e8c9291b9f 0x47409e4dd385fe))) (q (q (w 0x37062068dc0823b 0x15942ee81b90a19 0x2c4c5f841b98c2e 0x375e16586189bab) (w 0x42c3328049087d 0x10340a780bd16ee 0x376e2ee826c9bb3 0x260a6eec2930015)) (q (w 0x151c2874ddf8786 0xaf416386aa9bc3 0x3796581800a9bc7 0x1f4a6f3c2d10ea9) (w 0x376c30b4de9819a 0x37b610789289bd7 0x1d7a6f7c14b0e65 0x37c6206841b1ac6))))) (q (q (q (q (w 0x2f746f9caa71b25 0x37843b34bdd881a 0xde40ba8bdd0682 0x260c6f8840d1306) (w 0x31c01680050eb2 0x106c192841d017a 0x1dcc3ac8ddf081a 0x2c206841d018e)) (q (w 0x10740638cd297bb 0x10fa5eec40d17ba 0x25ec20e4ddf8686 0x2f762068bdd1be3) (w 0x377a6fac5870c6d 0x25ec45f40ed81da 0x37660658dd89bbf 0x2f74255800518c2))) (q (q (w 0x37e600284d89bef 0x2d0e31d8dd11685 0x1b126e8cdf71bf1 0x17cc6e84df782ea) (w 0xf0c4c187589ba3 0x1422b840d18fe 0x37e63b88bdd090a 0x1fe46dbcdb71309)) (q (w 0x115c6fc8489090e 0x2b926fcc00517ba 0x187c3fa83bf0792 0x121c31e8b4318fe) (w 0x12943ac87ed0efe 0x11ac6fc800508ae 0x2f46f94ae597ba 0xe84384841f0196)))) (q (q (q (w 0x26141e18cfb096e 0x183c5ee8457081a 0x37cc2438db69be7 0x145ee845715ca) (w 0xc3a572cdd11bf2 0x5d46f04db78582 0x2b962f98ae49be7 0x1f24074897b1089)) (q (w 0x12243ab4df995ca 0x37f622b8c7e9bf7 0x2f7226ccdd909b1 0x17dc3f24dd99bfa) (w 0x37e42f987c69bfb 0x17dc42f4ae595ca 0x92c12781e49bf3 0x380611f81689bff))) (q (q (w 0x196c56785611b21 0x3704138841f005e 0x1a2c2068c1f04b6 0x1a2e07488448ac3) (w 0x37444048de91b16 0x107a6c5cae504ce 0x12dc1d0870902ae 0x1bd20abc45718fe)) (q (w 0x55c1ba86fb0ac2 0x55e2068c1f08ae 0x195c0fa868d02d1 0x9cc2ee802f0c2a) (w 0x39c0718d1f04de 0xb2c4f681b7019a 0x2b9422b8c7f0786 0x2f742428d8b09aa))))))) (q (q (q (q (q (q (w 0x8822b0cae51782 0xb1c34b865f0326 0x9742908309060a 0xf0c1e583c90de2) (w 0x434138873f04e6 0xbc0008cfb0922 0x107c67e83a1004e 0x10342b080cd1782)) (q (w 0x2b945ee8457036e 0x247a0c9cd8b09aa 0x7cc01e80810466 0x19d43428115025a) (w 0x229c139802f0cb6 0x39c07182c90286 0x107c63f83c3087e 0x135422b840d1782))) (q (q (w 0x121c57280d11b16 0x1eaa0c9cbdd0326 0x15840ab41f38be6 0x146c584d517ba) (w 0x55e57281930502 0x47c1698d91195d 0x874137841f005e 0x96c002815701a2)) (q (w 0x2b940c98281183e 0x47e5ee81b7081a 0x55e17d82f703c9 0x1dca0c9c5f710ed) (w 0xb4e08f8bdd0912 0x318217bc47d0ee5 0x107a1e5c4ab09b2 0x37b46fb44d98742)))) (q (q (q (w 0x21dc34c8527031e 0x38c01385f70cb2 0x4341e183c901ce 0x50c6ec841f020e) (w 0x10343b98487018e 0x224c3d381b70f8a 0x20941e587fb05a6 0x22322b0cbdd023e)) (q (w 0x9cc05183091106 0x33f4013802f021a 0x21ac169889308d6 0x47c5ee88250796) (w 0xb4e20680cd083e 0x2fec2f085210325 0x37641e183c905a6 0x1f84066841f0742))) (q (q (w 0x2f7420683cb0ac2 0xb4e08f87fb104a 0x47c4128dc50d15 0xbc6bf411f85a6) (w 0x37fc2d285d285a7 0x18841d582dd1252 0x721e5c57b0c3e 0x1586008801b002e)) (q (w 0xf2c5a184cd09a6 0x188a1e5c7530c76 0x31c6c644cd9252 0x17cc3bf4685917e) (w 0x17bc49187ee95cb 0x50c20f810d004e 0x1d642438475018e 0x103421d804d0636))))) (q (q (q (q (w 0x47c34288a10be6 0x278620689e08d0b 0x27845eec4890eb1 0x47c5f2868493c3) (w 0xcf46b18d9c8d0b 0x9c267ec475081a 0x22da6c5c41f05a6 0x106a6c3c8651b0e)) (q (w 0xb4c1394d919afa 0x367600b8dcc85a7 0x32ba6dec0171b79 0x64a657c02f058e) (w 0x2f943fd883b0682 0x47c342840d0876 0xbac11a8312823f 0x373610b81908d0b))) (q (q (w 0xe1a6e8cc83159e 0x2b5464e8b77077a 0x12b407f80cb09ca 0x29c43ab4dd98636) (w 0x37b60ce8db29bd3 0x239215cc2b903c9 0x380e16f892902ae 0x33163ed88c71989)) (q (w 0x64200fc01f0cc9 0x8fc4414e058436 0xd3c2cc841b19fa 0x1b6c3928d4d065a) (w 0x1a8435e86590d46 0x13c0c886990d3e 0xa3428f821b04c2 0x103421f8c970512)))) (q (q (q (w 0x336e1958cda9107 0x166420f83eb1b49 0x1b6c392832d069e 0x1a7c35086bd0cb2) (w 0x147c10d81910d32 0x18d46948609078a 0x6dc17688d501d6 0x2284206843b009a)) (q (w 0x3dc398432d823e 0x32c33248d581e2 0x12c43544cfd817a 0x564206843f0636) (w 0x21126d2c11f0c06 0x103421f831b131e 0x38262fb87669c0f 0x107c45f83a10d51))) (q (q (w 0x47c21f831b0962 0x379470346a9881a 0x107c66d87e69bcb 0x12c42068d4d19fa) (w 0x38c002811f0966 0x50c3864e0781ce 0xe1c67d8cf91c17 0x22fc20f8cdb0742)) (q (w 0x38c0738e07131e 0x12b40db840d000a 0x379408f84b30962 0x220a6f2c00b1606) (w 0x12cc25884ad036e 0x47c1768acf177e 0x37966f2888381d2 0x36962068da5083d)))))) (q (q (q (q (q (w 0x37dc15d8a990c29 0x180c6d28e0702ea 0x103405b841f064a 0xc6449e4da5823e) (w 0x369466f8cfa927b 0x22fc1d08387095a 0x107c18c84b30962 0x1a2c08f840d016e)) (q (w 0x379405b841f0632 0x18c266fc00b081a 0x2442b88da58b22 0x106464a8db5127e) (w 0x180c0ac86df0e32 0x10fc022836e9b6b 0xbec4724de58686 0x21d44948df69c0f))) (q (q (w 0x5bc0ab4e0d8f2a 0x1d62707c9290d8a 0x29c6b48e119c12 0xd04026841f0836) (w 0x334421d831b1142 0x1de26b4c11f081a 0x358c5bb86bb0dca 0xd046b480e30656)) (q (w 0x10ec026831b164a 0x47c66f88a1081a 0x35a6581898e8ef3 0x107c709c0b70016) (w 0x10645a54e15881a 0x2ac6984b4b814e 0x11cc67385190bca 0xbbc1e28b4b117e)))) (q (q (q (w 0x180c44f8a8702b2 0x10ec026831b164a 0x2d2e08f88a1081a 0x24a2698c0b71ad1) (w 0xad44724d6991ca 0x17dc43a87951c1a 0x1c4c2b781fa856b 0x14642f282650d4a)) (q (w 0xc1c304805d14f2 0x35d467d82ef060a 0xad41a3810d0286 0x1034013802f0052) (w 0xe84235831b164a 0xb343b58d0e8053 0x19ac6ac84911246 0x1aec27086dd0df6))) (q (q (w 0xc6c59286650cb2 0x996206843b009a 0x43415ac1430eb1 0x103421d800b0052) (w 0xe84132802701be 0x1de45a58e13117e 0x6dc08f8cdf1142 0x37743f3400b9c2a)) (q (w 0x228407187790016 0x10346bf400b99be 0x996013865c8053 0x384c00580e30052) (w 0x13418d87791c2a 0x337c450840d0876 0x337c21d831b065a 0x25ec20f400b881a))))) (q (q (q (q (w 0x29a2014c00b081a 0x12cc01487c91b6a 0x1466005811f0962 0x2bca352c00b12f5) (w 0x1aa41d08cfb1c16 0xa428c86a5117e 0x47c25684b10966 0x10ea014c00b0f92)) (q (w 0x10343e380291bfa 0x220c19640298016 0x2e00587c90052 0x7d41364029949a) (w 0x18c42d8830c865b 0xb2c30a8a370122 0x335c18645198c06 0x2be418646a58c62))) (q (q (w 0x1aee55787588d53 0x9cc0fa802f02d1 0x16ea36ec2cb0c2a 0x6dc36e476b8b22) (w 0x180c6a686950016 0x3340148319023e 0x355c4fe47798016 0x21145bb8027005e)) (q (w 0xe841c384190016 0xc6408f84b30962 0x12c425683a119f6 0xa418c811f0966) (w 0x2c4ef87798ef2 0x34c32d8d7c9107 0x248e20f841b0182 0x10646be868f0db9)))) (q (q (q (w 0x2a1c1e289230c06 0x10345e0843b009a 0x3040698ca88dbb 0x23f420e81391af2) (w 0x2a1c026821f0dba 0x227c5e088a10876 0x47c0db840d0c06 0x1e5236ec8830016)) (q (w 0x2d2402e49238bee 0x35d436882ef16ee 0xd0419583a10632 0xe8423a89f68da3) (w 0x7d42e049f78656 0x1384182830704e6 0x35d436880e3021a 0xd64668835d13ee))) (q (q (w 0x106418c811f0656 0x103421d804d0742 0xd6600588831142 0x434017830504e5) (w 0x103407186911afe 0x1341d084190632 0xe8418c8d7506bb 0xd744e944e189aa)) (q (w 0x47c1ac84e117f6 0x103421d84d50016 0xa436e88831142 0x37e423687fe86b3) (w 0x103421d8cd10682 0xd761d083190656 0xd74416847d0ebd 0x47c44183590052)))))))) (q (q (q (q (q (q (q (w 0x11b46b187e6823f 0x38c21d83590fda 0xa418c811f1142 0x2c4ef8883081a) (w 0x47e0f881688053 0x18d21acc39d06d5 0x2f921aec9211c0a 0x10345d880290ef2)) (q (w 0xa6549800b8016 0x148c270c5f710d9 0x7340e7869d031e 0x7363f8855d0ab6) (w 0x2f408381430ed1 0xd2c27041cf81c6 0x1fc40e680e7087e 0x7360db840d039e))) (q (q (w 0x1382014c00b0052 0x2c2ae855b18ea 0x7360e6800a839f 0x156c63a8df310d9) (w 0x6dc00587bb0aba 0x1bf437546d1864a 0x91426b83f9096e 0x2d0c43c8ac70b72)) (q (w 0xdec1c087970ab2 0x1294442855b070a 0x9c619438188d6 0x107c08486d103be) (w 0x184c15d847b116a 0x20441c285590c2a 0x1eec3eb898501d2 0x157c2f28263036e)))) (q (q (q (w 0x734005855d081a 0x1bf606387688dbb 0x22fc20f86d10701 0xa436e88810dfa) (w 0x2f9400587d7081a 0x73c3f84029839a 0x10342af85e504b6 0x73600580290aba)) (q (w 0x50c67c86fb0ded 0x20440848107004e 0x10e429084e0839f 0x2ec42ad81cd039e) (w 0x1fc45cc80cd083e 0x157420685e504b6 0x15642af8029036e 0x12b46cb41b78016))) (q (q (w 0x179412d87f1036e 0xa42ae840d0abe 0x18bc6cb41b78016 0x179412d87f1036e) (w 0x15742ad855f081a 0x207a005c0290016 0x1dba014c0f701e2 0x2c0c4bd41b7818e)) (q (w 0x376421d41cd816e 0x33ea0e7c40d1142 0x2a9441b43818742 0x37fc12488890e96) (w 0x17dc01a8873045a 0x208c49482dd032e 0x29d444787a10052 0xae201ac00b081a))))) (q (q (q (q (w 0x5bc059815711ca 0x380c41186c501ba 0x223c3d08417006a 0x2c206876f14ea) (w 0x224201ac1cd1606 0x2c01a81cd8be6 0x92623d8a14806b 0x1c9a01ac5ed0069)) (q (w 0x179c3f042b98be6 0x2c2f687dc89c3 0x5c44e74035806a 0xa5c14987dc8da3) (w 0x139a01ac00b006a 0x3a40a7898316fe 0x1bde0db8a748dbb 0x174a37dc4c70f95))) (q (q (w 0x24a430e824b0b4e 0x1bf60db841c8c3b 0x2a1237bc6f70edd 0x153c28547798b12) (w 0x11ac45f48238aea 0x1fdc52c876e9107 0x180245ac0350016 0x328a2a9c5530c96)) (q (w 0x273e318806d0b22 0x1e4a4efc1430625 0xfe287850b007e 0x9f23c9c58918e9) (w 0x15440ba89f7807e 0x22d645a841714d3 0x42a542cbe319d9 0x159c6804a9383be)))) (q (q (q (w 0x2bce0748bd6955f 0x1d640748c270ee5 0x2d2e2068a9e9687 0x17a43ea4b7f81d2) (w 0x1f345bfcb7f1763 0x2c3ee80350f8e 0x86c31848b5916a 0x30ce6478ca2984f)) (q (w 0x337e2e083c10b75 0x1dba676c00b036d 0x34064588cf98286 0xa643fb800b19da) (w 0x22d600588b5006a 0x33f41c3833d06dd 0x25ea676c40d01da 0x296467d4d0f916a))) (q (q (w 0x37ec25988e7064e 0x2c3ee84e108ae 0x1f1c0748d0f1142 0x1f3445a8035000a) (w 0x5dc19c4035916a 0x35360a187569a1f 0x377a6abc14b1899 0x22d44f58035116a)) (q (w 0xd645a840d1be2 0x1f2a30ec3ff0c39 0x29a225ec4bd098a 0x127c6d844c58532) (w 0xbbc35448b5892e 0x29a64cd8b988d53 0x8d43b54d598596 0x358e03281088ed7)))))) (q (q (q (q (q (w 0x1dba295c5870a55 0xc941004d7594d6 0x223c6ba80349afb 0x196c3804d758016) (w 0xbc4774701896e 0x107a6daccbb1b2f 0x176463a4dd999b6 0x377e5e787f89bbb)) (q (w 0x37c624284730cfd 0x1dba6fdc2d70edd 0x34e42b84a319462 0x37f64a1876e9a73) (w 0x1d2c701c14b1479 0x1f2c20284071112 0x13fc27c8751097e 0x101427f4751889e))) (q (q (w 0x103445486ba9c0b 0x382e2f68d748d77 0xd435dc2cb0d75 0xc144584e0b9c16) (w 0x17b43fc88a91892 0x35d401a80cd1c16 0x24ee49d88689aeb 0x32ee1a583471975)) (q (w 0x14aa705c18d1951 0x2fa43b7452b8676 0x12c43048a789c1b 0x96c5fd876e9c27) (w 0x44c340868c9c2b 0xaf40b4846d0227 0xc07580af058e 0x362c1378271083a)))) (q (q (q (w 0x3ae206894304b6 0x9bc13882c702d1 0x18d428f835c8d03 0x36d21aec9411262) (w 0x1bf4139825f090e 0x33440e82c917f6 0x107c1c0841c9263 0x1034498876e9b6b)) (q (w 0x224425884b3006a 0x2c6ba88670c7a 0x385e2068dd89263 0x3341378caf137d) (w 0x32be0a1810c937f 0xc5270bc0e31c2d 0x50c34a82731c02 0xe841c083870592))) (q (q (w 0x24c4000841f083a 0x224444484b30962 0x1034433863d0c92 0x33440e860f034a) (w 0x24c601a800b1aea 0x24c40a7889d0069 0x39c70b88369c03 0x24c425584a71c02)) (q (w 0xd4066800b103a 0x163c37c8c1c9263 0x107a60ec3810922 0x3340d2840d137e) (w 0x39c071881d006a 0x29e443949bf8016 0x1fdc4df85dd0bee 0x192444488a101d2))))) (q (q (q (q (w 0x35d4433863d1122 0x10346fe800b1262 0x1f2a498c00b006a 0x1f2a4dfc497093e) (w 0xb9c6dc43d587aa 0x380603489fc9b73 0x1d2a169c2d311dd 0x1d463a88e0302a6)) (q (w 0x222270cc02504e5 0x10d420b80a30ea2 0x2b8c3b788670592 0x3344988d75081a) (w 0x10346fe800b006a 0x17b43a8c0350016 0x191c6bb80349263 0x1d92571c7511aea))) (q (q (w 0xd412d8ae317ee 0x35d432389310fda 0x18e44f94ae38ea2 0x35d43a88035095a) (w 0x19143b6463995c6 0x37824f9cd750ea2 0x250c4f94bf7864a 0x250e01a8ae3081a)) (q (w 0x103420f870d1afd 0x38c07389431222 0x18e4066814f020e 0xd45e0803515c6) (w 0x250e0b18bf68c73 0x2a924f9c3eb19f5 0x33401a4ae3848a 0x33ee15a810697ef)))) (q (q (q (w 0x1fb420e846b0145 0x1d4420685ed0fea 0x1a026bfcbf71aea 0x2f3c6bf4dfd8bc2) (w 0x17b43f34d7f806a 0x31962ba8c649c37 0x18e420685ed0fea 0x2f946ba875117ee)) (q (w 0x170231ccd7f095a 0xb245224d7f8612 0x107419283810a1e 0x143f7854b083e) (w 0x12cc307840d1262 0x35d43a88bf70962 0x2f046ec4381806a 0xe045a580e301ce))) (q (q (w 0xd420684b30962 0x24c464f438197ee 0x1d442068381112a 0x152e2568a088703) (w 0x29ba1c0c6390702 0x386a31cc0e70696 0xd21c0c7510702 0x1fea1c0c381179e)) (q (w 0x28262f689318bce 0x9ba522c7510702 0x27bc3b948d391a6 0xd41c08a450bce) (w 0x208c3ce43818ea2 0x59c4574a4582be 0x22fe46988be915f 0x2aa2469c3e906e5))))))) (q (q (q (q (q (q (w 0x1482554c43d01be 0x39c70b4bf78bc2 0x336e18c8cda993f 0x22fa6bacc6b0f99) (w 0x363c3d748bf84b6 0x376654f883a9b1f 0x143a103c2070141 0x1ec20bec50902fa)) (q (w 0xc945234e17956e 0x14f43d44a4791ce 0x5d44114e1d8fb6 0x28ee51d88649c3f) (w 0x29c067804d11c5 0x107448788a109be 0x238e23e84ad081a 0x1fda710c0b713a1))) (q (q (w 0x28c43ee4e23933a 0x176453c4a3190ce 0x363e0738d8e9c4b 0x6c00880170eb9) (w 0x239c38686549c4f 0x38a607380e30e1b 0x22a64c9811f1151 0x264e3b78a2f10cd)) (q (w 0x872517c5f30fed 0x29da4a1c8e71286 0x220c5f74a77849a 0x38344484e2b92f6) (w 0x14ae0bf852a9c1b 0x18cc31782e914f9 0x374e17c8dd29c5b 0x142a717ce2b1461)))) (q (q (q (w 0x220c45b4e318a86 0x1f743b780d10c92 0x13d2441ce2b1c5e 0x19846f14e2b898e) (w 0x38ce4f7875e9c5f 0x1d7a71ac5331555 0x26dc18a8e378286 0x1ec444188350486)) (q (w 0x38e646e826c936f 0x42a71dc39f1599 0x12b40e74e3d80c6 0x26de4db87cc839f) (w 0x33a271fc14f1661 0x1d46574e4185ca 0x372c722c7731c87 0x391e4f787669b97))) (q (q (w 0x7ca6e5c5e71b95 0x372c3e2875513de 0x392671d81d69b97 0x143a725ce430ed9) (w 0x1d420f83251a6a 0x90c29f8545081a 0x12c46da4d359c96 0xb245304db58966)) (q (w 0x38c66d4e4d8ece 0x1d45a5836f01ce 0x225425984b10682 0x14fc1218ac71c9a) (w 0x372c69a840d1c96 0x392e31685be9a6b 0x2d2a69ac97b1a69 0x225425984b1193e))))) (q (q (q (q (w 0x1eec20685e90f72 0x371c6e58d350f5a 0x8d46f14b4b9a6a 0x1d46578756993f) (w 0x26dc4bd8b4b0f52 0x162c0ec49b79106 0x2d2e0b2826c83b3 0x34d64db889b0fb9)) (q (w 0x371e1218cf90629 0x26dc44187c11112 0x19c0d748839a6a 0x34d60b286aa80cf) (w 0x46201dc03b0765 0x192462d4119888e 0x2ff60a98bfc8767 0x209a62dc53d1ac9))) (q (q (w 0x14bc5554827863a 0x195618c86549557 0x3262675c53719d5 0xc6c3484c998636) (w 0x339e18d8ce68d23 0x32ea557c559155d 0x15346364cbb8636 0x7662ad81d898db)) (q (w 0x37424d2c18b1349 0x192430e4d65800e 0x13a61df84e88c3b 0x112a4fccb2113f1) (w 0x140c300444b904e 0x127430f844d0856 0x1243484dcb8c8e 0x336616b8cd88d23)))) (q (q (q (w 0x20ea646c5591919 0x295c3af4dd18bce 0x393e52c875e9c9b 0x1d5217cc2f90af9) (w 0x1f9a2bec8b10286 0x1eaa727c5ed1c9e 0x5844944e518afa 0x17b472187589ca7)) (q (w 0xd9c0d84e5598d6 0x143c2b281631b4e 0x90c29f83250a12 0x38ee71d85be9caf) (w 0x21c272cccdb083d 0x1d5272dc53f0a72 0x17b43d54e5d973a 0x29643aa4e5f9caa))) (q (q (w 0x29667278e551cbe 0x2bcc727c5e710d5 0x386c71987cc95e7 0x38ce5e787cc9c37) (w 0x386c72ac4170989 0x295c3ab4e1b94b2 0x28245798647117e 0x2bce0a58b68917f)) (q (w 0x32842988c6d0fe9 0xe0620b83810bda 0xe061c085ed0fe1 0x22fc1c08bcf16fd) (w 0x29642628a591c36 0x12fc37d4381882e 0x22fe1c08a308df7 0x2224051846b0df9)))))) (q (q (q (q (q (w 0x22fc2fb88730a62 0x21f44418751081a 0x385237ec381106e 0x1bf43fb48838702) (w 0x1bf61c087dd1106 0xe0443383811c19 0x22fe59887c09107 0x28c61c0883719f2)) (q (w 0x37dc051861d137d 0x1fdc37e8a310f42 0x326230ec8830702 0x16ea37ec58f0b12) (w 0x17dc439488383f2 0x21f445f87510a62 0x20dc30e88890fee 0x34041c08cf90702))) (q (q (w 0x1684494461d8702 0xce420286270b9a 0x150c718850902f6 0x18722d0c5750c92) (w 0x18760748381145e 0xe0430e8b0d0edd 0x18760d9859c8703 0x2d0a313c16704e1)) (q (w 0x5246124751818e 0x1d462f68750917f 0x395c67683eb10f5 0xe043a88dc2937f) (w 0x8dc6bc82da8ea3 0x53c69f830f045e 0x29660db83809463 0x1d463a88e0d10cd)))) (q (q (q (w 0x1d4a32ac39b0ca9 0x179c3a84b43818e 0x17b44c7475194b2 0x2dfe20084fa96d3) (w 0x14fc45084b1137d 0x1d9c2d085450eda 0x1da44dc8075153e 0x103420b80c701d2)) (q (w 0x32245a18281000a 0x1d441c08b691b8a 0x90c0d54751936e 0x1d462f38750936f) (w 0x26e63ea80d10ecd 0x18da3a8c75114b1 0x13c64c49bf8446 0x32c0748983051a))) (q (q (w 0xe025b4cacf081a 0xe063a88e5512f6 0x29623a8c0c70ecd 0x8d435643818702) (w 0x24a413d4a59847e 0x1edc29b885e9943 0x1d5429b876699db 0x1efa5f4cced17d2)) (q (w 0x2192680c52f0a6e 0x385a706c7b70a7a 0x266a5d6cab7175a 0x14ac31a499b860a) (w 0x3856256890f1a52 0x14b406882c9148d 0xbb470a4a478016 0xc941ee841a9c2b))))) (q (q (q (q (w 0x20b270bc5750a12 0x39563db8e1b8a82 0x11f472bc63b0ee5 0xc9472a841b1c2e) (w 0x2c296840d0a12 0x1d6272fc5750702 0x2c2968e1511c6 0x141c0840d0a26)) (q (w 0x238c2a087aa91c7 0x2c29685f71c2a 0x2c72a840d0702 0x2c5f48e5f0702) (w 0x2fb2471c3811cbe 0x385a102ce31040a 0x14b420688e30c92 0x2da2471c3810016))) (q (q (w 0x3a44228be98966 0x238c5d64bed97ca 0x1f4a471c3810016 0x293270bc7c71c2a) (w 0x14b42ba8509064a 0x385a526c3810016 0x17bc52687e10bee 0xe04005852d081a)) (q (w 0x28c24f83389c2f 0x38c428481771c2e 0xe04005852d082e 0x175a70bc57511c6) (w 0x395618a822d12fa 0x1c9a72fc5150875 0x14d43e64e6181ee 0x385c5268e638faa)))) (q (q (q (w 0x1952526c3810016 0x1b7408584e70092 0x2f40a780e91306 0x103420e841b005a) (w 0x1b765f48be48cab 0x11e40868691121d 0x239c08384e301c6 0x1a46256840d029e)) (q (w 0x29365268e1f11c5 0x274a5f4c5ef0f4d 0x3aa70bcc1d0962 0x38a2075c40d183e) (w 0xc644368845029e 0x239c206841d0742 0x21e4132893c9c53 0xadc714852f112e))) (q (q (w 0x293400585f708da 0x239c206841d0742 0x14bc6fc42658702 0x2934005826510ca) (w 0x1f52132c97b0702 0x26e2714c7db0a5e 0x14bc43249b98a5e 0x14ec3f34e6590be)) (q (w 0x293410e8e678fea 0xc944718de102c6 0x1d5c1c0800b11ce 0x994206841d08fa) (w 0x2c5268e669cd3 0xaf46664e6b8702 0xcc45ac4e6d838e 0x1c2e385837908da))))))))) (q (q (q (q (q (q (q (q (w 0x2f7c51d853b1cda 0x307c6e086d50dca 0x34c7358e1504b6 0x14b4206860f0182) (w 0x1447181a50016 0x144c1c08a4d04ca 0x14ec3e64a3b9cd2 0x2c5268e158fb6)) (q (w 0x28ec3b24e698702 0x28ee1c08e69148e 0x9b2734c1630a1d 0x31846f1841b128a) (w 0x14b42068897171a 0x34c330825b0016 0xd724a2c0eb0182 0x2f7c38582ed095a))) (q (q (w 0x1b5434c89450dca 0x34c6e08e6d0cb2 0x35b460f80eb0182 0x2264732840d04b6) (w 0x1451d82b71c52 0xe04005860f04ca 0x3ae52688e3034a 0x50c1828db513a5)) (q (w 0x362c38682d3111a 0x211407380e30be6 0xe845e084d50c1e 0x21e4473840d083a) (w 0x38a415b80eb149a 0xe040058a4d0bee 0xc141638e1684cb 0x1c3416988770286)))) (q (q (q (w 0x39c07185f31b16 0xadc26a860f108a 0x10741d08bc1149a 0x14bc43688e7081a) (w 0x3ac13283810016 0x2c52685f71c52 0x26e43b642658702 0x17dc714826501a2)) (q (w 0x99652683810016 0x13404886db069d 0x12c4450843b13a6 0x235c3fd8c1d06fe) (w 0x9cc13882bb058e 0xe846f0853b02c6 0xc943fa87f108d6 0x183c4738943083a))) (q (q (w 0x2934471800b081a 0x144c00280eb09aa 0x25ec1c08265148e 0xb4e3eb868a81d7) (w 0x1f821aec2ed0db9 0xb4c1ae837f8bde 0x3ac3ed87c70a76 0x14526800b0a26)) (q (w 0x36e2075c38104ca 0xe8456783310da6 0x10746c5802f058e 0x307c473821d133a) (w 0xb4e206825b1ada 0xb4a1aec0df1791 0xadc7148899019a 0x14526800b01d6))))) (q (q (q (q (w 0x37ca075c38104ca 0x99647180eb1a6e 0x10344e881750a1d 0x2c07588e30a5a) (w 0x29344e042d38702 0xbb46c98dc48dbb 0x31c4c183c316d2 0x34c4289840d17ca)) (q (w 0x238c07586dd0a76 0x3ae1c0800b04ca 0x99652689c105a5 0xb4c132852f0ea1) (w 0x3ae1c080eb0016 0x99641a852f105d 0xc4a169c25f04e1 0x38c08343818122))) (q (q (w 0x1c2e07381068dbb 0x1b7c61084590875 0x39c21e470d8db6 0x1b7c38684590ea3) (w 0x2cc2471c3e5108b 0x2cc441b494394be 0x13de20084f6928b 0x26e624c84a11b39)) (q (w 0x243a4e0c5f31119 0xd843ff89d18826 0x13924e9c06d07c2 0xf1464c4a3b98ae) (w 0x29361178b50948f 0x2da61878c9f0625 0xbbc6d24bdf8122 0x30760b38d3297cb)))) (q (q (q (w 0x4f260fc5f70569 0x327e2638c218116 0x1442698cb311059 0x792699c57f066a) (w 0xf7427142238446 0x1ffa69bc14f07bb 0x12740514d8b87c2 0x126425085609b6b)) (q (w 0x4341168b889b83 0x8fc0484b89862a 0x385e0bb8a0e9bc3 0xafc16686890625) (w 0xafc16686aa8d13 0xc3c6f083149c53 0x37840e28de29bc3 0x1b43308bdf97be))) (q (q (w 0x1fc400282b5021a 0x17bc3fd80e701c6 0x28c3f387f519f6 0x1f1c07587e9093a) (w 0x2f7c1f2870c99f7 0x274c3f34e65895a 0x1425684e5193a 0x39ae0a7810d0fe2)) (q (w 0x39ac737c5ef0ff5 0x33ee2fb8cfb0fda 0x31da735c25d04dd 0xd0c1468acf139e) (w 0x22e414080051a56 0x342c69549cf81d2 0x256c0748c970b0e 0x1f6c2a4895b81d2)))))) (q (q (q (q (q (w 0x144c5e782ed139e 0xc144ce49cf834a 0x3a412d8289020e 0x273c738c37f1a17) (w 0x273c7198e70939f 0x35b435149cf99f6 0x6446518699082a 0x940ef81f1054a)) (q (w 0xa2c63b899d042e 0x1412d821d1892 0x1e1a719c0e90502 0x25ac5e3852b8a56) (w 0x8740d38e329ce3 0x1ea20d3c0e904b6 0x273c63b81a71aea 0x2f620d3ccfb0a26))) (q (q (w 0x7a418a49cf8802 0x39c267dc2c704e6 0x1d626bac4ad01d2 0x14ec2dc4e718bee) (w 0x69c0628e709ce7 0x2ffe0a98bfe9ce3 0xe5c00b801b0641 0x2f7a73ac337066a)) (q (w 0x53c64e8b2111c6 0x138c27283f1095a 0x242a471c14f095a 0x3143b74e778202) (w 0x32660248c989cf3 0x17447482ef1959 0x12b41f087ff0826 0x39c42fb87c6995b)))) (q (q (q (w 0x39ee1cd836e9ce3 0x1e1c03a8063148d 0x38f2523c10b0882 0x39c5be4e3d81ce) (w 0x39f648887cc96fb 0x39fe176854712b5 0x2b3c6b581850cf1 0x38741218935051a)) (q (w 0x3ac3ed8e7f0f52 0xbb4140800501d2 0x24d42a1895a926b 0x69c5e787dd05da) (w 0x9540d849359ce2 0x24d62f4893484ab 0x2c846a98cad09c9 0xb341c04acf895a))) (q (q (w 0x2d3a1c0cde10486 0xc541878e1d85d2 0x39fe2f987a69ce3 0xdba740c5ef0ee5) (w 0x24d47404817902e 0x29520d3c1a7018a 0x77c6514a55843e 0x3a0e085828b05d6)) (q (w 0x10f421f84ab1931 0x1eac0ef86689933 0xef458f4e85800a 0x69c49a837e9d0f) (w 0x12642508db0926b 0x3a2e0fa8acc9d13 0x12c4746c4130879 0x16fc2b58d249d1f))))) (q (q (q (q (w 0x1b8c6a883eb0b82 0x344e20a8d129a4b 0x327427286c11635 0x90c12287369637) (w 0x388e1648e229d23 0x22c25a4c6ad1691 0x3a45ea4e93818a 0x15d42a182049d2b)) (q (w 0x3a5e29a883a840b 0x363a74cc5df0875 0x363e0628107018a 0x20da74dc5ef10e5) (w 0x10c274ec74b00e6 0xbfc1064e9f81b6 0x2fbc2128508841b 0x390442f4ea18aea))) (q (q (w 0x3a962698dce9d47 0x9042e984030e8d 0x128465c4ea7845a 0x5046264ea98932) (w 0x3aae34d871e989b 0x21c2756c49d116d 0xd045084eaf9a0a 0xadc1324eb1830e)) (q (w 0x29bc1728df484cb 0x3ace0748df59a56 0x38aa75ac34110bd 0x12743114e2b87fe) (w 0x20d4299882e9d6f 0x14c43dc4e5b9cb6 0x3ae672d87bf0f62 0x3aca75dc5f30fd1)))) (q (q (q (w 0x3ace074895f92be 0x3af60e9824d0065 0x32f275fc1450ecd 0x12042734ec19c52) (w 0xc4a762c3e91d87 0x3b0676082eb045e 0x21fe36086df10fd 0x104c304889513f1)) (q (w 0x34361748d0c9d8f 0xe1c58380690cc9 0x31408686dd0e16 0x12b42728c9d0d82) (w 0x3b260a287528e17 0xbe66088ea505f1 0x2c1c33f82cd172d 0x32743608c571d97))) (q (q (w 0x3b362568b2509ca 0x1ac656f86dd0d61 0xca523c0e7148d 0x26a2767c0a10416) (w 0x8b42e949a98682 0x3b46272831507be 0x1d540a48a0d1821 0x36f2506c7c51372)) (q (w 0x389c1a085f31502 0x1dca540cae11b7e 0x168c44288251b1e 0xf7c2e985871502) (w 0xc54273822d045e 0x39046084a818576 0x1dcc6e0876719ba 0xf7c29685d69b7b))))))) (q (q (q (q (q (q (w 0xc542738a81045a 0x8145068dbd0292 0x128424c85750576 0x188445b846b04ce) (w 0x22dc235894f0aea 0x8b417281dc941b 0x36c42d18315061e 0x77615d85750fc2)) (q (w 0x169418786c91da1 0x15d457083971252 0x1e9c49446c98576 0x174a2d1c5a70b46) (w 0x168c18a822d12fa 0x11ac2ba81dd0d92 0x283415d84a10932 0xbe46e041dd916e))) (q (q (w 0x5243b987570ea6 0x168c0ee8a9a8b47 0x3b3a0eeca0d116e 0x24a40478403049a) (w 0x1d5c3a98dc10e66 0x285409f814902a2 0x77454d84a108d6 0xbe20eec8b7141a)) (q (w 0x3a8c60842f98f22 0x1fb417c87d3040a 0x361c3108ea90be6 0x7743db85750b5a) (w 0x168e12681e485f3 0x21844048a4d1b1d 0x1f4c0a187650576 0x3af2364c7650f6e)))) (q (q (q (w 0x4fc0a387470806 0x169c753808f062a 0x3aa43b286c91252 0x15d415d88b70942) (w 0xbe443587b70f22 0x1f9a047ca9b03ba 0xb9c3d5414781d2 0x8fc1f685f30cfe)) (q (w 0x1eb43dd87bf0f8a 0x17436f41dd8426 0xbe618a8de10b66 0x138c364c46b0c45) (w 0x283610f85ba92fb 0x1b7a540cacd0cfe 0xe0664e83810d82 0x1c3416d869f15ad))) (q (q (w 0x1f6a386c04d1cca 0x176c5544ad79cfa 0x176c44a4aa994f2 0x2db43bd4d8794f2) (w 0x363e0a4876c96db 0x3a45e381a90629 0x22346c787bf1b06 0x3aba0d4c08f0576)) (q (w 0x330a6dec7db126a 0x18dc43885871a02 0x36f449482ff0bde 0x12944e087f501d2) (w 0x1efc3ce888d0352 0x3b1c1fd41a9811e 0x24462b86ef0dbe 0x90418784e5193a))))) (q (q (q (q (w 0xbfe2568315046e 0x32743608c570dbd 0xc3c11b809109ca 0xbfa6dfc4ad062a) (w 0x1efc43c88190576 0x6a604781a91b1e 0xbac173823f171d 0x1ee418a80c90176)) (q (w 0x24d4083825b1892 0x3a43dd87ad0f52 0xb9c761867e85ff 0xc54187823f03ba) (w 0xbfc4948755041e 0x12ac25385f30f56 0x1ddc3dd87c51402 0x6a415d808f0f5a))) (q (q (w 0x17f41748cb083bb 0xc3c31c8235047e 0x238c18a8d010b12 0x1eec3d687a905fe) (w 0x230a17fc94b095a 0x2c9427286c1047e 0x24a43aa820f062a 0x1eec0ee84ad05fe)) (q (w 0x23c4a587ad0eee 0x16fa0d4c1a90576 0x7762c48aab19fe 0x9ea0d4c14f0351) (w 0xa7c6de8c29016e 0x1efc2fd89c10fea 0x21fc3b642ff8eda 0x327459288791032)))) (q (q (q (w 0x1efc25684e518ae 0x363c04781a905fe 0x8944df42ff811e 0x2e4742425784ae) (w 0x3a4614810b0186 0x139c2f983f10f56 0xfdc23587550292 0x138a43fc7c50c46)) (q (w 0x159423585bb0f1a 0x2a023c6c6210c46 0x139c25584a707da 0xb34311846b09c6) (w 0x20941528c5b0c1e 0xc4c172878d1296 0xb943c687730486 0xca3c6c2430626))) (q (q (w 0x160412b8da707be 0x22c31084d30aca 0x12846e087330ee6 0x4fc0a481510c46) (w 0x6a4047887f0f1a 0xce0478bad05fe 0x1d5212bc4ad12f9 0x10ea12bc2570292)) (q (w 0x2aac209843d0e1a 0xf9446c8381194e 0x327427282ed08d6 0x2934488831309c6) (w 0x90c075860f1296 0x14f45908b25047a 0xcc12b814f095a 0x298a019c1a905fe)))))) (q (q (q (q (q (w 0x2c9c55541a98486 0x23c0d4886484af 0xcc3b280330f6e 0xbfe1728c0e8353) (w 0xb242dd830d0b0e 0x219470687b70486 0x3aa43108565011e 0x6a443586230eca)) (q (w 0xbfc18643818066 0x1a3c012816c85ff 0x61c67586a70356 0x17bc42f45818b1a) (w 0xbfc16682bf0b02 0x16ec2c385f30fda 0x1edc1c0824310c2 0x159404788651c1a))) (q (q (w 0x188c3b28ea90c42 0xbfe01981a910d6 0x1ac40038001148d 0x16ec5558e290c5a) (w 0x50c1898a4d062a 0x90c43088090aca 0xbfc0d48e0d0c42 0xcc3db808f10ca)) (q (w 0x36e2003c0330eca 0xce18a830f047e 0x52418a886f1a7d 0x274c56187fe811f) (w 0xbbc57e8d3e8353 0x139462b81a91d9a 0x289c0d4c6c1193a 0x10d42d6863b0f8a)))) (q (q (q (w 0xbfe0a487bb0f5a 0xaec7148a550c49 0xe060a483151a7e 0x30c08680210259) (w 0x1b7c1f688da825b 0x52418a83810576 0x4cc09680808b03 0xfb47614081855e)) (q (w 0x22547008b1c8267 0x378c4fc86ef0cc2 0xbbc304814f058e 0x104c21e80e311d2) (w 0x124e65284928c43 0x2b0a358c06b16ed 0x1ac4fe470d80d6 0x1e3659088848e67))) (q (q (w 0x3af2437cc5b10f1 0x1b045ab487f8112 0x36fc51d82cd149a 0x3b2a461c149095a) (w 0x90418982e905de 0x12b436084e5160e 0x12b451d497d829e 0x35ac11b89f8937f)) (q (w 0x26fc5988cad112a 0x10f4071814f09ca 0x8dc18a49c1895a 0x52464e4a01859a) (w 0x11c42c04a47895a 0x87c2cc4a5588d6 0x176c4528a638c5e 0xdac0378332914b))))) (q (q (q (q (w 0x2b32037c3f112c6 0xd046d7859d038a 0x1af4365871d00de 0xfc4649855b0d72) (w 0x12b43b9406f980a 0x177c6ea844092c7 0x138a561c8950682 0x283258ec4a708e2)) (q (w 0xafc3568a0d959a 0x2afc1f28313059a 0x327427282431296 0x230c31d883a964f) (w 0x183c64e8b27106a 0x38a2461c831163a 0x1ffa506c2cd141a 0x1efc43c83e10e1a))) (q (q (w 0x230a5abcc45106a 0x1e3417f870d1b16 0x139458e8b570c76 0x13540038c45193a) (w 0xe1c5bb810a9187 0x2d5e76280750e1a 0xbfc41d8825110a 0x12ac2568b1d0c76)) (q (w 0x1efc43c8b56981f 0x2c7460788351032 0x135400388c30956 0x11040248b1e9187) (w 0x4b45bb8b0d0216 0x38a433f8955055e 0x1b7c1c08235047e 0x2c7430787bb157e)))) (q (q (q (w 0x138c2358c450266 0x2c9a096c4e507ca 0x183c622812d10de 0x1eaa096c5ad163a) (w 0x8d42f98e290066 0x1eec36f84e714aa 0x25521c0c1330f5a 0x8fc714867f0102)) (q (w 0x1ae433986df046a 0x283469f40818266 0xe0426b8081062a 0x183c3d687bb0dbe) (w 0x2a02040c3f70266 0xc4c16682bf0ffa 0x21bc121894b00de 0x18a409684ab0102))) (q (q (w 0x230c2d681330ca2 0x17ec075860f163a 0x20ea037c4d5000e 0x183c2498a3b07c2) (w 0x311464e84e501d6 0x27043b940818f1a 0x1d7c3c68c45193a 0x138c040841308b6)) (q (w 0x1c3aa876d0c76 0x1d52040c06f09aa 0x35ac018412d80de 0xcbc0fb81f100d6) (w 0x1b0c36686a30cb2 0x87c07180e905ea 0x10ec2b2804d0b76 0xa942098625087a)))))))) (q (q (q (q (q (q (q (w 0x252c1898ca70576 0x18a4096824318b6 0x16b448883e50ca2 0x3274622846b0102) (w 0x3ac30784e309ca 0x1bc26a80070bf6 0x1db42568e568063 0x16ec0c38c868103)) (q (w 0x1b1c39182f50356 0x1b7c0e281f103f2 0xfb41528a81157e 0xc4c15d88db0eb6) (w 0x2041218c5b1296 0x12b425584a7025a 0x1c307806f0062 0x1d52018c14f09aa))) (q (q (w 0x1be26a800705fe 0x20ec52389bf12f9 0x15043fe875f1062 0x16b4018806f029e) (w 0x2eb426a80070c76 0x11c455f40078062 0x2592018c4e509c6 0x2b0c20986990de6)) (q (w 0x3524371406f912a 0x2b0c2ed84130d36 0x38a2040cb21112a 0x4b636f80330d0a) (w 0x2bfa17acb030fcd 0xca17fc5590ab6 0xaec72a432f9c52 0x18ec1c0ca9b08d6)))) (q (q (q (w 0x18da26bc5750e7a 0x9c199420d841a 0x135a339c37106d6 0x1b3c66a46c38a9e) (w 0x1b361b583a10ce6 0x1b0c00346f389ce 0x25f6099812c9187 0x3aca4e0c02b02d1)) (q (w 0xe942494a0d8682 0x2ec3324a3b8b72 0xd842204a478192 0x3b1466a8a5589ca) (w 0xef42388b1e9503 0x13942718c9d0882 0x33541f78ec288e3 0x19ac540807708e2))) (q (q (w 0x8c05c865b0cb2 0x1af401688d288e3 0x644036869918ee 0x141a0833d1946) (w 0x1bca335c04f0502 0x234e1a08281000a 0x138c21e841312c9 0xfc4469496589ca)) (q (w 0xd04537855b0b36 0x10dc42a48d38956 0x19a41fb859b14de 0x12ac253860d11a6) (w 0x198438e86f112ca 0x77c65186590cae 0x32405d82eb05ce 0x2f5c624810b0516))))) (q (q (q (q (w 0x694075860f01d2 0xa043148005000e 0x18360a78e9504b6 0x19a409580970629) (w 0x13942718a550cf2 0x8c14080051a26 0x11c436188788257 0x42c00381a50c1e)) (q (w 0x1d5c6e083ca8d87 0xb943b6863b1822 0x14361867915a2 0x2f5c08581df0046) (w 0x1c140860d01d2 0xfc457543cb81d6 0x8c05c84710cd2 0x215628f8d928d87))) (q (q (w 0x3152469ca3b09cd 0x1da442a88d307e2 0x19e420a8c83087e 0x129c1e583f70d86) (w 0x77c011812b0956 0x183c0748bd70216 0x1400381a501d6 0x4ae0a7860d0502)) (q (w 0x138c64e84131d0d 0x1e34220843d09ca 0x221423887728797 0x77c01183cb095a) (w 0x183c07481070216 0xa040028007034a 0x3aac0c843cb8256 0x1e1c1e2851f114a)))) (q (q (q (w 0x10f400381a51366 0x18360748441009e 0x6441a786db0d3d 0x18343b98bb314f2) (w 0x13c2ed84130cd6 0x344c220843d042e 0x69460c878d178e 0x514074812b000e)) (q (w 0xf2c0a289630796 0xd04379412b8256 0x10dc29043cb87e2 0x85c189460d8bbe) (w 0x19a2335c18f046a 0x42c20a86c38192 0xd2c622843d020e 0x32458f46f38882))) (q (q (w 0x311421e81070826 0x1ba42acc9d09c6 0x2152037c895118a 0x42c22083e70092) (w 0x32ea379c4e50de6 0x2c740868b0700d2 0x329a42ac347018a 0x177c20988c51632)) (q (w 0x17cc09587e6914b 0x4ac27284e300de 0x183c0758007034a 0x11c420a8678918b) (w 0x10f422080230092 0x11c6622810b020e 0x11ac462873d15ad 0x153c5fc48c589c6)))))) (q (q (q (q (q (w 0x18842c38315045a 0x39c1ef883b00ba 0x1bcc0718855194e 0x32743c68c45034a) (w 0x183c075834709ca 0x694095806f09c6 0x3ac27184e5000e 0x38c42a876d0c1e)) (q (w 0x138c037878d0de6 0x327400381a50256 0x183c0758c4509ca 0x9bc36388dc80df) (w 0xc42d9823512aa 0x139448f82c9018a 0x116c53c87728c43 0x10ec0378621194e))) (q (q (w 0x3ac30788a5112e 0x138c2728c9d188a 0x2bf4047406f8f1a 0x311458e8ecd0dbe) (w 0x1d5c047c9bf193a 0x6946228c9d0102 0x1944181825688b7 0x116c2d682f9174a)) (q (w 0x1e3403787e1137e 0x1c26a85fb118a 0x32742728c450256 0x1d9a037c4e308d6) (w 0x311439e88710c42 0x1f5443684e308d6 0x2b3a22dc93500de 0x274c08689fd0176)))) (q (q (q (w 0x188664e84e5188a 0x23a402e82ef0b31 0x21143858723194e 0x21dc4df88e30c42) (w 0x1bc43687d508b6 0x311427284e3193a 0x1be49a80eb0c1e 0x2ddc012873f1ba9)) (q (w 0x116e083810d0872 0xe1c249869b018a 0x166625384ab19aa 0x12ac27388d30266) (w 0x1a8422d4621894e 0x32405d8aa688b7 0x2afc310445b88b6 0x1886306845b094e))) (q (q (w 0x1664240873d0ed9 0x694075860f08d6 0x1bce037812b000e 0x39c04b80250971) (w 0x33ec10982ad04be 0x9cc1378107021a 0x247c16480c512aa 0x18343c085248973)) (q (w 0x1c7422d85df086e 0x337222dc6bd070e 0x12e403784ad0256 0x1c0d286f309ce) (w 0x1cfe2f987f08de7 0x1cfc37985f30009 0x12043b946f38256 0x1bc25684e70e7f))))) (q (q (q (q (w 0x1e0425c87728f03 0x1bcc442882508b6 0x12b40958007034a 0x116e03784a70956) (w 0x139c2cc84811b19 0x1c0d2812b00de 0xc5225cc60f01d6 0xfb42d986df1bc6)) (q (w 0x18842c684b907db 0x1c0d280eb0c1e 0x1bc25384ab0256 0x1b0c08344b988b6) (w 0x10e41a5825f0216 0x18342908c751ada 0xfdc25c855b0aba 0x116c0378007034a))) (q (q (w 0x139c39f859887ef 0x3ac0d288850c1e 0x18842c683ed095a 0x3ac30783f7110a) (w 0x12b40958007034a 0x116c03784a70956 0xfde564800487db 0x4ac1fb83ed1a45)) (q (w 0x21da1f6c06f095a 0x12b41f687ef0be6 0x1be095893500de 0x25dc09588c31b05) (w 0x116e2f983ed8256 0x1fec040808f0eb1 0x116c3c68c9d0256 0xa42040c007034a)))) (q (q (q (w 0x255417288e51ca6 0x37dc047c2930576 0xc0c2c08ca68973 0x162417c8ba500ba) (w 0x12e43fd8081137e 0x3274238846b01be 0x116c3c684e509c6 0x1c0d280eb0c1e)) (q (w 0x20603782670256 0xfc41a086cd1035 0x1fc446187f50fce 0x17cc095808101d6) (w 0x16060788e6088b7 0x12e22ccc1571bd9 0x116c3fd80d90b02 0x4ac0038081095a))) (q (q (w 0x8f41fb408180de 0x6a43ac40818102 0x4ac1f687fb0fe2 0x1d643b58e2887ef) (w 0xbe442282bb11b2 0x327423583f707e2 0x1fec4df84e509c6 0x4ac3f8808107da)) (q (w 0x20473787ee85f3 0x4ae09582f9095a 0x17dc3b381a910ed 0x188a0d4c5f30f1a) (w 0x1e3423880df011e 0x6a42d685f30ca2 0x3ac30784e308d6 0x99c0d284d50bf6))))))) (q (q (q (w 0x1c037812b0102 0x12b42f9819280df 0x1be040812b00de 0x1bc047cadb0009) (w 0x1cf2037c14f0102 0x20ea040c5750702 0x1454487412b9236 0x1c2c249841300ba)) (q (w 0x12b44df894f193a 0x183c09587f10ff6 0x14d42d6800501d6 0x1f82095c8c300de) (w 0x230c09587c71236 0x32405d8e828257 0x3a412d8e33117a 0x64e00287ef0faa))) (w 0x1fd40748bd50ed9 0x64c297812b0fb6 0x1bc00381a5126a 0x257)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,9335011860384760733783),(5,66527433515093),(8,119860593524869),(9,4161241117),(11,119860593524871),(13,119860593524883),(14,80273342496796),(15,1842045369547112454),(20,1116993323036344440),(24,1010193228122421062063626649629),(25,14905478176593353826336),(26,6235476935654773530676),(28,66800826099900788803485832),(29,13221855373),(30,2150098844208105591415719610859524),(31,127557577244821),(42,999917878961578119),(44,126457663250575),(45,999917878961823879),(46,69826371084375),(47,7305658333200229924999),(51,3837251556495415623687),(55,9335011834545096630359),(56,9664012297),(63,1040433780048076967),(64,77380661434357071498453024),(67,8389115933),(70,53330475188253),(71,835651),(72,1819524075560099884),(73,77380661380308926557970608),(76,4685981958661636407358),(78,1139543212715417820),(81,139104395993308),(84,468426593351049284),(86,887266307572621385),(88,7933059317931674083356),(90,102814404739219),(108,959367338091946117),(117,16979255381),(118,391858252457369607),(135,436895898468458528),(137,1319604172735348763),(140,1139534415213011077),(142,8191336241416805433486),(143,1315084628981489668),(147,8523726907),(149,626462041893722455392677191712),(150,2292174755704676234238832385720349),(153,508960089374457885),(156,563017029805056045),(163,100061397188631),(170,572025879736934462),(171,105015642783906),(172,563017029469773901),(173,4169428084752130842665),(174,139103791653037),(180,1315075283132653572),(181,1315079681179164676),(182,1315079681447600132),(190,9335097444174803566724),(199,10846928735012546469894),(200,10847144907794660253702),(202,10847144912193109417990),(205,4501446951832817950759),(208,1035923583082487942),(209,1035927981531652230),(211,1139537711398051893),(217,1652879341253935148),(218,4501446958981254275122),(219,136347495604245),(220,70124929224335269256724533),(228,88255421988844984502124548),(230,136351723798648),(231,4685950429614880497685),(232,38085074311363111413989420),(235,508967238012370985),(236,279808000370424893023302664236),(238,7383111569980351549989905383161900),(239,47832446869511),(241,262474118076930293647676858374),(242,102266259734690),(249,140199007273000),(256,127556503502957),(258,9335137995813507465384),(259,62870636653088118829883534),(260,1135039063063625924),(262,77380661434355421560930466),(268,30239925592079),(270,30240126828564),(273,860289795288826018),(275,8191183131675536392342),(286,69825498636355),(292,4686035998007800537120),(298,31434026881047496004640776),(299,633901772789344742156568158256),(300,69827377856572),(306,131956831363177),(321,16912310364),(333,101717040758837),(346,12214255649),(347,1080990362527146057),(348,824239005151297662),(361,29139474219027),(365,307041168527758110209454997532),(368,130304812941467),(378,815244451219308598),(379,1143983581094977621),(383,131948576833616),(384,4612235519711716900941),(389,100617394569268),(392,18610672720312785016853357643666948105),(395,80273342496835),(400,887298196832829572),(401,896305396087570564),(406,490925348289396781),(407,122105677222650005162295325),(408,1459208065542299652),(409,1459212463857246212),(412,116561924366468),(422,12027664488512367419398),(423,12027736546106405347334),(424,807168341448901064183173947460),(427,14647043593585756921865),(428,3837341644433029382212),(430,83021651173429),(442,12839492374438441771036),(443,68010194893611054185111712),(447,127005673635892),(451,15053020595190753755202),(453,923326993851793540),(455,38387564205356126590017591),(456,932334193106534532),(458,986377388634980484),(459,119860593524899),(470,15570968781),(473,9335137996365679403184),(474,9445881507354093682848),(475,11006746693),(483,38387453479846891496267846),(485,153825244228833979368584209317965569998880),(486,140754468700221),(487,572019280922140745),(490,9150661540731674001528),(494,9445872508942676639776),(505,436900845800652817),(506,508967238012313617),(528,1135039063399170237),(531,1153061708313141311),(537,1319612968828518444),(545,68723033915428),(549,20771337580030681127413450389388836868),(558,455617248347862556790955499559),(562,572019282063188035),(563,32988570296337),(585,2515281262251981731506388558430236),(606,9408956494009484279928),(610,136903426220201),(614,9445872497403442348194),(616,57179504140296),(619,9408979020804317257760),(620,418881500093194260),(624,136901278285876),(628,572019280922157135),(630,69823015346224),(631,572019281995743291),(632,8302025743299115614368),(633,12684083232),(635,68010268698602297288294545),(640,26106183779),(652,14905541237437054664757),(653,3579082728200118837280),(660,9445881507353825247377),(661,574473998380395573308752715798),(677,572019281593294921),(681,9187564039927108141225),(683,8456306742),(688,119860593524764),(689,554003234286264358),(695,1639378441600868428),(696,1639371844329504812),(697,1639378441399271468),(702,756652569845366804),(704,1144014920800567422),(706,1135039063399170220),(716,6789226072426266509447),(717,13503584177088541343790),(718,13503584176538181550126),(720,76473450461724046513316002),(721,8892168410377017901201),(724,1080995317645164718),(725,1144045712428351662),(734,34156139369251540314693640),(738,1148541614803345562),(741,4169428084752600719433),(766,4685981958661636603942),(767,4685941425713019543593),(774,4058752127208572772435),(782,311994441502579288907440308268),(787,238718270792957957),(796,495453140528324615),(800,1139543211977179324),(810,436899747228983351),(811,1751936540138848260),(812,1769950938648330244),(813,1787965337157812228),(814,6509723656),(815,1751958533056086060),(816,1823994134176776196),(817,3318039),(818,1842008532686258180),(819,81919790981188),(820,178283314408939000453610389508),(821,88860216949052275427639302),(822,563003284902903825),(823,4169432579004298559535),(824,3350793),(825,97926828689898649003040838),(827,3252501),(828,207993875794555023565875363844),(829,3252503),(830,25994340335139282386731012),(831,262470492037476332793191841836),(832,10773137257317103992836),(833,2875675),(834,62126098341920),(836,122105677222653854459625501),(837,3911101603527679991828),(839,3252517),(840,572010484829167636),(842,3350821),(843,3186983),(845,3252519),(846,3285287),(848,3350823),(849,1769972931565568044),(850,906210496653181138926179958844),(851,1783483730447679532),(852,69827176136751),(853,1819512527466643500),(854,1842030525603495980),(856,15089828501748629823497),(857,33539064520742),(859,3350833),(860,14352044320389790793794),(861,819723857497333813),(862,14499618272979467206722),(863,14794766178158820032578),(864,572010485097168925),(866,846777347407683748),(867,3350847),(868,140754468438109),(871,3252549),(872,139103791587497),(873,3318085),(876,3252551),(877,3318087),(878,47830903455763),(879,14942340130748496445506),(880,32040297801484556246286402),(881,14610298737421724516418),(882,27381252195),(883,27112816739),(884,12281626691),(887,3318097),(891,1116961435118379090),(892,3318109),(893,1117016417612955768),(894,314470926228392185669124931588),(896,2555821323262962247527900939075588),(898,3318111),(899,80273342496875),(902,22542136090629),(903,756685010740740136),(904,729663412976517192),(906,954843394345042004),(912,1134987379439861884),(915,1143994578694602878),(916,1080944183911415920),(917,963850593599782998),(918,819735405523927094),(919,1035908187637710950),(920,1008886589873487968),(921,29139809861637),(922,657604719426961424),(926,140204713058524),(932,468430991934283783),(936,51682885648391),(942,80273342496840),(949,572019282331631663),(954,4021858626415561875526),(956,4686026999605779816518),(958,468430992672546863),(962,810728206269186100),(963,572017632124526614),(966,17046528094),(969,38387564205356127328329801),(972,563000534513369133),(973,121504558719036),(975,572025879535558743),(978,860257356205662311),(983,2150098844208105591415721020260358),(990,68726725271643),(997,1117012568181407864),(1004,563017030140862524),(1009,1139534415280120004),(1010,1035926876180766772),(1017,4169432579004164341805),(1023,2150168177918503742550628840783876),(1025,8855473082259450224692),(1027,53332018634781),(1029,9194176532),(1031,12080619581),(1033,119989023840511190087385094),(1034,77380144799411771899838671),(1035,66498779058369929232826376),(1037,62128917282889),(1039,1116972980930379896),(1041,139104395534500),(1043,32039670540121858879045636),(1049,47831507435527),(1073,508963938873499696),(1079,131949516382249),(1085,468418346611146793),(1087,8892267504412428337297),(1089,4169459613796068098093),(1091,468412297619251205),(1098,463922444504809545),(1100,8855473083358559150134),(1101,136347495407669),(1102,46732801212438),(1103,69827377741886),(1104,51682885672982),(1105,563009333223923780),(1107,46733271195701),(1108,10773281375254831497220),(1109,3837386676579804168214),(1110,463922444504735766),(1111,21103644531929143198848045331077283846),(1112,47832447057940),(1113,572024230469492798),(1114,9335065932723052249140),(1115,140754468872412),(1116,67624126308374),(1117,51682885394454),(1118,34088551882774),(1119,572010483016982557),(1120,32988906012701),(1123,1067452076055724084),(1124,12950091770787864870978),(1125,1148557009039925468),(1126,118209580613684),(1127,4464621033075656753200),(1128,572010484829167671),(1129,11327897831160070422053914632159843276525064683548),(1130,1008906931979452512),(1131,1148557008301686972),(1133,626454483561356895021456293920),(1135,16711139414),(1136,1153060609002799292),(1138,7010591510958125162646),(1139,47834460618772),(1140,69825498669118),(1141,9335137999664684212432),(1142,77380587521269540660576461),(1143,382843355748802580),(1144,1148557008301629628),(1145,37782510801541033137176588),(1146,572025878662783005),(1147,62126568054816),(1148,572019278774345760),(1149,15570600045),(1150,69827377725500),(1151,69822679744544),(1152,120960776315085),(1153,69822679760934),(1154,69827377725493),(1155,116554742792225),(1156,32989040255012),(1157,5839020054),(1158,563000534983155741),(1160,508960090515644448),(1161,4685981954812271992864),(1162,13540387581146570522690),(1163,2271904730338006202848682145497134),(1164,887266306565939270),(1165,69825498636343),(1166,508960090381426717),(1168,34088551882790),(1169,12282257510),(1170,17614360195764021198591594200123359236),(1171,262470492258846274375257702404),(1172,1139514621721690274),(1173,130300517498933),(1174,633902377325937933076073472041),(1175,563003285104230429),(1176,136901412503606),(1177,108308070047826),(1178,139103724535895),(1179,76774980719648480066453646),(1180,1044925281893040220),(1181,9298167887641705095221),(1182,32039854985043498058162180),(1183,69827377856604),(1184,69822679785510),(1185,1008859097988407316),(1186,1116958681037275156),(1187,69822679752751),(1188,91817744195634),(1189,62126433837088),(1190,11878760480),(1191,69825498677335),(1192,68725986992181),(1193,508960090381426720),(1194,6510067772),(1195,4169432588350818648072),(1196,47832917008422),(1197,8560329651539981877303),(1198,954831846989602900),(1199,633902372972501819284898897942),(1200,68723033899040),(1203,51682885550135),(1204,30240126844950),(1205,572010484829044791),(1206,72542264363739312596639814),(1207,68727664943149),(1208,29139205857288),(1209,508946893288841254),(1210,38388007008284184792236081),(1212,139646432878613),(1213,12080291861),(1214,2292174757820739149429401725435933),(1215,68725181440053),(1216,572019281593032745),(1217,47834259308599),(1218,47834460635191),(1219,1148557009039925461),(1220,563017029805252677),(1221,572024227046481952),(1222,277331515939624790701357154348),(1223,100061262823445),(1224,100062068129825),(1225,9150593932853005426708),(1226,98962556485665),(1227,50583239688245),(1228,468418346611163177),(1229,553977392339886100),(1230,32989040254996),(1231,68723168157716),(1232,563003285440167968),(1233,544997683828957251),(1234,468430989786751023),(1235,563009333223923732),(1236,3837386685926861209641),(1237,9371594577066536345673),(1238,68725651431484),(1239,563000536661000252),(1240,1157562001888608368),(1241,139646433239073),(1242,382843355278901268),(1243,508963935249285156),(1244,9335047913926496157736),(1245,53332018757661),(1246,101167217877140),(1247,572010484829118496),(1248,1315075283132653589),(1249,3837206520499544596488),(1250,17613609726801645310645872814238875652),(1251,46731391901704),(1252,436895897998401565),(1253,262474118076966323544475885574),(1254,92368641007625),(1255,68010121088617062100770900),(1256,572010485097619526),(1258,436895898602676292),(1259,436900846605959197),(1260,436895898602283028),(1261,138546787393569),(1262,4095641094161963606038),(1263,4161142813),(1264,819723857497333814),(1265,138550679412790),(1266,563003286044188704),(1267,30238717313031),(1268,139646432944181),(1269,810701265482457140),(1270,47834460635158),(1271,46732935602205),(1272,963817604961984565),(1273,168798831488399070400004514319924462108700),(1274,819708464737198134),(1275,1044951674132013220),(1276,38387896282777701094899756),(1277,131948911960085),(1278,29139205685253),(1279,40134322061317),(1280,24741763350557),(1281,116553870188597),(1282,117653516034101),(1283,118761550749717),(1284,16711139382),(1285,14831853662),(1286,77380660763244850986950711),(1287,127557644353669),(1288,47833453879334),(1289,6510051376),(1290,572010485164728352),(1291,563000534983155732),(1292,55010736987444143943237664),(1293,68723033915421),(1294,68725986730013),(1295,68723168157725),(1296,1143983582973714485),(1297,436889299586457629),(1298,120960574455941),(1299,9371909852130196578344),(1300,810716658913746996),(1301,131944684003356),(1302,69827176546359),(1303,140204376522806),(1304,2576173060833618229659902002143260),(1305,117654254436385),(1306,999887088206897294),(1307,563017031214342189),(1308,311992929939422362203222278210),(1310,62126433763345),(1311,1135012121807331476),(1312,101167217672325),(1313,16912982191),(1314,139099563647088),(1315,1842008535035191302),(1316,17046683681),(1317,139646432935984),(1318,69822142816288),(1319,15570935972),(1320,139646433468477),(1321,9445881516150522241214),(1323,47832447033364),(1324,1842034377115516977),(1325,468414496642506790),(1326,123151745196053),(1327,15033172001),(1328,4026925085),(1329,906210496653181138927253831743),(1330,8389001245),(1331,4464607518428148342854),(1332,563009331076177940),(1333,562997787881807901),(1334,495453140528291910),(1335,4058752127208035762198),(1336,68725315903517),(1337,4169432575156477370376),(1338,562996688168656916),(1339,8892267488468502978696),(1340,572024230469492830),(1341,1010196855158174857030877593632),(1342,314470321470415540720478142508),(1343,31435871762645741338026025),(1344,65798935966957987237265669338626703369),(1345,1076417492458979366),(1346,172883715272962920245334912622559960162348),(1347,69827377872990),(1348,77380144799411771631329440),(1349,1049457474728665236),(1350,4169459613797343174701),(1351,2150158270771006118243477641109550),(1352,972894630654935133),(1353,391843406298660871),(1354,572025877857533981),(1355,126451958226985),(1356,13154680941),(1357,140754468872380),(1358,572025879736934494),(1359,463918595878494230),(1360,4058752127208035786790),(1361,8191210148874247389329),(1362,4685981958109867147281),(1363,123616465476733269268643844),(1364,455617247499249269109257125975),(1365,4686017992406793510960),(1366,1139534415280119956),(1367,309519165997544756919495245870),(1368,69827377872958),(1369,138553900974141),(1370,16912023613),(1371,131949516365865),(1372,2150190453584585897409895756611588),(1373,1076490610653593648),(1374,1787965339640979460),(1375,123314603042287727034376258),(1376,4685936904520669257750),(1378,31434395847458016482033672),(1379,62129588469808),(1381,103366241058837),(1382,37480722203628425615786028),(1384,4161200147),(1385,69822679760918),(1386,572010485097603104),(1388,391851654649405462),(1390,990910679572979845),(1391,1823994134915096582),(1392,1144034165945630846),(1393,572019281995833361),(1394,17114095670),(1395,846777347407683732),(1396,508960090381459488),(1398,4169450606599095320655),(1399,40134926139414),(1400,16912310332),(1401,4899110929),(1402,8389484636),(1403,68725651243067),(1404,69827176046639),(1405,1761347),(1406,69825296998447),(1408,9999482888),(1409,100617462030484),(1410,2271892347914856037619194541916176),(1412,68726725238869),(1413,30239858483222),(1414,1946337300),(1415,68725651152941),(1416,8389361723),(1417,468430992672219143),(1418,46731995906053),(1419,3837386691975651647561),(1421,8032148671856153285989410246230045),(1422,436899197472735261),(1423,20605184100368234123130393486312914948),(1424,8523702366),(1425,69825297080375),(1426,8523595835),(1428,572024229395554336),(1429,69827377455136),(1430,207994783005536658841307095046),(1431,108312969494662),(1432,40134926139412),(1433,468427692459982865),(1434,30239321489415),(1435,468396903785209861),(1436,110016861820450415651160108),(1437,76170185763930494244798588),(1438,972895727079120967),(1439,572024229395554366),(1440,69826370846779),(1441,10939441173),(1442,68725181653069),(1443,1819515829424324652),(1444,277332120402588641210264829996),(1445,270245118056177705),(1446,68725651497020),(1447,1819512527466668073),(1448,69822209974304),(1449,981902380337037398),(1450,136347831435325),(1452,50583642480708),(1453,3837386668332527419400),(1454,981897982156251301),(1455,563003286043754525),(1456,68727664812061),(1457,122408425186410819356295234),(1458,119688342092277903713206338),(1459,12913288357382778961998),(1460,14905478176593488027680),(1461,52232909922372),(1462,103366442377268),(1463,9297978721614351212598),(1464,959366236432547868),(1465,13429720619805472890917),(1466,68722698330144),(1467,1842020080779714564),(1468,6493974569610130817159),(1469,3837359659931050475552),(1470,47833655017479),(1471,77379554490089513927573649),(1472,69827377520690),(1473,12027664488512367419431),(1474,33853944681730844303654916),(1475,2271899774345981467347977513771069),(1476,70123933284833108085178388),(1477,4706088535477877643381044008779910),(1478,56628540227631),(1479,17614360195764928077450771906454241284),(1480,468430992672694351),(1481,364831706622197780),(1482,6979977283),(1483,4026900497),(1484,68727664902197),(1485,1747458235386396716),(1486,53332622876701),(1487,828762947890700311),(1488,756673463116800040),(1489,508963389319012425),(1490,572019281996005438),(1491,126455112474729),(1492,3732416484562157569832648654241855),(1493,132506721886381),(1494,131952670613609),(1495,117110337872005),(1496,136901278089268),(1498,9445872506202488479932),(1499,563003285842878496),(1500,68725651120160),(1501,52232909922324),(1502,118761551700173),(1503,5839020087),(1504,5704802357),(1505,1044954424857100437),(1506,3691421725),(1507,423386197419933718),(1508,69822679785494),(1509,120960776315013),(1510,69827377668125),(1511,69824827285557),(1512,53332488618013),(1513,68725986992195),(1515,6509740052),(1516,981901280825409620),(1517,15053034108739421585474),(1518,819723857899986998),(1519,14905541230839514701856),(1520,67074706038837),(1521,2576128490155799620174094440783916),(1522,69827176570927),(1523,69827377725469),(1524,15503483006),(1525,9445881516150320775343),(1526,2576128493782909160947004119433271),(1527,139104932995292),(1528,727940178971584252433408524294),(1529,37783433377475084505653318),(1530,4058752127208505663561),(1531,495453140528185395),(1533,46732801359901),(1534,1148550411231920273),(1535,9335137992517187502225),(1536,8302034753247350751377),(1537,4464440867097980248072),(1538,66525352976425),(1539,8120721449),(1540,563003285440069692),(1541,959366236768223379),(1542,1153061708313141438),(1545,68727060406304),(1546,14429438019),(1547,423386197889835030),(1548,51682885484599),(1549,14227628085),(1550,5963285945831363350983996258435077),(1551,15502589985),(1552,8191286718314249896081),(1553,123153825849411),(1554,69823015346208),(1555,572024227046481959),(1556,436896996301971476),(1557,1139547610023633044),(1558,118761551667348),(1559,62126433837085),(1560,69827377741879),(1561,18777455063624665444250617059949461508),(1562,3837161484502867968005),(1563,572024230469492791),(1564,8302007727800557535380),(1565,4464607518428148080678),(1566,15944260919304),(1567,51682885427238),(1568,139104396050596),(1569,508960089911697440),(1571,572025879736934455),(1572,47832917008437),(1573,12080816263),(1574,40134120751121),(1575,47832447057928),(1576,572025878663061559),(1577,140204713058492),(1580,121510263562405),(1581,66528037658665),(1582,1139534415213011092),(1583,1153060609002791125),(1584,123314344747336099095494722),(1585,468430988847120391),(1586,9445872508941871235092),(1587,2990417),(1588,3800452665381587591190),(1589,391853303446970388),(1590,139104932995284),(1591,5839044627),(1592,56630687899667),(1593,633900261816965561004399952032),(1594,4058752127208774099017),(1595,47832446959624),(1596,54432000286740),(1597,10846928735012546469897),(1598,51682885648403),(1599,311992929976338370547801489474),(1600,76771438557433324471173196),(1601,47832447107091),(1602,563017029335531597),(1604,92364681314325),(1605,1747425245675167748),(1606,20771479616321144268780476713712910342),(1607,508963937866604583),(1608,1139534415213011140),(1609,2515298598550982996049172416266306),(1610,68727664771117),(1611,572017629976780822),(1612,2069045966237253913933491984211972),(1613,2576128491667288936085707345477676),(1614,53332622811168),(1615,8301967182756507205777),(1616,9334881263145949872276),(1617,252559716987521837668862312452),(1618,12876304794493026664514),(1619,20605184100368234344513846969725632540),(1620,262463237744553761983627837444),(1621,3837386691974174916615),(1623,1946320904),(1624,262460819745340580137078677510),(1625,8389484597),(1626,4169459613798484222000),(1627,16711139430),(1628,1008926177124515936),(1630,14905446626106859135008),(1631,68725987065885),(1632,4058752127205888016406),(1633,4058752127205888040982),(1634,633897237842002364171157372980),(1635,14227513365),(1636,2150173130585465956269840052797468),(1637,8191327264457878585478),(1638,163426221028544491710826299398),(1639,4686022496006420889679),(1640,572004986935435337),(1641,12281954332),(1642,119687567288493311217205314),(1643,13503521126143398363185),(1644,68725181423645),(1645,262470492295739760873408970758),(1646,8456159260),(1647,508966138500735024),(1648,563003285440184340),(1649,572025878663061566),(1650,441403896880578610),(1651,262474119257666047147497807878),(1652,463904850171043881),(1653,4464575966839121977352),(1654,8486511172590022500448),(1655,572025878461669447),(1656,68726724976693),(1657,46732801130504),(1658,144296838723706290810587421937615167987716),(1659,572025877991931983),(1660,16643981345),(1661,29140078297108),(1662,1842018981268070406),(1665,463901001746030614),(1666,463918594066391081),(1667,2150158270771006118244577354039340),(1668,4685972946511357853718),(1669,47832447229972),(1670,69822948048925),(1671,954875284410409125),(1672,572010485164728400),(1673,51682885427219),(1674,468414496642506788),(1675,9482711945103239266344),(1676,68725584339012),(1677,7342691439533838475398),(1678,62126568210477),(1679,46733808074805),(1680,2150170653798360943369593620054020),(1681,98964502659124),(1682,539028372989374371601827059867854607695913),(1683,68725584339004),(1684,572008833883758630),(1685,47833453936695),(1686,508967238012370989),(1687,76170591758970140204040388),(1688,1008859095840849940),(1689,139102516781220),(1690,122105418752059091603234853),(1691,1153060609001791582),(1692,33853944816841031409844268),(1693,68723637919792),(1694,4685936917166730846270),(1695,6510067760),(1696,30238717411347),(1697,2150158270771006118239077111218180),(1698,68723436593188),(1699,34088820334630),(1700,572024229798355023),(1701,25390246427791075900964868),(1702,12080021537),(1703,212945636025596127444004290564),(1704,14610330271413866733609),(1705,3837359658831538552840),(1706,119989097659022580941733892),(1707,4899127313),(1708,68726724927508),(1709,6510313552),(1710,19663732835),(1711,722988416932649641539545645060),(1712,8389492795),(1713,40133650972679),(1714,10847144930335655264275),(1715,68726724984891),(1716,5131920104067335264631718816268438),(1717,468400752277233669),(1718,7181320242),(1719,508966138500735047),(1720,122105344938054601393897476),(1721,29140078370836),(1722,8560329651540653170743),(1723,1008859098793811989),(1724,69825297096763),(1725,1639378441399410732),(1726,127554355568709),(1727,4169450606598088532001),(1728,68726725247027),(1730,9445881522747255685174),(1731,4685981958111276752969),(1732,140202765713462),(1734,17113202716),(1736,980486293956976729561779175490),(1737,17113595932),(1738,3837314620635906121735),(1739,3136216737647807332357),(1740,4021858608821228085256),(1741,44530679470490663348213389820904472580),(1742,981897982156013608),(1743,132506990731460),(1744,140199812972596),(1745,98964503052340),(1746,572024230469156911),(1747,508966138500743209),(1748,807160482324201356930176049158),(1749,1315111018065862660),(1750,10939777126),(1752,981897982156111924),(1753,855785096552431751),(1754,139104395993301),(1755,68723637968928),(1756,1819512527802261548),(1757,122106119944509424063029280),(1761,123151745458197),(1762,139646433140757),(1763,1116958685869342761),(1764,132504305901737),(1765,1139547610023633080),(1766,10847144917140509089798),(1767,1153061708514443439),(1768,16711139400),(1769,140200551743650),(1770,727940178971584252433408524311),(1771,68726725247029),(1772,9371513499628188876822),(1773,67623992074276),(1774,4538394495273078022217),(1775,9297978738109106020405),(1776,14905541230839514759200),(1777,1819512527668027438),(1778,3837314625584044212231),(1779,92367365840936),(1780,810716658242592820),(1781,563000534983155748),(1782,855785096552456327),(1783,9663946780),(1784,2535563671855448907461402672087084),(1785,127006747828393),(1786,5192928275054083547768540738543638),(1787,103366375415977),(1788,123157584068704),(1789,1116961435118182453),(1790,10773344424549230477316),(1791,1085469776657326242),(1793,7583793169),(1794,77380144799410672119685280),(1795,828762948495548566),(1796,12281757724),(1797,17614360195764928077432756408097587204),(1799,76471605571119701638324386),(1800,6845546524),(1801,572019281995980887),(1802,1080962874736451636),(1803,127557644394629),(1804,270245116042616837),(1805,1008872844031688745),(1806,14905541226988338290729),(1807,139104395632809),(1808,108311895253074),(1809,9150404781666373705748),(1810,572019281996046430),(1811,119860593524808),(1812,1819512527667970077),(1813,9445818456959310561487),(1814,314473646016437503046470615084),(1815,262463237855265752722788368388),(1816,132506990731428),(1817,3763527634444456624148),(1818,4685981960860659482665),(1819,589857),(1820,787363113913812902760973451300),(1821,20605326119331164377463208779991875628),(1822,47831507533831),(1823,53331213230100),(1825,40134926114836),(1826,1143983579483938836),(1827,1035883995092934709),(1828,20605326119331164377463208779991842857),(1829,38387564205351728073662512),(1830,47833588097044),(1831,136904231075936),(1832,819747496996962324),(1836,2150158272886847717547753259286534),(1837,131956831232041),(1838,756658070021120040),(1839,4095650118955552137298),(1841,1035926878462746676),(1843,1080963974248079414),(1844,15570862117),(1845,32989308690452),(1846,19949452978160349835575302),(1848,14905541226988136898592),(1849,4464621033075992297545),(1850,119861063303365),(1851,47833252274185),(1852,136347495342101),(1853,3837287601237500936200),(1855,12282257534),(1856,15503179804),(1860,9335047913926496256052),(1861,37480722203628425615786021),(1862,51683154124822),(1863,69825095983126),(1864,92368641335345),(1865,391843407708028957),(1867,1143983582705688679),(1868,54432134520902),(1869,140204376522854),(1870,136349106503689),(1871,8117526766917052940420),(1872,9335174030110970552533),(1874,1153061708514320559),(1876,9335061429123894853728),(1878,1153060609002840277),(1880,463918595274367017),(1881,77380660763244850986926135),(1882,8486511133005321936967),(1883,1153060607929000124),(1884,131956831748201),(1885,140201960308790),(1887,126450683093025),(1888,14905446623357140467741),(1890,436891499951816733),(1892,10939539489),(1895,62871669742819887916654734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ae0958e1f000d 0x22320c9c26500dd 0x17bc41d41a98bde 0x64c6ba81a90a76) (w 0x4ac733806f0a5a 0x387c49a412b80de 0x1d7c29d876c8353 0x4ae0a7812a85f3)) (q (w 0xe062098e5f00b9 0x329a1f6ce9710ed 0x139464e835f13a2 0xd7e25689bf09c6) (w 0x38e21fbc5350ecd 0x1b1c2e881e90b0e 0xf7c1168afd0122 0xc5418783870dbe))) (q (q (w 0x2c744df84e5193a 0x2c8411e81490592 0xe04417445b895a 0x139464e835f194e) (w 0x2c8411e89bf09c6 0xfb422d814f095a 0x3ac3078e630be6 0x15d4095806f0a5a)) (q (w 0x37fc0cb81bc847b 0x5d46fb82dd1252 0x1c522823d0526 0x16b4095806f0a5a) (w 0x197a003c0070352 0x5a434686571022 0x84c12e825f01ce 0x9bc0838cfb04e6)))) (q (q (q (w 0xb240628315061e 0x6a670c810c80df 0x1be16480c500de 0x4ac2fb80070325) (w 0xd041768d2a800f 0x4ae3dc87ab0f62 0xff419982411869 0x1af437186ed0d9e)) (q (w 0x64e1b783710736 0x250a11ec4b30962 0xdbc192842f016e 0x20b41a0845100ea) (w 0x1c3db85fb086a 0xc5456f8e1c86bf 0xe060a1810d061e 0x2d3c56f86dd0cc1))) (q (q (w 0x50c187831505d2 0x217c676835e88b7 0x2e440c9435f800e 0x8f444a85df0826) (w 0x8f66da835e8327 0x5f2238ceb303e5 0x15740c48387003e 0xe6c1e78c750a4e)) (q (w 0x26a46388999064a 0x162402e8c050682 0x176406f845c803f 0x162463a8a6f0a4e) (w 0x1efc23887c50256 0x64c446412b8682 0x3ac3ed87f50be6 0x59c6a541938682))))) (q (q (q (q (w 0x25cc0d88d230312 0xe6c0c98243003e 0x3ac403a89a91332 0x31c4095886f180a) (w 0x155400380eb0682 0x8f45d685fb0542 0x341412b8556803f 0x1ec441a87cd0486)) (q (w 0xd7c24e823d003e 0x4ae2c38426803f 0x22cc1728aa30999 0x1cdc2ec80df02a6) (w 0xfd463a8a6f094a 0x11c43e285891b0e 0xd0424e87770f7e 0xccc5bb86d48327))) (q (q (w 0x95e0a1870d0216 0x2aac0d8805d1d15 0x337412183e30b12 0x26641cd82570eda) (w 0x301475880751352 0x3ac30783410326 0x1594555883a8327 0xc5415d8bb511ae)) (q (w 0x20d43af82430286 0x2eb400f81930f62 0x7e1af849d047a 0x2aac2df839f0d79) (w 0x32c40c7823f0d32 0x22cc17482ef05da 0x149c02e85d90096 0xf3c2c48c7514de)))) (q (q (q (w 0x1eb43dd87bf0f8a 0xbc6a541938682 0x25cc0d883eb0312 0x31c403a89a91332) (w 0x1db2150c2430682 0x26a44cc839b04ae 0x30141a080eb00ea 0xa845d6863d0326)) (q (w 0x2eb40758193180a 0x2540d841938c7a 0x7e40fa83f9062a 0x13a435e8acd0dda) (w 0x17455581d7073e 0x20c441d85890486 0x64c3d887fd106a 0x1c307801f0c7a))) (q (q (w 0x7e1af823d175a 0xc541ef813f0769 0x235c2b282bb1b4e 0x90c24e89870c7a) (w 0x369c6be887a812b 0xa8656f8e288327 0x2cc418a8a4d1b2a 0xfac3b3814304ae)) (q (w 0x1d40d881630326 0x20bc121809510ee 0x1ee4406886d10e2 0x2eb42aa835f003e) (w 0x7e11e85fb01d6 0x66a04ac5e10ef9 0x2aaa0c9cc970c56 0x2b04695419b83d2)))))) (q (q (q (q (q (w 0x328211ec0e905da 0x235439888e501ae 0x1e4414980d91bda 0xd7c17d8e0e86bf) (w 0x39fc3bf42fb8f22 0x39c1a5844086bf 0xfd620a8c7c876b 0x50c5868adf065d)) (q (w 0x1176074874907f3 0x2062238c5990e4d 0x1664394446588ca 0x2b9c36280d702de) (w 0x1db40a1830f0576 0x1fd43ed829301b2 0x50c03744b98f3a 0x29bc142852680df))) (q (q (w 0x16246ee863089d3 0x1af42b58aaa8b67 0x63c6588699047e 0x29bc293804b0c43) (w 0x162402e8341079e 0x31d42ae82ef05d2 0x1d92315c5b30b12 0x1b0e00381a500de)) (q (w 0x28440c583f90ec9 0x218440480e90e92 0x1fb44168341000e 0x1f4c70f88650be6) (w 0x1fb2363c0070d86 0x21ac11e82fb85f6 0x1c36187d30d8e 0x1b1e29a882c8d87)))) (q (q (q (w 0x1102361c0070d86 0x3a46958a6f0c5a 0x104c1e487008d9b 0x260c4568a6f0192) (w 0x3a46858749177e 0x3612376cc710682 0x1bce24e888d0c7a 0x31ea380c25d1cd9)) (q (w 0xfac38183710d3a 0x104c2928c7f096e 0xd044568a9f0bbe 0x1c3768cdc8d3b) (w 0x2aea376c1a500de 0x18f4264820d047e 0x1e2441d86a7130e 0x32432d88351062))) (q (q (w 0x2efc5c682e70176 0x96c6248d0b0e92 0x36d43768cdd093a 0x7c0d2806f0d86) (w 0xca4036836e8ddb 0x1bc315876c8653 0x772381c465179e 0x197c66687130606)) (q (w 0xcb455541dd8e02 0x22cc0ee823f058e 0x188429185e10bb2 0x44a0eec5890e02) (w 0x2bc13786810552 0xe001825f0176 0x71411a8e3b0ed5 0x44c41881dc8227))))) (q (q (q (q (w 0x1e1c1a384370006 0x2f3c0d2806f14de 0xe2c4805d0c72 0x10e40898b2103b9) (w 0x7762c4805d068e 0x12cc154c2ef0c41 0x17642ae8e251166 0x1c040ee85270a42)) (q (w 0x18e402e800301c6 0x1194381876d0b12 0x183c03786ed179e 0x7c3618db5034a) (w 0x1bfc19486588007 0x156c1e484b718fe 0x1453784410826 0xa0407487491306))) (q (q (w 0x1a720eecc710682 0xc742ad858d0b16 0xc761a08a9f14de 0x1a7c32c8adf13fd) (w 0x50c33583298d32 0xb941af8d688cd7 0x37dc14982bb061e 0x1324541820c86bf)) (q (w 0x1dfc3fd866b0c7a 0x33740a1835f000a 0x348c18e80df01ce 0xd0463881dd0de6) (w 0x36d424e81a5000e 0x914334420d8d86 0x30c0858ac70172 0x3a40a1845d161a)))) (q (q (q (w 0x1d7c14080050e92 0x20d40d28cc10316 0x1b0c10680e91b6a 0x163422e875e863b) (w 0xa04002831d0ab6 0x1b0c6da820d106a 0xbd617a87cc863b 0x836106831d0aad)) (q (w 0x2c0c06b8ded0e51 0x1f6c17280d90526 0x1d7a18ec4b90fea 0x18821afc0b7161a) (w 0x44c2fe8b21164a 0x162402e83470872 0x12cc17482a88227 0x17642ae8e251166))) (q (q (w 0xd7c08985270a42 0x18ac31c805d05ea 0x8f4232831d0b12 0x6943078003041a) (w 0x99400f86c31b6a 0xe00f86c31b6a 0x35c0b785990e5d 0x381c4948ca10d8a)) (q (w 0x3a43f780d90526 0x1d9a089c79501be 0x7c0d2820d80de 0x2a4c1fc423d8006) (w 0x1fbc10780e90553 0x1d9c2f989290286 0x21dc46b823d0faa 0x12743ca886d101a))))))) (q (q (q (q (q (q (w 0x1c42f8db510e2 0x22e46d2431d8006 0x2c0c3f782ed07f2 0x2c3408580b700ca) (w 0x1d9c436880d0286 0x8f43ea8113105e 0x7c6da8871063a 0x7e003800310be)) (q (w 0x42a089c2ed12b5 0x8f60a1838101ce 0x32f218ec5ef0f89 0x2e40618b350cc2) (w 0x21bc7408143161a 0x90c68a431d863a 0x223441d87c502c6 0xc7415d88d704ee))) (q (q (w 0x27fc330431d893a 0x30bc41a435f95be 0x31ac72643818ebe 0x12e62fb87aa88bb) (w 0x2dc3aa81431162 0x16662fb877e8aaf 0x22143b981430551 0xaa6140800501d2)) (q (w 0x2c3471480e306bd 0x1fc41af86aa8bfb 0x8d42fb80050fce 0xc4c07380e3059a) (w 0x50c5868d0d061e 0x19ae49a801e8c43 0x1a76312850704fd 0x1c0748a5f0215)))) (q (q (q (w 0x1a7c2fb87ec8d3f 0x20b43db801f00ea 0x44c17d469f800e 0x151c33585ef10d6) (w 0x1e00f80070d3e 0x145d68c250639 0x1d540a180e90502 0x7c2fd8281053e)) (q (w 0x13b217dc0070cd6 0x3a418e823d1456 0x2eb417d886f00ea 0x17ec140829f000a) (w 0x28c003866b003e 0x9ec003849d0576 0x19ac2fd8281053e 0xc765be8ade85f7))) (q (q (w 0x1d642f7823d0ff5 0x1d42fb82bb003e 0x28c25c8c0510de 0x1c17d801f093a) (w 0x12e625c801e847b 0x6c412185f70fe9 0x2eb40b184b900ea 0xbec11e864104fe)) (q (w 0x7c003866b093a 0x2dc22e857c847b 0x307c59842fb847a 0x8f405b82fb0aae) (w 0x28c1c0423d803e 0x20ea17dc7b10576 0x190446b883511f2 0x12743af814305f6))))) (q (q (q (q (w 0x17dc3f342fb8f62 0x7c11e82fb0703 0xaa4446423d800e 0xaa610785470226) (w 0x50c5c4831d1bc1 0x1d643f887f50ff6 0xb74494807f0552 0x5d42a386d10576)) (q (w 0x2c0c34e807f800a 0x1c6da85ef093a 0x7c11e866b1be6 0x1fe2fb807e8553) (w 0x3a40898b0d0ee5 0x2e2217dc0b70a8e 0x50c31082ef0bfa 0x1d643f887f50ff6))) (q (q (w 0x1fc6fb800505f6 0x35c1908043033e 0x36d42f782a9016e 0x151c0ba8df31c2e) (w 0x7c003823d0cd6 0x16640898be8800f 0x7c11e8547000e 0x99c08982f4800f)) (q (w 0x19ac2a385ef1076 0x10e003801f047a 0xaec13a894d0379 0x1f9a03fc75f0286) (w 0x67c03f8df70226 0x20ec02180d70eba 0x19ac0ba80070bde 0x7c11e85471c2e)))) (q (q (q (w 0x91c32f86ae800f 0x1f1417687aa803f 0xbfc1f888308087 0x17e4429407f90f2) (w 0x2e64440423d8fe2 0x16e2154c55f0ab2 0x38fa17ac53107e2 0x17c444242fb819a)) (q (w 0x14dc29042ff90a6 0x15742ad8c3a863b 0x12e673a842a88bb 0x155e2ae855b14cd) (w 0x27122aecaaf0c29 0x131c27b457d8302 0x16661d1857089ef 0x17f65c883bf1d31))) (q (q (w 0xe341c980a30815 0x13e40a984f50817 0x125c2054621892e 0x190651e88568817) (w 0x114036825b1a9d 0x19ae083810d04de 0x1a7629d80a310ad 0x188c30f82e108d1)) (q (w 0x4dc23442e1892e 0x4de149815711ca 0x17ec3108007089d 0x65c1fc87ea8d3f) (w 0x1ed4085822b00ca 0x369c06f822d0b0e 0xb9409e83150b72 0x2ffc0448857061e)))))) (q (q (q (q (q (w 0xaec27d83df0816 0x201430f85650c46 0x1a74107814310a6 0x1faa044c4971056) (w 0x373c09b885d05da 0x91412088570f6a 0x1d143c7830f062a 0xb7c15d808902a6)) (q (w 0x50c311878f1252 0xb8434f8763092e 0xbb42fc87e88113 0xf3418785f1109a) (w 0x22422387610286 0x31ca044c621092e 0x3ac3e8413782a6 0x3ac38a422b8f9e))) (q (q (w 0x543c782df800e 0x222170c019001e 0x3143b14089897e 0x102e2b18630879b) (w 0x4344e680710f61 0x1e3c075878a80e3 0x2d4c0758bd88c47 0x1a7e26184f88d3b)) (q (w 0x18d2361c4bb0c41 0xc82368c4af0b1e 0x41a07ac0fd01ea 0x284207ec10b0046) (w 0x2dd21a5c18d0696 0x1bce0a786ed846e 0x1c0616782c11935 0xe8c5c7806d12ad)))) (q (q (q (w 0xfc42dc8c930ad6 0x126c215456b8952 0x1c2e16a8b4a8e07 0x1cfe6b986a90f5d) (w 0x45e605811705c5 0x10740228027104d 0x1e06083810d0846 0x32a2408cb0b0625)) (q (w 0x3f40858261008e 0x2b444088289051a 0xbb42f88726908b 0x225e241801c90ab) (w 0x22963f580eb0fd1 0x230e356871b0ae5 0x1d82462c4ad1b0d 0x225246ac60316c2))) (q (q (w 0x143246bc4130962 0x9bc0b185dd1256 0x2c3246cc2cb04e6 0x1c41f48dd818a) (w 0x1c11548e381d6 0x17ac31148e58fa2 0x1b6435346239b96 0x1624397490f869a)) (q (w 0x24ae23f8612923f 0x23f24a1c5751c61 0xb4400e494d901e 0x104c22b843a92c7) (w 0xd661d0835892cb 0x33224bbc5b70ce5 0x232425a4987874a 0x26fe168830e9193))))) (q (q (q (q (w 0x142a4e2c2ed192d 0x18542b289d182be 0xcfc1b549d38c06 0x15d428849ff9722) (w 0xb243a94a2b82be 0x204e06088129477 0x30451ec4110839 0x29161f8892e8183)) (q (w 0x16240aa8b9f14dd 0x299e4d6841c94ab 0x2d9a527c15f149d 0x324c37f847b0796) (w 0x1cbc2d483bb0d7a 0x16e43bb83a50a8e 0x206c488845703ae 0x76c00a800f0032))) (q (q (w 0x14b42c387970f06 0x76e3ce83f1029e 0xf2e2858a4f0b09 0x1caa2d4c15f1531) (w 0x18dc32982df0be2 0x207c2c3862d0f4e 0x129400a8019001e 0x17c43d34a8385ca)) (q (w 0x3c16f872b1527 0x24254cc0150032 0x2a8e3cb878316c6 0x194c31b81db13a1) (w 0xe9455187a71532 0x32d42dc823f0aca 0x13542d682e51506 0x53c48884a507e2)))) (q (q (q (w 0x3c40f853b1036 0x19fa0edc0150032 0x36dc23f861115da 0x53c18787970f06) (w 0x34fc11a823f08ae 0x41c1ab810c9507 0x1b1405b875906af 0x378c714877b04fe)) (q (w 0x1e0c0af86df0dc6 0x16a254cc2bb0f2e 0xf2405485b9064a 0x247c3d345a987e2) (w 0x11e446985f10bea 0x1cac2d48a990902 0x1ddc54187a305be 0x115c69f8243046a))) (q (q (w 0x14ec18789111036 0x1e0c00a800f0032 0x16a60a783f10f2e 0x12b4469c5e70f4d) (w 0x2a0e2f5872a923f 0x540078019123e 0xfc427285a90f42 0x17a43ca45a9829e)) (q (w 0x234a3cac5a903b6 0x1e542d481db118a 0x642d481db1506 0xf2a0edc015001e) (w 0x9fa1e5c15f03aa 0x2d022d4c77b16e2 0x159c451479585e2 0x76c3c448a3864e)))))))) (q (q (q (q (q (q (q (w 0x148c5c1852083b7 0xa443d287a6923f 0x17dc149872f15ca 0x5400780190e5a) (w 0x37413f47a582c2 0x3c00c81d505c6 0x1d4a06ec1e102be 0x1e8c3c282cb14c2)) (q (w 0x6400a800f0486 0xf2c2a8870f01ba 0x5400780190b5a 0xb2c16885a881bb) (w 0x16a60af80150576 0x1c3c1218a610039 0x16a42d683cb0aa2 0x5400780190f46))) (q (q (w 0x9d475b40dd81ba 0x30aa530c6471856 0x2984007801901b6 0x76c3c880dd0c46) (w 0x1e2c0758a828c47 0x5400780dd0c46 0x215418740dd8032 0x1a2418746238e5a)) (q (w 0x1b442a80e10cc2 0xa4c086872d008a 0x1d7459881070eee 0xb7c39587970f06) (w 0x6400780dd103e 0x9fc05b8143002a 0x74133815f16da 0x1a260078019002a)))) (q (q (q (w 0xb7c39585f90c45 0xaec00a8019001e 0x37440f81430d12 0x3c00c8015003a) (w 0x1a260638a668c47 0x13e21e5c52d0795 0x188c1714791892a 0x1dda0eac1d503c2)) (q (w 0x37c07482430f4a 0xb445868143062a 0x57c13f80b7003a 0x3c31187a303aa) (w 0x2b2a0f0c0150032 0xbb43d347a582be 0x1ddc36285f10e5a 0x57c3ae8b31137e))) (q (q (w 0x1e940a186230f46 0x740f0872b03aa 0x7560078019002a 0x78624489ad14e9) (w 0x180c176897509d9 0x1cb450f87528c47 0x6400a82df0f46 0x1e142f986c5801e)) (q (w 0x3c06e881f03aa 0x1d423d2c0150032 0x123c33084130962 0x32406680c50176) (w 0x18ac49147518df2 0x1d741928de50e7e 0xa040af83cb0a22 0x178c2b285ad0d8a))))) (q (q (q (q (w 0x18542b3875104de 0x23f43cb85190c06 0x1e0c0ed87a50f4e 0x1e1416f87a30596) (w 0x3c06e881f03aa 0x1cb206ec0150032 0x39445e41db8be6 0x18ae2fc872c8797)) (q (w 0x7543c28a3b061d 0x75600a8019001e 0x3c00c88550c55 0x50c3a946c5802a) (w 0x37439586c503aa 0x37600c800f002a 0xe441ca81430ac1 0x206a0eac0dd0716))) (q (q (w 0x15ac25a46c588d6 0x1b6c38283c3069a 0x176422f86ab0a42 0x5544598b410bba) (w 0x1cbc2978589174a 0x8d442280e50bea 0xbb41898ad1047e 0x75421a83170e0e)) (q (w 0x17ac40f85f10e4e 0xd3624288a283ab 0x19820eac1d50c55 0x1c422b5c0bd0196) (w 0x111c217471181ba 0xc842d682088e7f 0x1e0e223842a8ea7 0x1e5e22b84851191)))) (q (q (q (w 0x2a423d2cdf30e1d 0x1e9439748a3816e 0x37419085310a7e 0xe2c3a947a58e22) (w 0x8223a9c55101ba 0x179c39349238aa2 0x372c65c88c512eb 0x17a439782990ea6)) (q (w 0x99c38380350e2a 0x7545a987110f4a 0x3741ca838b0722 0x1d4e2f6872c806b) (w 0x1cb42f48eb10e5d 0x2d4c01a870f0bda 0xe541c5839103aa 0x158201ac71101ba))) (q (q (w 0x1c8401a878514d6 0xe440ea8b5301d6 0x158606e83950716 0xc842d6860f1245) (w 0x1f8a3d2c0dd0716 0x1c9c4628cb9089a 0x1c8449a872f0bce 0x7545a983210f4a)) (q (w 0x3741ca838b0722 0x158438a80350e22 0xd406d842e8f4b 0xc842b08715089a) (w 0x56c397456181ba 0x183c104815b8a8a 0x158465c83210b5a 0x1c3c38881d516a6)))))) (q (q (q (q (q (w 0xe541c8838b0f4a 0x56c0be420981ba 0x158465c82090e42 0xc8401a87a50e1e) (w 0xe2c1c881d516a6 0xd638880dd072a 0x1c5419084511a5d 0x2d4c16f853b0016)) (q (w 0xe541c5839103aa 0x1c4401a881f01ba 0x7416b890c82b7 0x99c74f817d88d6) (w 0x14ec00587150642 0x7545a982df0e42 0x3741ca838b0722 0x8263888035103e))) (q (q (w 0xb9439682930521 0x55436680df02fe 0x29e43068a9f0a4e 0x1c4429d83410b12) (w 0x207c16f87210c06 0xe440ea8b53006a 0x151606e83950716 0x15142b0cdf30e5d)) (q (w 0x15822a2c0dd0642 0x158638780dd0642 0x1cb23d2c4d503b9 0x15142b087a50572) (w 0x14ec38782090f0a 0xe2c1c881d516a6 0xd440f80dd072a 0x1cba0adc15b0e22)))) (q (q (q (w 0x2d4c0ed8eb10bde 0xe541c5839103aa 0x76e0ad871101ba 0x826218846b17cd) (w 0x7410480b71c85 0x14ec00587150642 0x76c393871102b6 0xd440f82df0e42)) (q (w 0xe2c1c881d516a6 0x10ea01ac0dd072a 0x10fa0adc4130f7a 0x14fc44441d58bb6) (w 0x218c2c78a8683b7 0x2abc16c86148413 0x366430a42b98d5a 0x1fea11cc2d90472))) (q (q (w 0x237c65b85459d62 0x11ec44945618bda 0x3841af832e8e1f 0x1e160ba87e08e23) (w 0x20ea3f1c075189d 0x158644887c50ac2 0xfa4486c47f09cd 0x21dc758883a9247)) (q (w 0x61c29989b69477 0x298605b8b30936f 0x20ea2b0c7850ac1 0xb5c1394a759a2a) (w 0xb5c3b94a83818a 0x2a6616589089523 0x1102551c1631211 0x3e43934abb8956))))) (q (q (q (q (w 0x2a8c3fd40f381e6 0x27a444885610bda 0x17d41f645618ac2 0x39d43818ae09547) (w 0x20ea381c4c10976 0x5d43e287731c86 0x27a41394ac1816e 0x2dc0b18ac10fc2)) (q (w 0x5d403a87c493d3 0x10bc02080f29583 0x1f12561c84d13d2 0xdbc2e8807504a6) (w 0x2234222833b07ae 0x138c4a983df094a 0x39d43b9814509ce 0x2ccc3a7846b0932))) (q (q (w 0x193c2e64ac9864a 0xf5c1ed8444959f 0xdac59e84de87af 0x20c02a809e95af) (w 0x74c12682291996 0xf5c5ae85ab08c6 0xf7c1f8888d159e 0x2ccc3a78ac915ae)) (q (w 0x30b441d85fb09aa 0x2a8c2358507064a 0x2b0c2fa85611516 0x27a4217842d0082) (w 0x2b043f0409f909a 0xcec3fd8a1f06de 0x11143b988930bf2 0x27c4358703155a)))) (q (q (q (w 0x10bc1928aa31586 0x158441d89e9109a 0x8a603a8b5a813f 0x287c3f081750f8a) (w 0x58c43b85f90ff6 0x20ec44985f50ee6 0x5d448487e0849b 0x42c14281ad0f8a)) (q (w 0x1fec15d814f12aa 0x141c0b185f90c4a 0x27c223886b084a 0x872126c24d109a) (w 0x17e43fd450792f2 0x5d43f085070e07 0x58c12680750f8a 0x9362b08aa31076))) (q (q (w 0x15d44498a510c31 0x27a4218846b0aca 0x42a283c84d049a 0x142250fc0650096) (w 0x139a283c24d0a0e 0x141c44683f11366 0x27a4126843108d6 0x27c223886b1076)) (q (w 0x26cc435424d909a 0x141e426809f088e 0x1f142a789531119 0x21dc3fd852d0452) (w 0x20ec0b185f50bf2 0x11ac04f844710d6 0x213412685050862 0x10b204fc50713d2))))))) (q (q (q (q (q (q (w 0x126c702424d892a 0x7e40f783148a0b 0x279e03289e68a0f 0x20ea4f4c2c30af9) (w 0x15a430c4a8b8a82 0x1ab45ed4aa385b2 0x98430b86151583 0x34ac14488b9067a)) (q (w 0xc2411b8307182e 0x1d468a810b045e 0x2094442883b0a82 0x2134003889302c6) (w 0x27c42e80e90ac2 0x2b0e6388d649173 0x22e43e28a990f09 0x2134003889302c6))) (q (q (w 0x1e162b0809f10ba 0xa4c3d380d708e1 0xf0c22b8c8088e3 0x53c07f88bb087e) (w 0x22ee52483129173 0x22ec156821703a1 0x22ee0b188850356 0xb041568a49061d)) (q (w 0x22142b887130cbe 0x217442680071126 0x20ea156c561013e 0xab41d1839f10f6) (w 0x1e1445d8243045e 0x29d2156c5611516 0x58c54582ad046e 0x178c45c42ad8ac2)))) (q (q (q (w 0xc3c10981d09173 0xe9445c8507062a 0xb2c12e82731bd6 0xab43e281750fc2) (w 0x1c4498163110a 0x158404f885d109a 0x294430a42ad8f0a 0x1c44985dd055a)) (q (w 0x158404f885d109a 0x1c5288892855b 0x21342b0809f10ba 0x150468a48b99496) (w 0x138c1df83fa9177 0x2b7c5a34a4b89ce 0x19d632d86751b36 0x38c20a80b9015d))) (q (q (w 0xabc1d28e3d0cea 0x1c340e88b111ace 0x1f141208243046e 0xc3c1098825110a) (w 0x1c44982d10286 0x1c9c08b8ae6815f 0x5cc6f684710b02 0xb94057829302de)) (q (w 0x1dcc0a182d1061e 0xab422187e11172 0x224c0b187850ff6 0x213404f885d000e) (w 0x1c6c2b8409f8ac2 0x45e1cd8332815f 0x367a0b9c2d108cd 0x27ca156c9431a1e))))) (q (q (q (q (w 0xc9446c444387c6 0x158606b842c88e3 0x93425d80b308d1 0x7ac0f48272849b) (w 0x19d61688c248b03 0x10b45e5824d01b5 0x1432126c495088e 0x20e041803b0772)) (q (w 0xee623d8b4509cd 0x118c1e983ab1b61 0x1e1619a8c388757 0x22e620384011b61) (w 0x1f5246cc4ad18d1 0x191469b49f3926a 0x1f8425688c50fb6 0x27cc3e687df0bce))) (q (q (w 0x17ac3e849f38fbe 0xbb43e349f393e6 0xffc2028db094a3 0x22e4571873894eb) (w 0x361c252862109ea 0x113424e8ead0fb6 0x179c3f087d10456 0x1f4c3ef86470f9a)) (q (w 0x8ae5d885eb13e6 0x330421b851d0325 0x10de3cd84fa8327 0x1476293817f14a9) (w 0x15f202cc3d900b1 0x8ec2e0462184c2 0x2654273423b8a7e 0x1d5c407846693e7)))) (q (q (q (w 0x29562fa8e6288cf 0x2a6673a85771b3d 0xa2c59b82630cf1 0x42c3e38145030e) (w 0x1f2406f80f50212 0xcec1a284450ef6 0xc9452a841706de 0x109431240f580ea)) (q (w 0x255406f82bb07ae 0x17e43e382ed192e 0x94c20185d10b0e 0x135c3f08b330e72) (w 0xc946da87d3029e 0xf5e52a854f0f9a 0x100e03680650cb5 0x109623583df13e5))) (q (q (w 0x1ce406f8141020d 0x11143e7875712f6 0x1f4c275849d0802 0x23941e883ab084a) (w 0x15d415687a88757 0x135e3e68e630a82 0x22d4275c9f30fa5 0xeae23583df0756)) (q (w 0x119a2e8c5ef1cc5 0x37a43e84467848a 0x17d43e783ab0fbe 0x29d470a4ac99cc6) (w 0x1f82564cac9092a 0x11ac1ef85d11a22 0x29543e88ac90fa6 0x2b2619384228ba3)))))) (q (q (q (q (q (w 0x11ac2f8894d0fc1 0x1ce2567c3ab0fbe 0x1f4c24a88b908ce 0x1f3c1d587df084a) (w 0x174456787d10016 0x13ac24a8a748757 0x11ac1ef83ab0fb6 0x2b3c3e8800b0f9e)) (q (w 0x203c30b43ab8ba2 0x1f74115860308d6 0xeac3ee84e10756 0x80610086188757) (w 0x10aa212c6cf0ce5 0x50c3c044679232 0x13863ab87d712f6 0x13ae26584cf1b61))) (q (q (w 0x42a2e8c02d1279 0xac20f493d80c2 0x275253ac16d0656 0x298c31949d5864e) (w 0x12bc1f084de94c7 0x2b5e0a78c24959f 0xf5e3ed88c707ad 0x282a56dccbf0ead)) (q (w 0x126c6d84a0b894a 0x118c50587d30982 0xfc41eb4463885a 0x1f7c744875717a2) (w 0x175a1ebc7cd08d6 0x18a4129854f0c9e 0x84c6834a0b8c1e 0x32d40aa85670952)))) (q (q (q (w 0x282c3ed8803153a 0x23f449f856503f2 0x2b3c3d4873907ae 0x1f543e680f51666) (w 0x1f5c3e485f5066e 0xc942f587dd14aa 0x118c3e983ab08d6 0x1f7a07ac42f085a)) (q (w 0x3d42358aad129a 0x2a143e340f5885a 0x1b042fa85f90faa 0x23f416282d91652) (w 0x1f7c3ab8603028a 0x11ac24d84a10fa6 0xcde1cc87d70f92 0x2ac43ea85890ae1))) (q (q (w 0x2d8c5f187190bea 0x24fc61881f90952 0x28a447e87d70f92 0x35e4167867e8757) (w 0x180c3198a87043e 0x10be2fc87c687af 0x1b8a19bc3371201 0x3b140368463957a)) (q (w 0x1f246d883bb0f9a 0xeaa480c1450fae 0x1f7c257893f073e 0x11ac74484e317a2) (w 0x17e43e389010726 0x3d405b8107021a 0xcdc3ab81450d82 0x10ac68d84688727))))) (q (q (q (q (w 0x17e43e389010726 0x1b0419b877b088a 0x51408380df021a 0x3d462580b70eae) (w 0x36c21c9c33709d6 0x13c21d5c4bb0982 0x1ce445c808b0072 0x42409f814100c2)) (q (w 0xdda0a0c0b7020e 0x1cc39c81530072 0xe61ec83d100c2 0x43409f8a350239) (w 0x11141ec87cd0072 0x36c405b814101be 0xe4c3e983ab01ea 0xe4c3e9824d066e))) (q (q (w 0x2dec23140398eae 0x51436081071d8a 0x1b42fc87c70eae 0x1f343eb87c906e6) (w 0x1f4c22487dd14aa 0xcca07ac039088e 0x13945b2806d0d9e 0x1f240a28ec5021a)) (q (w 0x1f4c3e684170fae 0x1d5c07a8039088e 0x1b455e842e81eb 0x1b04083810d0dc6) (w 0x1f5c3e48757028a 0x1f4c07a83e107d2 0x3d601c87cd088e 0x2b5c08ec1eb0625)))) (q (q (q (w 0x5060a782ed108a 0x196c126cb651635 0x1943ab80b91d8a 0x1f244ca80fd0216) (w 0x1f4c07a87cd0fae 0xdba19bc039088e 0x13408bc371022e 0x1f245b286cf0cb6)) (q (w 0x354c05384170fae 0x3d419b80ff0202 0x1f7452a84470fa6 0xdde01c87cd0892) (w 0x11ac32d804d102d 0x1f5c3e484e31636 0x111c3e98a550f9a 0xddc01c84490fba))) (q (q (w 0x40405380b70186 0x1d5c07a833701fe 0x3d673a85088073 0x233219bc1eb1089) (w 0x162420543778072 0xeae1de85fc8727 0x88e15981ff0445 0xace4b785dd0e15)) (q (w 0xf4606480250439 0x177c6ea43d993fa 0x2002217c4410876 0x1d82224c821000e) (w 0x250c3ce446385a2 0x2a275c15f01ba 0x1e8a2fec8911516 0x129409b44eb89d6))))))))) (q (q (q (q (q (q (q (q (w 0x15043ae413788d6 0x143c50783208ef7 0x1ca601a8728902f 0x300a0bdc81702f6) (w 0x3743ce481780ea 0x1e76043875481bb 0x1dba45cccaf0edd 0x1d8a480c24314ca)) (q (w 0x29943af49958286 0x32240f04a0b8486 0x28d61688a6683c3 0x1ed2344c4890d11) (w 0x20da52ac7b301d6 0x76e5d687c103b6 0x1f3c3ee800b0fa1 0x2124075885894cf))) (q (q (w 0xf2422b8916950b 0x18cc31882150b62 0xe943078af1061a 0xb2c47e86031732) (w 0x125424d8d9c8c67 0x2b8612081729517 0x1864109839f0cfd 0x2ee45888315061e)) (q (w 0xd861b08d5a95cf 0x3ac003878b0b41 0x31461e45a1926a 0x1c3471e865a926b) (w 0x367c62c894295d7 0x3b1433f4aed8aea 0x17744814afd9a1a 0x1a941d2891495ff)))) (q (q (q (w 0x115c30188fd0c2a 0x227c1e486030c2e 0x50c00e46a59562 0x2c1e29a8dac922b) (w 0x3a469585170519 0x2c6607f830e8a2f 0x2c761448dcd0515 0x147c593c5f50fa9)) (q (w 0x63e0c78526968b 0x2d1e43183eb1191 0x6ce66b89470365 0xb3c18681ef0c29) (w 0x24fc1cf87749697 0x87c543477586b2 0x125424d87ca96af 0x28ae51580dc96b7))) (q (q (w 0xa5aec49d1d51 0x54c64f40038a26 0x2d9e3238eb696c3 0x26a2461c5591185) (w 0x14c43c949a98a72 0x2d262ad8b488f27 0xab22d9c5310b65 0xcf455d42ad8aea)) (q (w 0x8a629c82289577 0x2042169c0bb05a5 0x16d44bb481185d6 0x25de29f8d248b6b) (w 0xf5a12bc31904ad 0x5244be43d79642 0x2b9e57a8ae692fb 0x2db641c853510e9))))) (q (q (q (q (w 0x2dd63f385350fdd 0xc9420c81b91bad 0x2bd42e841b98596 0x2d6220cc41b083a) (w 0x11cc6938b09170e 0x1fe22e8c40d06f2 0x2fb24f0c0eb13c2 0xbb451685170ab6)) (q (w 0x196c6c845178016 0x2c0c710850c96b3 0x159412c4b0382ea 0x2c0e6fb8b030576) (w 0x68a5bdc2cf172d 0xdc0df81c3051e 0x175c2028339001a 0x93c2bc8dc902e2))) (q (q (w 0x14b40e985ef174e 0x2c1c3c441d38c86 0xa3c6e98636851f 0x74c26486430c52) (w 0x1d7a0e9c00b082e 0x87406883f787ee 0x2e9c0b181751cc6 0x2c2f785f316ea)) (q (w 0x170c0068b8a8f13 0x143c2858339006e 0x2e9c2f9852d0f12 0x169400584170bde) (w 0x113c27a400d83a6 0x190c20284350bf6 0xde20b84c9001a 0x5d473180d10439)))) (q (q (q (w 0xebc1fb850d02c6 0x2dd40068577006e 0x14b42f985ef174e 0x14ec445400d8016) (w 0x24cc6f940379072 0x17ec0ed8cd91c2a 0xdc17c848904ca 0x34075840d006f)) (q (w 0x44394400d8016 0x35b437085e483a7 0x2c0758036875f 0x17dc3fc4037881a) (w 0x195c0fc8b9a8b4b 0x33c05f893f0c2e 0x336a05fc6030912 0x11cc4f683af0156))) (q (q (w 0x1034473841d06b6 0x298a055c00b02b2 0x33e39283870962 0x20ec1c086030a2d) (w 0x2407389ed0686 0x29c43af4381801a 0x145e2fb87f0875f 0x180c47383190155)) (q (w 0x33a055c40d19ee 0x2ac2fb800519fa 0x103467b85130a2e 0x14b4089860302b2) (w 0xe0401b85ad0016 0x2f45ac40cf875e 0x1a2c19e835b0196 0x20942fb87fb1306)))))) (q (q (q (q (q (w 0x10341d780cf110a 0x33e1c0800d0016 0x1fe400681131125 0x33c005852d0bee) (w 0x2fc3b340cf81d6 0x56440680ed0156 0x2db4206886d0c06 0x14d406783ed01d6)) (q (w 0x3401b85ad0016 0x398c66c87668157 0x2e9c0558b751606 0x3ac5b6840d0a5a) (w 0x2c29a800d07da 0x12241fb40ab819e 0x33dc05585d10832 0xfb45b6860302b2))) (q (q (w 0x3401b85ad019e 0x3600580eb081a 0x2abc15c848f127d 0x1ae437883870c06) (w 0x96416c8cc8806f 0x2f9455740ab927e 0x180c25984b104b2 0x181422b8616817f)) (q (w 0x42c0728cfc819f 0xe1c2018159821a 0x43a15cc4af16ca 0x2c7c5eb410f87d2) (w 0x5640368065157a 0x11ec0a786e3070e 0x350216cc47908da 0x1b4032866519fa)))) (q (q (q (w 0xa94144431982b2 0x126c713435b854e 0x19245da4381892a 0x3ac1d7883887db) (w 0x22c42b58dba875f 0x1c42044199c7a 0x17e43f7451781d6 0x17465dd88c88b87)) (q (w 0x33ba345c4030d4d 0x48c47e46e18786 0xefc54341238242 0xc3b846f18782) (w 0x1c3d940038ec2 0x87c29347898f86 0x12fc3c84933842e 0x260e0a187708f23))) (q (q (w 0x3a4531c5ed0ff1 0x2a7c43a4b0390b6 0x212c20688390bd2 0x2a7a583cb0310b6) (w 0x216c2988d870c1a 0x21d42f388930b12 0x154c44588390bd2 0x2c0c3e18b07089a)) (q (w 0x183646e87708aa7 0x1f7a2a9c5eb0aa5 0x216c07482990c1a 0x154c14b87f90bd6) (w 0x260c3f145538f86 0x2bfc31845538aa6 0x25660c389588c1b 0x20e42a985eb10b5))))) (q (q (q (q (w 0x260e2fc87f88aa7 0x298a4e3c143138d 0x61c45545538aa6 0x3444748ab8a6e) (w 0xda441c4aff8aa6 0x223c00588e7021a 0xef42368b1e86d3 0x139445084e3009a)) (q (w 0x2084440843b193a 0x32c57f8869081a 0x27b41b18c9888db 0x10345bb8aa70216) (w 0x146c1c343638016 0x12ac253836318c2 0xda406580bd08da 0x21a420688211102))) (q (q (w 0x21a44ed888f15fe 0x2bfc49d436395fe 0x179c44943698fbe 0x2bfc43488d108db) (w 0x3a446c451b86c6 0xd8c28d8a629143 0x21d4462883886c7 0xc666a80308a37)) (q (w 0x236633c865b0cca 0xd042568ba91a79 0x103c2088cda91cf 0x2bf249dc423083a) (w 0x5242578a4d1402 0x2b7c6a049db973a 0x1c34760866113db 0x1b444be4a638286)))) (q (q (q (w 0x1abc0868069048e 0x38a432f866115be 0x38447f88e9128e 0x50415f82cd01ca) (w 0xafe176814f15ae 0xa0400283d91c5d 0xafe53182be8da3 0x22040a080e50ee2)) (q (w 0xafa4bec281000a 0xa04002814101ca 0x194436484e6857f 0x1c9466b85ad157e) (w 0x49c59f81910d42 0x25f416d82ab0d66 0xaec31485fb09aa 0x39436881eb11d2))) (q (q (w 0x251c14080050282 0x2b5c1768ad111fe 0x50628982bf029e 0x6cc33f8aaf1255) (w 0x180c55882c1167e 0xa0400285130282 0x7ac17688e9128e 0x50656b814f11fe)) (q (w 0x5060a082bf0ecd 0x432328c0c70f01 0x2432358c1070d62 0x12ac2538387157e) (w 0x8e44c646c994f6 0x23f412c8b051992 0x100c1eb842f06e2 0x1b342ca86e30d36))))))) (q (q (q (q (q (q (w 0x2c3e487d70eea 0x176c21a88e50fbe 0xd0429084150826 0xdc211cc5350bbe) (w 0x1c7c35e84031cf6 0x31ea1ebc59b0e3a 0x19432c86991d66 0x27fc1b88999004e)) (q (w 0x1f8432183d70782 0x1f6c3e487d70472 0x86c20a84130fa6 0x177c1a085250a42) (w 0x9140b942398a6a 0x10be0a18674848b 0x122c16886df1bc1 0x53c4d0465988ee))) (q (q (w 0x16340c185228ceb 0xc3c407822a8b1b 0x29443f0422b9a9a 0x8ae11585e70bda) (w 0x1a666d085130fc9 0x1aaa2d1c2510b45 0x304c33f46bd8ad6 0xb9c175881b08fe)) (q (w 0x52449746d1829e 0x1c7e1f084e48e3b 0x1c6c1c385711611 0x24ae62887d0921b) (w 0x2662497c50704b1 0x203c00949998a82 0x52436049ff8eae 0x2b2427049db93b6)))) (q (q (q (w 0x11ac45a83bb12f6 0x17dc73144e18f9a 0x299a45ac22b0fba 0x8ac20b88b50bf2) (w 0x2fc17485b2916b 0x1f2440787cd1b0e 0xe447287df0fa2 0x1f5411587dd0f9e)) (q (w 0x5cc1fe40bf8fb6 0x1bac0f78cc90ce6 0x1ae40558c950d96 0x398c3f287751936) (w 0x18c425982ef0f9a 0x1f5c0938a8700ba 0x1f7c30187d10f92 0x1f743e7803911ca))) (q (q (w 0x2fc26a85ad0456 0x2252055c5f7116a 0x5ce11587dd0472 0x1f340b9862d13fd) (w 0x23943ef84d50b5a 0xe43e8822b0fba 0x17dc3ea88b50f9e 0x23944ff87de82e7)) (q (w 0x8e601c822b0fba 0x22d405f81730155 0x12b456d40ab8bee 0xe447287df0fa2) (w 0x8ac3ee88b50f9e 0x2fc05587d2817f 0x2fe57384e68157 0x33520b9c48305a2))))) (q (q (q (q (w 0x11fc1b886cb8806 0xc2a375c81b07e2 0xe7c30940ab8156 0x2432185c47f09be) (w 0xc9c43d47e58d5a 0xc9c0908422916b 0x22d2090c47b0772 0x31446d148b587d2)) (q (w 0x239453383690a6e 0x1f743e387cf0fa2 0xda6055822b0f52 0xda24ffc2eb0cbd) (w 0x1f3c23d894d119a 0x22d456882b8929b 0x1f243eb814f1462 0xbb447487cd0a82))) (q (q (w 0x8ac3ee80ab0f8e 0x1f3c3e487d713b6 0x253446687a90f9a 0x8ea15cc7d306d2) (w 0x3a43e3423b8ad2 0x368a1b4c7d10156 0x1f4434c83691156 0x1f1c3ee82b906ee)) (q (w 0x1f84055822b0f52 0x163c11d8be286d3 0xe4495469987e2 0x2ac3e987c706d2) (w 0xddc47243698572 0x1f7a1bbc22b0fba 0xae615c837706d2 0x2b3c3e487d71319)))) (q (q (q (w 0x180c30b893f03f2 0xda4090875686d3 0x185c3e787cd0b5a 0x4863e980390c06) (w 0x4841b4c5f51005 0x4863e988e91562 0x324c31885db13a9 0xe43e787c906d2)) (q (w 0x38543ed83f111d2 0x8ac3ee87cd159e 0x43a1bbc1210fa6 0x178c1448acd01fe) (w 0x7bc0fc84ec9157 0xa24025893b1156 0x1f243eb85e3050e 0x2ac3e388e90242))) (q (q (w 0xe43e787cd159e 0x1c4c2b748ab8fa6 0x16b445589d50d72 0x1f3c3e487d706ee) (w 0xe447487cd159e 0x14221bbc1210fa6 0x106c46383250a9e 0x15be2d687cf0572)) (q (w 0xdbc1f48023104d 0xe6448b402386d6 0x1f243eb84d70a6a 0x16b43e6822b0fba) (w 0x135c5a2802289af 0x86c0258cdb1276 0x104414382890c62 0x1f5c2b785e30bb6)))))) (q (q (q (q (q (w 0x23a43e68acf0f9e 0x2ac3e387d30072 0x39ca011c1210fbe 0x8c3ed83f106d2) (w 0x8ac3ee87cd06ee 0x2ac3e382ed0fa6 0x4862548aae8047 0xe43e789eb0045)) (q (w 0x31443ef40238fa6 0x1f1c01187d111ca 0x8ac3ee87d30156 0x110419e87cc8047) (w 0x2ac3e384ab01d2 0xd8463743698fa6 0x3f4338866500ee 0x1de074810b03be))) (q (q (w 0x19a41b0c0b90ead 0x1f5c03b838707d2 0xda415c81a50f92 0x77c07e8107176e) (w 0x1f1c3e980e90216 0x10d447287df0156 0x199203bc22b0fba 0x1dc1f7838706c2)) (q (w 0x42c08380fd03be 0xda43e487d7176e 0x2ac3e387d301d2 0x1f7421a88e50fbe) (w 0x27cc3e9814f0456 0x23943ef8a290fa6 0x1f4c11587dd086a 0xae60a4817280ef)))) (q (q (q (w 0x1dc3e880231199 0x1f1c17682388047 0x2c9c3e840778156 0x1f7403b87cf001a) (w 0x238211cc0230456 0x1a3453a4205840a 0x8bc2f182610cbe 0x8a4675890303d2)) (q (w 0x1f5c03a8239030e 0x1ea403b87cf0f8e 0x1f3411587dd0156 0x8a11cc37f00ef) (w 0x17c43e84361884e 0xd84146836981d2 0xd8605587c7030e 0xd842c383691981))) (q (q (w 0x14dc05587c7030e 0x8e43ea822b0fba 0x1ea403b87e10c86 0x14c0d140778046) (w 0x1f3473181dc8347 0x1f1c3ea802309aa 0x8ac3ee80ab0fa2 0xd8631485f10473)) (q (w 0x165449f8d611be1 0x2ac42b28b4b0b2e 0x153c66285cf0c06 0x1dc2d687c90fae) (w 0x1f1c3e782ed0faa 0xda605583610fc2 0x94c47f814b0e71 0x1dc05587c7045a))))) (q (q (q (q (w 0x2cac4f386bc86ef 0x180c5a5814b15e6 0xde4486442785da 0x13b226bc709096a) (w 0x1adc35682470582 0x165c2ca842709ae 0x180c558889f1696 0x1f341b486490fbe)) (q (w 0x8c26a87c90fae 0x1f5403b81a50b5a 0x1f3c1bb843505da 0x1f8405580390f8e) (w 0x2774695436986c2 0x239407487df1562 0x1f1c11587dd0fa2 0x138445b44278156))) (q (q (w 0x161c55887df0c92 0x109c01c83690f9e 0x1f541b087e105da 0xd8605580230f8e) (w 0xe41bb83b30559 0xd842a4802311ca 0x8e11587dd00ee 0x178c0728bbb1cb1)) (q (w 0x23fc481828d01fe 0x2b445a481b30436 0x245a0d9c3c905da 0x72c588848508e6) (w 0x72c0d987cc8397 0x2ac45a5889f0792 0x256c3e880390f9e 0xbb401187df0c06)))) (q (q (q (w 0x16b43e387c90fae 0xd842a485130156 0x8e1b0837f00ee 0x358a03bc06d06e5) (w 0xfac63f41b381ca 0x7542e08d6f087a 0x15a411f85db0c0a 0x35fc30a41cb92de)) (q (w 0x8e2156c3eb0ace 0x16ea11cc7e10bde 0x2c321b0c61503d6 0x8e21b4c75712f6) (w 0x7bc2b94239919a 0xf8c2c785b90b7e 0x11d455e8cdb0e2e 0x107c20e83a10656))) (q (q (w 0x148a1bbc0e101ca 0x1f544018631050a 0xddc2ed85df0bea 0x1f6c3e487d712f6) (w 0x8e447280390f9e 0x38543e680ab0f8e 0x8c11587dd0fbe 0x239401c87cf06d2)) (q (w 0x8ac3ee87df0472 0x342461f40398eae 0x203c311422b81d2 0x8e405587c70072) (w 0x107a011c0230fb6 0x2e743b14039904e 0x17bc42840ab909e 0xda61e185208473)))))))) (q (q (q (q (q (q (w 0xdde24b849f16a5 0x18321bfc3a11311 0x2cea213c2ed030e 0x3845c744d781ae) (w 0x15be6a9824c89c3 0x2bba2b9c65b12ed 0x15bc59880c3157a 0x9da2b7c075028a)) (q (w 0x1924476460d9786 0x19fc11a898c8ce3 0x1ce63bc8a788d6f 0x212a310c2630c41) (w 0x1faa3abc85b06c6 0x4040d64779933a 0x38407288af043a 0x61c4908d0305e2))) (q (q (w 0x62c4d282208f53 0x86617982190b2e 0x211a110c3d91579 0x2bda3e3c00701d6) (w 0xe8c5c247c98586 0x34c20d87990c32 0x11ec3ec8a170bb6 0x85c70543a384b6)) (q (w 0x1f3612d88bd0516 0x9c1cd80e51a41 0x139c0868411081e 0x27644dd89d7020e) (w 0x1f3e0a2847d018e 0x28743b647d18eda 0x37c420e47d39116 0x1f5e16b82588fab)))) (q (q (q (w 0x21323edccd90ec5 0x1d823eec85d001a 0xa423efc763001a 0x2102028c05300a2) (w 0x2ae23f0c851001a 0x7d41394803910e 0x209e16a8259101f 0xe7c1fd8c670ae1)) (q (w 0x22ae23d895c87f7 0x214245acc9d0925 0x238c42745178a2e 0x23360a78a18918f) (w 0x23861218a650eb1 0x22da471c9c90eb1 0x380c39d48e595da 0xad44c78b3091db))) (q (q (w 0x350a495c7e7056b 0x238c3f4494d8192 0x229e15e88a691c7 0x19845268de31ce1) (w 0x9bc05d8ccc92bb 0x6e60dc89ae92ef 0x21a24bdccd90ec9 0x3ac42749898aa6)) (q (w 0x276e5b18bde93af 0x1d8a4eec2cf0d59 0x1b8a4f5c76101d6 0x2ec08084031576) (w 0x286665f875893e7 0x9fa0b9c0cf02e5 0x129c7464a2981ae 0xb5c2418618894f))))) (q (q (q (q (w 0x50c168894a9463 0x15b62b6861894a3 0x1ada531c2e71b6d 0x8fc30c8b110ace) (w 0xb2c0dc8a1694cf 0x275c41f41b988f6 0xa24310828c93af 0x1d92310c281000a)) (q (w 0xb544f44a7585a2 0x27a61368281000a 0x29ee1f8871d0ec5 0x1f0a553ca710ea9) (w 0xb443b14ac99bce 0x6c00b81d295b7 0x2b9e30488c883a7 0x2b4459a8b151951))) (q (q (w 0xa040028b2b149a 0x3b433c4aed85da 0xa0400285e304c6 0x38a4072835e81db) (w 0x2bf65e2876495ef 0xc8257fcbc50ec5 0x2ce5e584690166 0x10aa234c4830ec5)) (q (w 0x27a414540b38166 0xb2c61249e984b6 0xb5419686149607 0xa6614c8022865b) (w 0x16ec2e0839d03b1 0x23b647687f48b83 0x1f12583c1431bdd 0xb9c4ff4b1f8bce)))) (q (q (q (w 0x3ac55387c293ff 0x2c9e57c85be954f 0x3082337cb0b0cdd 0x32408444d389a6) (w 0x13243e24b0b80da 0x62c0c686bc9677 0x1af665f8754831b 0x162453c81930d99)) (q (w 0xbcc01b419381d2 0x2ac43ca83010966 0x2d16301805d150e 0x2e9a5acc0c31579) (w 0x2c3da4b838bea 0x24bc0484b858f66 0x2e1e2fb8042925f 0x32244dd8b9309cd))) (q (q (w 0x10a4ddc75508fa 0x2bc3de40438bf2 0xab424740af8d5a 0x2e262ed8413135a) (w 0xcf425bc0cf096d 0xc145c4843f087a 0x3594201810b0286 0x1a9c37c87050d36)) (q (w 0x3426a81cb1b72 0x17a43e0845103b6 0x1efc3dd87ad0a26 0xbb417387b501d2) (w 0x1b443db41cb85d6 0x177c2098b170f4a 0x3ae41a08a9f0882 0x1eec3d681cb0f72)))))) (q (q (q (q (q (w 0xbb43da80e90f7e 0x1b4656488fc8397 0x289a338c4050ce1 0x1f0c2f586bd0bce) (w 0x1e96255871e8d7b 0x1eaa58bc2cb142d 0x27cc0854b899862 0x11bc27149f3820e)) (q (w 0x2c9e2c88b269717 0x28dc161825d12ed 0x392c18949778c06 0x220400388429723) (w 0xd0429a86cc9727 0x2e5e0fa8aaa8d9b 0x2e6e0a180c519f5 0xc545cc81e91bb5))) (q (q (w 0x273a5cec2c70a0e 0x6d433949cf880e 0x184c36782a70b5e 0x332437186e70c2e) (w 0xf3c2588c9b0dbe 0x180c2c885890a76 0x164434c8036836b 0xdc1f8823a854f)) (q (w 0xfac1b946e78cfe 0xb140da437f86fe 0xf3c2c886e7038e 0x1d8a0dac4b1095a) (w 0x8433042c585ae 0x43409a80e501c2 0x860a18033020e 0xc3c11a82af03a1)))) (q (q (q (w 0x4c4609802114ca 0x8a010c2d10286 0x9e4011413582de 0x9e613e802282df) (w 0x8a13ec2950045 0x9dc011427f84fe 0x36e13380da84ef 0x8a06bc0d70045)) (q (w 0xa4c011427584ea 0xa5616e80228527 0x8a0bac1750045 0x99c14e417982f2) (w 0xb764de8022853b 0x8a2c8ca3f0045 0x290401146e79252 0x26f656580229253))) (q (q (w 0x8a51fcb710045 0x2b7401140b18162 0x36606c80229483 0x8a565cdf70045) (w 0x27dc011427b84f6 0x1316262802293ef 0x8a0aec15d0045 0x99c0d34add9c3e)) (q (w 0x13362668022834f 0x8a2b0c5610045 0x2eac011417b82f6 0x2ea61338c4a96e3) (w 0x8125d5cbaf0045 0x1834011420584ce 0x1836514802284cf 0x26d2011c4d70045))))) (q (q (q (q (w 0x2102013c027004a 0x232226bc8490bd2 0x180c318889f0792 0x1bc43708370936b) (w 0x2eb655e81089453 0x20aa5d7c6890fbd 0x365c1394bb19176 0x5941394bb381a6)) (q (w 0x2f0e0398934976b 0x151c0b18bb10f69 0x214419a80f50a22 0x2a1c54e85650b62) (w 0x22ba5a9cb5304b2 0xea428648af85e2 0x189a1d4c5770bae 0x2be454746278192))) (q (q (w 0x333c2dd87bd054a 0xc045438ab104b2 0x3ac4284a8f8c06 0x111c25c4bb189ae) (w 0x277616089dc8973 0x2f2e2b484331b55 0x2baa36ec0b90db9 0x29f25e8c6dd103a)) (q (w 0x147c1308775015e 0x2ac42cb828d0512 0x4a057c535113e 0x261a5eac76108c6) (w 0x2f6647e8259019e 0x20044218a810ec1 0x1a6c56184029503 0x3a4400810b1502)))) (q (q (w 0x2a064148907107a 0x61c42085431ae9 0x20f425680e9178e 0x14ac2204a819502) (w 0x48c3ef4441978e 0x1684425810b18d6 0x3a475880751082 0x20a4540883f107a)) (q (w 0x64e29781928a57 0xdc49f848b0fbd 0xbc425984b1155e 0x14b44ad844105e6) (w 0x3a426a88011086 0x211c30181931082 0x5a1907a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4575337522465568620572),(2,1491011),(3,139102516093015),(5,66527433515093),(6,123703179010133),(8,119860593524869),(9,4161241117),(11,119860593524871),(13,119860593524883),(14,80273342496796),(15,277330607474187983474303238160),(16,311998673001220379237113110548),(17,9298118361792853803060),(19,382835106726879237),(20,1116993323036344440),(24,67798659899040244571357978239244173341),(25,14905478176593353826336),(26,80273342496881),(27,1416267480067650652310865052586768851905495086),(28,262468980880201815603684622340),(29,13221855373),(30,2150098844208105591415719610859524),(31,127557577244821),(33,1144032514126897192),(40,855785096552194183),(42,999917878961578119),(44,15436669071),(45,999917878961823879),(46,69826371084375),(47,7305658333200229924999),(51,3837251556495415623687),(55,47832312905757),(56,92368640671764),(59,468418346611146757),(63,131948576833633),(64,77380661434357071498453024),(65,1044929682556952708),(67,8389115933),(68,9445872500154771120212),(70,53330475188253),(71,835651),(72,1819524075560099884),(73,77380661380308926557970608),(74,468430990323638319),(76,4685981958661636407358),(78,1139543212715417820),(79,139649050722388),(81,139104395993308),(84,468426593351049284),(85,1008923970584100949),(86,887266307572621385),(87,1416267481397000367316132224252052124035547158),(88,7933059301438864654364),(89,549711876443434445572976844934),(90,102814404739219),(95,309514329667076999896671682592),(96,50583239565331),(103,68725852823612),(107,117107988783156),(108,959367337286344756),(109,81923415244853),(110,1966243),(117,16979255381),(118,1764777631509220854799904452812804),(121,1144032512986611838),(122,1062977070039736526),(126,2147663877),(135,436895898267099168),(137,1044962115666501687),(139,97926828689894800309157892),(140,1139534415213011077),(142,34088954470432),(143,1315084628981489668),(144,21104030014093391627327606410210394158),(145,572025874367619093),(147,8523726907),(149,1153061707439792191),(150,2292174755704676234238832385720349),(153,508960089374457885),(154,95119098552372),(155,633900261816929527804703006813),(156,563017029805056045),(160,38387859362267956112711720),(163,100061397188631),(170,572025879736934462),(171,105015642783906),(172,15089819494550314680328),(173,563009333156831302),(174,139103791587380),(180,1315075283132653572),(181,1315079681179164676),(182,1315079681447600132),(183,103366442385460),(185,309514329777703414545927897117),(186,11342749748),(188,11611185204),(189,72544109425483742585077812),(190,8154118479801356361781),(198,2150190459327278751542655389589525),(199,5963300801718105542842176212631558),(200,10847144907794660253702),(201,38387896323316145659240503),(202,10847144912193109417990),(205,38387859393796452441759781),(208,1035923583082487942),(209,1035927981531652233),(211,139103723774005),(212,270245116848013317),(217,40135865565191),(218,95044101796695189618464445267295097648433326889345065),(219,136347495604245),(220,1044903839536947253),(228,88255421988844984502124548),(229,4868315635537180775168163608715304),(230,136351723798648),(231,4685950429614880497685),(232,38085074311363111413989420),(233,131956026753228),(234,67625804152854),(235,508967238012370985),(236,279808000370424893023302664236),(237,136355549347945),(238,38085000704551694606344247),(239,47832446869511),(240,6198669005453101695005),(241,262474118076930293647676858374),(242,102266259734690),(249,140199007273000),(256,8560172045896539406396),(258,77380587593332082768937013),(259,62870636653088118829883534),(260,4686036006805034360880),(262,1035883995227136040),(268,4685941425712012869679),(270,30240126828564),(272,14647012062340917231639),(273,105016045478050),(275,8191183131675536392342),(276,463910897484898340),(277,572018181410316326),(284,140202094674006),(285,4612194969170645196841),(286,7181353014),(290,68727060275217),(292,4686035998007800537120),(294,8032148671856153204924616953561117),(298,31434026881047496004640776),(299,26297235971934075337547784),(300,69827377856572),(306,131956831363177),(307,70125704383946569150660660),(314,103916265185332),(315,846777896022474804),(316,101166076821556),(317,103366442254388),(318,136901614297140),(319,103365100077108),(321,16912310364),(327,89618654371945),(329,101717107875892),(330,139100906020916),(332,136901614182452),(333,101717040758837),(334,136351858475061),(336,32038969464750270773895174),(339,778601281187753867135504728365567408008389164016702251049),(340,16912310325),(342,37783433377475084505653281),(345,563012079385419817),(346,819701866325000233),(347,1080990362527146057),(348,4612122917074501124125),(351,572015433302335517),(354,963839045505884213),(361,3557064723),(364,262472608211103519600257024055),(365,307041168527758110209454997532),(366,101166680801332),(367,9334710100518767632471),(368,139102583545977),(378,4169459615997910327369),(379,1143983581094977621),(380,131949516365852),(381,436895897998499881),(383,8456593494),(384,4612235519711716900941),(389,563017030140936269),(392,18610672720312785016853357643666948105),(395,80273342496835),(396,15089819498399343763488),(398,4464607518428148318249),(400,887298196832829572),(401,896305396087570564),(404,89160972718468832767918086),(406,563017027187785773),(407,122105677222650005162295325),(408,1459208065542299652),(409,1459212463857246212),(411,262463237892195274617109348374),(412,116561924366468),(421,56630687752199),(422,563012081533165641),(423,12027736546106405347334),(424,807168341448901064183173947460),(427,14647043593585756995604),(428,468425493705203782),(429,33539064520726),(430,83021651173429),(431,122406432757871135072337926),(432,37783433377478385121165357),(433,138546787311701),(436,4058752127208774164559),(442,12839492374438441771036),(443,9335065932723589333078),(447,37783433377475084505653256),(448,1013431426489106504),(451,15053020595190753755202),(453,923326993851793540),(455,38387564205356126590017591),(456,932334193106534532),(457,4685981958661636341798),(458,986377388634980484),(459,119860593524899),(465,309518863323345474196097916981),(468,9445818460806594298020),(469,468430991934496847),(470,15570968781),(471,5839167560),(473,9335137996365679403184),(474,56631157776391),(475,11006746693),(476,563003285440143392),(483,38387453479846891496267846),(485,34088551882759),(486,117653515968533),(487,572019280922140745),(488,30240126607365),(490,9150661540731674001528),(491,1405099412452998472800808536927540671334957074),(492,30240126795781),(494,9445872508942676639776),(502,9335137998564702724284),(505,436900845800652817),(506,6308945939),(507,126451958226972),(508,279806487847933670800211755014),(509,33853944704252141176717328),(513,1787969188669833225),(517,4685968447862754230310),(524,2535563670042060123991865133703200),(528,1135039063399170237),(530,119989724897865631441428550),(531,572017632728244265),(535,69827377422365),(537,1319612968828518444),(539,633893310382759229058416877628),(544,70126220505419381507285014),(545,20605326109423714648438051064108302364),(548,558512880086581315),(549,20771337580030681127413450389388836868),(557,2576128489248662461534013315137540),(558,544994385696464934),(561,116556621840445),(562,1080933736537448515),(563,66498890031568347739004998),(564,963839046244343894),(566,138555176239228),(568,1044903837657636884),(585,2515281262251981731506388558430236),(595,53332421566486),(603,105785658358789363949223996),(604,8302025744948517314766),(606,9408956494009484279928),(610,136903426121780),(614,9445872497402972487732),(616,57179504140296),(617,9408771827179080302737),(619,116556286443604),(620,418881500093194260),(624,17614360195764928077450771906454282244),(628,33249297426088228964261943),(629,15503483004),(630,69823015346224),(631,572019281995743291),(632,8302025743299115614368),(633,12684083232),(635,8302025743848468381841),(640,26106183779),(642,77380144799408472895103136),(643,7315234848),(651,1139537163924217958),(652,14905541237437054664757),(653,76170812710020874381303895),(654,30575955898485086412284305518407376966),(660,9445881507353825247377),(661,596751784288894186093841670185),(674,76773504727881966607212585),(677,572019281593294921),(681,138555177050236),(683,544994385696727110),(686,2535603291981519605144082547425326),(688,990910679572701236),(689,554003234286264358),(693,1824004582758588422),(694,563000536124063789),(695,2576128494387740951589298096119837),(696,1639371844329504812),(697,1416251145350639387828178981908067832138088452),(702,2150098843603716459575852614696964),(704,29140346839060),(706,1135039063399170220),(710,4169432591651031081001),(712,1135012121807061044),(716,1639371844329447468),(717,13503584177088541343790),(718,13503584176538181550126),(720,39881403945610712381577944146182307895),(721,1085469776657268881),(722,138553968263222),(724,117108928127037),(725,1144045712428351662),(729,4685981958110806876222),(730,802219301633099083632540696625),(734,34156139369251540314693640),(736,18777536198221792527885992874081648684),(737,126458266435638),(738,1148541614803345562),(741,4169428084752600719433),(744,2150173131189781296628164591108116),(766,9372062951427111821353),(767,4685941425713019543593),(774,959370085729984564),(782,311994441502579288907440308268),(784,32038821863774984626946052),(785,572025879736582199),(787,29140413915141),(789,968354193227153462),(793,4686036000755170132021),(796,495453140528324615),(800,8855400972983868850193),(808,32039928803546090067722269),(810,436899747228983351),(811,1751936540138848260),(812,2576175538829649021644577033158685),(813,1787965337157812228),(814,6509723656),(815,1751958533056086060),(816,1823994134176776196),(817,3318039),(818,1842008532686258180),(819,81919790981188),(820,178283314408939000453610389508),(821,25994598643619853163036692),(822,563003284902903825),(823,34155991687203214269472790),(824,9335137992517187469517),(825,97926828689898649003040838),(826,68725986992208),(827,3252501),(828,207993875794555023565875363844),(829,3252503),(830,25994340335139282386731012),(831,262470492037476332793191841836),(832,10773137257317103992836),(833,2875675),(834,62126098341920),(836,68725181480989),(837,262465353659940037060821401609),(839,3252517),(840,572010484829167636),(842,3350821),(843,3186983),(844,11602063196715025114069401093593003812393968918569),(845,3252519),(846,9335034403677772824780),(847,9445746396616225120416),(848,3350823),(849,1769972931565568044),(850,314474553042897657137050665020),(851,1783483730447679532),(852,69827176136751),(853,1819512527466643500),(854,1842030525603495980),(856,15089828501748629897236),(857,33539064520742),(859,2211045117290069552543043582042156),(860,14352044320389790793794),(861,819723857497333813),(862,1135044006570106920),(863,14794766178158820032578),(864,572010485097168925),(865,9445872500154771898583),(866,121503618965577),(867,1008872844031746144),(868,1010196855158174857030407831584),(869,2150175607069896720341715711574025),(870,4686017986907825840183),(871,3252549),(872,9297915687714389983272),(873,3318085),(876,3252551),(877,3318087),(878,47830903529491),(879,14942340130748496445506),(880,69827377619015),(881,14610298737421724516418),(882,27381252195),(883,1139514621251829812),(884,12281626691),(885,170159960956102632503596892908264974991378),(886,68722496970784),(887,3318097),(888,69827377635407),(889,68725986664489),(891,1116961435118379090),(892,3318109),(893,1117016417612955768),(894,314470926228392185669124931588),(896,2576175536713622981926657091674158),(897,139652406165558),(898,3318111),(899,80273342496875),(901,562979093835259945),(902,22542136090629),(903,9372080965826292457557),(904,18777495556639118822869405936793083910),(906,954843394345042004),(910,68725986951197),(911,436900846203641888),(912,1134987379439861884),(915,1143994578694602878),(916,131951194325124),(917,963850593599782998),(918,819735405523927094),(919,1035908187637710950),(920,1008886589873487968),(921,29139809861637),(922,657604719426961424),(924,4685981958661636603974),(926,140204713058524),(927,1013428127954141332),(932,468430991934283783),(936,8214690355266556165292224770646037),(937,1121476580557750326),(939,138552828133500),(942,80273342496840),(949,572019282331631663),(954,4686036001855420047430),(956,7896026165962896482324),(957,5387052824449145184297),(958,468430992672546863),(960,32039928803546090067722260),(961,1013430876867567812),(962,1013428677710028948),(963,572017632124526614),(964,6198664521646495924264),(966,17046528094),(968,9445746396066469290144),(969,4685981958111545188425),(970,69826370822199),(971,2535563672762512274618840083185730),(972,563000534513369133),(973,121504558719036),(974,92367365849128),(975,572025879535558743),(978,436896997912944672),(980,314468810350093051878288302121),(983,2150098844208105591415721020260358),(990,68726725271643),(995,1139542655241158743),(996,68725651234869),(997,1117012568181407864),(998,17614360195764928077464281604348329988),(999,3911146639523953696797),(1000,72539681724985153941946423),(1001,1135039055009685557),(1002,20771337580031890126993015319470374932),(1003,572025879400980509),(1004,563017030140862524),(1005,963839045506080821),(1006,9371959417022582866041),(1007,1013427578130604060),(1008,8486515701484524347494),(1009,391853303446970400),(1010,20771459326483900381411281915747876908),(1017,4169432579004164341805),(1023,2150168177918503742550628840783876),(1025,144297005627682157265778081338262139756562),(1027,53332018634781),(1029,9194176532),(1031,490925348289355796),(1032,30239724142614),(1033,14647097636781151133702),(1034,77380144799411771899838671),(1035,544975691784421417),(1037,62128917282889),(1039,1116972980930379896),(1041,139104395534500),(1043,572025875709927444),(1049,47831507435527),(1058,32038969469258819210313750),(1066,7932757550916841234487),(1073,508963938873499696),(1079,131949516382249),(1085,468418346611146793),(1087,8892267504412428337297),(1089,4169459613796068098093),(1091,468412297619251205),(1098,463922444504809545),(1099,5387052824449413554269),(1100,8855473083358559150134),(1101,136347495407669),(1102,46732801212438),(1103,69827377741886),(1104,4685936918815998140457),(1105,972894630654484501),(1106,1139528367697477686),(1107,5704736821),(1108,10773281375254831497220),(1109,116556621946973),(1110,463922444504735766),(1111,21103644531930654356122563617545666566),(1112,47832447057940),(1113,572024230469492798),(1114,168797668231356120405593561662920270807068),(1115,140754468872412),(1116,136347495071752),(1117,544975690307805220),(1118,34088551882774),(1119,572010483016982557),(1120,32988906012701),(1121,4575283464424686731308),(1122,4685981958111478079561),(1123,1139533865389334624),(1124,262472306053458114634320543810),(1125,1148557009039925468),(1126,6715177854912615227446),(1127,4464621033075656753200),(1128,572010484829167671),(1129,16711442558),(1130,954832948380311636),(1131,572013783632502857),(1132,10323037385189039406528903849940698339921562222596),(1133,626454483561356895021456293920),(1134,3557007382),(1135,16711139414),(1136,819723859241910313),(1137,7822239195716244652073),(1138,1153060609002889428),(1139,455617247499208736162452267081),(1140,69825498669118),(1141,9335137999664684212432),(1142,1080963975791214646),(1143,382843355748802580),(1144,1148557008301629628),(1145,37782510801541033137176588),(1146,572025878662783005),(1147,62126568054816),(1148,572019278774345760),(1149,15570600045),(1150,69827377725500),(1151,69822679744544),(1152,1116961435118608425),(1153,69822679760934),(1154,69827377725493),(1155,116554742792225),(1156,32989040255012),(1157,5839020054),(1158,8275532637153536919841301003255852),(1159,2150148367250544283765036835766278),(1160,508960090515644448),(1161,4685981954812271992864),(1162,80273342496801),(1163,2271904730338006202848682145497134),(1164,887266306565939270),(1165,69825498636343),(1166,508960090381426717),(1167,807170154911494033511581073480),(1168,34088551882790),(1169,563003284903239712),(1170,17614360195764021198591594200123359236),(1171,262470492258846274375257702404),(1172,101165002956852),(1173,100061262823465),(1174,633902377325937933076073472041),(1175,122106193817080500637368352),(1176,136901412503606),(1177,468430990793498671),(1178,29139004432392),(1179,76774980719648480066453646),(1180,1044925281893040220),(1181,32039928803546089866297350),(1182,9194176534),(1183,69827377856604),(1184,69822679785510),(1185,139104396042404),(1186,1116958681037275156),(1187,69822679752751),(1188,91817744195634),(1189,62126433837088),(1190,262470492037476332792856092678),(1191,69825498677335),(1192,68725986992181),(1193,508960090381426720),(1194,6510067772),(1195,4169432588350818648072),(1196,463918594536169513),(1197,8560329651539981877303),(1198,2576128482901322207637952239026180),(1199,633902372972501819284898897942),(1200,68723033899040),(1201,657599221734547517),(1202,51133398310982),(1203,51682885550135),(1204,30240126844950),(1205,572010484829044791),(1206,72542264363739312596639814),(1207,68727664943149),(1208,29139205857288),(1209,508946893288841254),(1210,1121476580557750398),(1211,314474553079610977659002355718),(1212,139646432878613),(1213,1008875042450874421),(1214,1134976933408022583),(1215,68725181440053),(1216,572019281593032745),(1217,138552894521398),(1218,47834460635191),(1219,2211045119104011747347490360803356),(1220,138555176222816),(1221,572024227046481952),(1222,277331515939624790701357154348),(1223,100061262823445),(1224,100062068129825),(1225,9150593932853005426708),(1226,14362001441),(1227,50583239688245),(1228,544979540276461609),(1229,553977392339886100),(1230,32989040254996),(1231,68723168157716),(1232,563003285440167968),(1233,544997683828957251),(1234,468430989786751023),(1235,563009333223923732),(1236,463918595274473513),(1237,9371594577066536345673),(1238,68725651431484),(1239,563000536661000252),(1240,1157562001888608368),(1241,139646433239073),(1242,2576175536713659888931101622157374),(1243,508963386433019940),(1244,9335047913926496157736),(1245,6198542904664407736352),(1246,103365099290645),(1247,68723637747741),(1248,1315075283132653589),(1249,3837206520499544596488),(1250,69826370789398),(1251,5704491016),(1252,436895897998401565),(1253,262474118076966323544475885574),(1254,92368641007625),(1255,8302016734450324480084),(1256,15839592611),(1257,1044924732271468604),(1258,436895898602676297),(1259,1139533865390080096),(1260,436895898602283028),(1261,2576145826152753955805151369797664),(1262,1842040974185308206),(1263,4161142813),(1264,100061397295158),(1265,138550679412790),(1266,563003286044188704),(1267,40135865663495),(1268,2535563660369472862852026797801476),(1269,139102583947292),(1270,122406174453914507237548038),(1271,46732935602205),(1272,963817604961984565),(1273,17614238560737193540185532362572169238),(1274,819708464737198134),(1275,1044951674131873844),(1276,38387896282777701094899756),(1277,131948911960085),(1278,29139205685253),(1279,1751958533391704108),(1280,24741763350557),(1281,116553870188597),(1282,117653516034101),(1283,118761550749717),(1284,16711139382),(1285,68727060627497),(1286,77380660763244850986950711),(1287,127557644353669),(1288,47833453879334),(1289,6510051376),(1290,572010485164728352),(1291,563000534983155732),(1292,819723858168496182),(1293,68723033915421),(1294,68725986730013),(1295,40134791921671),(1296,1143983582973714485),(1297,436889299586457629),(1298,120960574455941),(1299,9371909852130196578344),(1300,4686036001855554265096),(1301,16980148387),(1302,69827176546359),(1303,140204376522806),(1304,563009333559205917),(1305,117654254436385),(1306,563000536660680724),(1307,563017031214342189),(1308,311992929939422362203222278210),(1309,9371981886633818906665),(1310,50583239294995),(1311,959348643239198748),(1312,990910679572586548),(1313,16912982191),(1314,4612194978516493926429),(1315,1842008535035191302),(1316,17046683681),(1317,831929559901807477600748306448),(1318,69822142816288),(1319,15570935971),(1320,68727060373533),(1321,9445881516150522241214),(1322,1139528367697362984),(1323,47832447033364),(1324,1842034377115516977),(1325,468414496642506790),(1326,123151745196053),(1327,15033172001),(1328,81918515552288),(1329,68723436609568),(1330,8389001245),(1331,2535581006945266124999621146542129),(1332,563009331076177940),(1333,562997787881807901),(1334,495453140528291910),(1335,4058752127208035762198),(1336,68725315903517),(1337,4169432575156477370376),(1338,123153691705405),(1339,8892267488468502978696),(1340,572024230469492830),(1341,7895769475630026637385),(1342,314470321470415540720478142508),(1343,31435871762645741338026025),(1345,68723033800733),(1346,1139547059529613432),(1347,69827377872990),(1348,77380144799411771631329440),(1349,8302030245798761267240),(1350,4169459613797343174701),(1351,314474553079809162984198832194),(1352,1143983582973763637),(1353,14429741182),(1354,572025877857533981),(1355,126451958226985),(1356,8892371094902989766861),(1357,140754468872380),(1358,572025879736934494),(1359,463918595878494230),(1360,4058752127208035786790),(1361,563012082002665501),(1362,4685981958109867147281),(1363,92364815900712),(1364,455617247499249269109257125975),(1365,4686017992406793510960),(1366,1139534415280119956),(1367,309519165997544756919495245870),(1368,69827377872958),(1369,138553900974141),(1370,16912023613),(1371,131949516365865),(1372,2150190453584585897409895756611588),(1373,436896997912944662),(1374,1787965339640979460),(1375,123314603042287727034376258),(1376,2211045118801780238390740591689772),(1378,31434395847458016482033672),(1379,62129588469808),(1380,138549739888680),(1381,103366375317556),(1382,37480722203628425615786028),(1383,572010485164662857),(1384,4161200147),(1385,69822679760918),(1386,572010485097603104),(1387,69825498415159),(1388,391851654649405462),(1389,117656133484605),(1390,139104395534388),(1391,1823994134915096582),(1392,68722228437009),(1393,572019281995833361),(1394,17114095670),(1395,2576170584953502769928000296812610),(1396,508960090381459488),(1397,119989097627480888594112530),(1398,314474552821442126820361445408),(1399,40134926139414),(1400,16912310332),(1401,4899110929),(1402,8389484636),(1403,17613751723477725221684742364699222034),(1404,69827176046639),(1405,1761347),(1406,123151745212469),(1407,117653515984949),(1408,9999482888),(1409,572025875844210720),(1410,2271892347914856037619194541916176),(1411,1179681),(1412,68726725238869),(1413,40135731363845),(1414,1946337300),(1415,68725651152941),(1416,8389361723),(1417,468430992672219143),(1418,46731995906053),(1419,68725651185684),(1420,34088887181333),(1421,8032148671856153285989410246230045),(1422,88859811125191751070040070),(1423,136900472979496),(1424,8523702366),(1425,69825297080375),(1426,8523595835),(1427,4686022496006152257583),(1428,572024229395554336),(1429,69827377455136),(1430,207994783005536658841307095046),(1431,108312969494662),(1432,40134926139412),(1433,468427692459982865),(1434,30239321489415),(1435,468396903785209861),(1436,110016861820450415651160108),(1437,1013432522980180008),(1438,972895727079120967),(1439,572024229395554366),(1440,69826370846779),(1441,10939441173),(1442,172884213875455542811561539075575671963703),(1443,153825244228816647603386832240816404578352),(1444,33854018585804027250196524),(1445,68727664525357),(1446,68725651497020),(1447,1819512527466668073),(1448,69822209974304),(1449,296761785124608901901661215273974655270972),(1450,136347831435325),(1451,572025878461538351),(1452,14647012062339306545173),(1453,9150598491986426708088),(1454,1139532216055480416),(1455,563003286043754525),(1456,1013423728363749521),(1457,122408425186410819356295234),(1458,119688342092277903713206338),(1459,1139547610023633084),(1460,14905478176593488027680),(1461,52232909922372),(1462,1135033558257049705),(1463,9297978721614351212598),(1464,132506721820724),(1465,13429720619805472890917),(1466,1035927977974374454),(1467,1842020080779714564),(1468,6493974569610130817159),(1469,8388976657),(1470,47833655017479),(1471,77379554490089513927573649),(1472,69827377520690),(1473,118208775266409),(1474,7896161319035788394536),(1475,1144041310219919400),(1476,6715371517395052773416),(1477,563003286044237856),(1478,56628540227631),(1479,17614360195764928077450771906454241284),(1480,38387564205351728073539616),(1481,558512881428783188),(1482,6979977283),(1483,38387859393793699971702821),(1484,68727664902197),(1485,3557138461),(1486,68723033874464),(1487,828762947890700311),(1488,756673463116800040),(1489,508963389319012425),(1490,572019281996005438),(1491,126455112474729),(1492,10000326709),(1493,117110337478708),(1494,14647012062338702442500),(1495,68009973514618287365464124),(1496,9335088446873300566118),(1497,46733271146501),(1498,270245117720600596),(1499,563003285842878496),(1500,68725651120160),(1501,52232909922324),(1502,118761551700173),(1503,5839020087),(1504,5704802357),(1505,40135731421201),(1506,3691421725),(1508,69822679785494),(1509,2535581007852476854415173825634308),(1510,69827377668125),(1511,69824827285557),(1512,119995037722292292319182877),(1513,68725986992195),(1514,116556621840446),(1515,6509740052),(1516,21104029996758301994582019126065594396),(1517,15053034108739421585474),(1518,819723857899986998),(1519,14905541230839514701856),(1520,67074706038837),(1522,69827176570927),(1524,15503483006),(1525,9445881516150320775343),(1527,139104932995292),(1528,727940178971584252433408524294),(1529,37783433377475084505653318),(1530,4058752127208505663561),(1531,495453140528185395),(1533,46732801359901),(1534,1148550411231920273),(1535,9335137992517187502225),(1536,8302034753247350751377),(1538,66525352976425),(1539,8120721449),(1540,563003285440069692),(1542,1153061708313141438),(1546,14429438019),(1548,51682885484599),(1549,14227628085),(1550,5963285945831363350983996258435077),(1553,123153825849411),(1554,69823015346208),(1555,572024227046481959),(1556,436896996301971476),(1557,1139547610023633044),(1559,62126433837085),(1560,69827377741879),(1561,18777455063624665444250617059949461508),(1563,572024230469492791),(1567,51682885427238),(1568,139104396050596),(1569,508960089911697440),(1571,572025879736934455),(1574,40134120751121),(1575,47832447057928),(1576,572025878663061559),(1577,140204713058492),(1581,66528037658665),(1582,1139534415213011092),(1583,1153060609002791125),(1584,123314344747336099095494722),(1585,468430988847120391),(1586,9445872508941871235092),(1589,391853303446970388),(1590,139104932995284),(1591,5839044627),(1592,56630687899667),(1594,4058752127208774099017),(1595,47832446959624),(1596,54432000286740),(1599,311992929976338370547801489474),(1600,76771438557433324471173196),(1601,47832447107091),(1602,563017029335531597),(1604,92364681314325),(1605,1747425245675167748),(1606,20771479616321144268780476713712910342),(1607,508963937866604583),(1608,1139534415213011140),(1610,68727664771117),(1613,2576128491667288936085707345477676),(1614,53332622811168),(1617,252559716987521837668862312452),(1618,12876304794493026664514),(1621,3837386691974174916615),(1624,262460819745340580137078677510),(1625,8389484597),(1626,4169459613798484222000),(1627,16711139430),(1628,1008926177124515936),(1630,14905446626106859135008),(1631,68725987065885),(1633,4058752127205888040982),(1635,14227513365),(1636,2150173130585465956269840052797468),(1640,572004986935435337),(1641,12281954332),(1642,119687567288493311217205314),(1643,13503521126143398363185),(1644,68725181423645),(1647,508966138500735024),(1648,563003285440184340),(1649,572025878663061566),(1650,441403896880578610),(1651,262474119257666047147497807878),(1652,463904850171043881),(1653,4464575966839121977352),(1656,68726724976693),(1657,46732801130504),(1658,144296838723706290810587421937615167987716),(1660,16643981345),(1661,29140078297108),(1662,1842018981268070406),(1665,463901001746030614),(1670,69822948048925),(1673,51682885427219),(1674,468414496642506788),(1675,9482711945103239266344),(1676,68725584339012),(1678,62126568210477),(1679,46733808074805),(1683,68725584339004),(1684,572008833883758630),(1685,47833453936695),(1686,508967238012370989),(1688,1008859095840849940),(1689,139102516781220),(1690,122105418752059091603234853),(1692,33853944816841031409844268),(1693,68723637919792),(1695,6510067760),(1698,68723436593188),(1699,34088820334630),(1700,572024229798355023),(1704,14610330271413866733609),(1706,119989097659022580941733892),(1707,4899127313),(1708,68726724927508),(1710,19663732835),(1711,722988416932649641539545645060),(1712,8389492795),(1714,10847144930335655264275),(1717,468400752277233669),(1718,7181320242),(1720,122105344938054601393897476),(1722,8560329651540653170743),(1723,1008859098793811989),(1725,1639378441399410732),(1728,68726725247027),(1731,4685981958111276752969),(1732,140202765713462),(1734,17113202716),(1737,17113595932),(1742,981897982156013608),(1743,132506990731460),(1746,572024230469156911),(1747,508966138500743209),(1748,807160482324201356930176049158),(1750,10939777126),(1753,855785096552431751),(1754,139104395993301),(1755,68723637968928),(1756,1819512527802261548),(1761,123151745458197),(1762,139646433140757),(1763,1116958685869342761),(1765,1139547610023633080),(1767,1153061708514443439),(1768,16711139400),(1770,727940178971584252433408524311),(1771,68726725247029),(1772,9371513499628188876822),(1775,9297978738109106020405),(1776,14905541230839514759200),(1777,1819512527668027438),(1779,92367365840936),(1781,563000534983155748),(1782,855785096552456327),(1784,2535563671855448907461402672087084),(1786,5192928275054083547768540738543638),(1788,123157584068704),(1789,1116961435118182453),(1790,10773344424549230477316),(1793,7583793169),(1796,12281757724),(1800,6845546524),(1801,572019281995980887),(1805,1008872844031688745),(1809,9150404781666373705748),(1812,1819512527667970077),(1813,9445818456959310561487),(1814,314473646016437503046470615084),(1815,262463237855265752722788368388),(1816,132506990731428),(1817,3763527634444456624148),(1818,4685981960860659482665),(1819,589857),(1822,47831507533831),(1823,53331213230100),(1825,40134926114836),(1826,1143983579483938836),(1827,1035883995092934709),(1828,20605326119331164377463208779991842857),(1831,136904231075936),(1832,819747496996962324),(1837,131956831232041),(1838,756658070021120040),(1843,1080963974248079414),(1844,15570862117),(1845,32989308690452),(1849,4464621033075992297545),(1850,119861063303365),(1851,47833252274185),(1852,136347495342101),(1856,15503179804),(1863,69825095983126),(1864,92368641335345),(1865,391843407708028957),(1869,140204376522854),(1870,136349106503689),(1872,9335174030110970552533),(1874,1153061708514320559),(1878,1153060609002840277),(1880,463918595274367017),(1881,77380660763244850986926135),(1882,8486511133005321936967),(1885,140201960308790),(1887,126450683093025),(1890,436891499951816733),(1892,10939539489),(1895,62871669742819887916654734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610890 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a44ad862d0881 0x1e7c5a244418a8e 0x6d466486169503 0x6d62c786030962) (w 0x10f45918413054d 0xdfc09181b51832 0x180c03a8c6b0216 0x20a4540858f01d2)) (q (w 0x200454084410f66 0x180c0c988411086 0x25ac34c8ce68247 0x12b4671830b094e) (w 0x11043d981850246 0x210c540858f0456 0x64c42080e91002 0x168441f41238c06))) (q (q (w 0x2104091852d1aea 0x180c41e85ad0326 0x21042a481128247 0x14ac3d988290d9a) (w 0x48e41e8123108e 0xfb20c9c2ed17a9 0x327437141b58aea 0x8ae06480ff0cb6)) (q (w 0xd8a153c98310b5 0x2dc13c436381d6 0x111406f8d030212 0x11063ef876e87db) (w 0x185c5cc83a50ae1 0x2ca433f452b8596 0x1a6623d8dd68b43 0x87e10d821f1241)))) (q (q (q (w 0x15ba540ca1d0ec5 0x12ac0b9456f8a82 0x1edc564875509c6 0x177430a41738f6a) (w 0x17842c6803c9587 0x9cc137816502ce 0x128c2ba80f48b1b 0x2d1624e88c68947)) (q (w 0x1e1c370851f122d 0x11bc61f896b1642 0x338c49f82f308fe 0x3a42568281000a) (w 0x11a6234893e922f 0x252a4b5c3cd04e5 0x2e446c4b218576 0x2bac05c86b091b3))) (q (q (w 0x2ddc57580308d63 0x2bae099870d01c6 0x4cc57588d91619 0x10ea46cc70d1c7a) (w 0x12ac2c5834714da 0x12b42c4878694db 0x2bae46e876e8f0f 0x5243d681730f85)) (q (w 0x1f020b9c7b70eaa 0x183c07587890bce 0x120c0b94bc78f6a 0x63a0b9c4d50f86) (w 0x33220c7c6390652 0x284c53287b7001a 0x1eb43dd8e2d03de 0x180c30b8259074a))))) (q (q (q (q (w 0x1e225eaca870b2a 0x44c3d5478986c6 0x1ec25f1c5f70a86 0x141c5604be78682) (w 0x2b240a1861704b2 0x183c3d687bb0eaa 0x2b0617482ef0c06 0x2fb63c48a870966)) (q (w 0x10ec2098de717a9 0x1e245f6862d17ce 0x1ee221dc7890f3a 0xc3a316c43b17c6) (w 0x2ff439b479d925e 0x36e40f9492f96f6 0x190c5298a8b125e 0xb941af879d0f8a))) (q (q (w 0x50c168830f16fa 0x1edc1fa87ad0f76 0x1d543d88789197e 0x24be586875483e7) (w 0x2ee408582130d15 0x50c58889bf14ca 0x1eec05c842d08d6 0x2ab43e187b10f5a)) (q (w 0x24bc3aa8447016e 0xf7c600468b81be 0xc941b7836b139a 0x1f0a497c7b10856) (w 0x24bc235849d0da2 0x2e0c22384450676 0x130c34585f10f8a 0x185c3028a668d17)))) (q (q (q (w 0x1eb43dd8ac914ca 0x1efa497c7550f86 0x2b2449788fd1a2e 0x131c27b84fd08d6) (w 0xeec003840102a6 0x100634587b50f12 0x180c21d8ac113f1 0x190c529443b8f12)) (q (w 0xb9421d87c509ef 0x9140438b7b0f7e 0x1a2c3da87890776 0x100620087550e6e) (w 0x10ee345862d0f69 0x1ee45d3834108cd 0x100454583df0bde 0x1a2c3da843b0f8a))) (q (q (w 0x119c26484f488cf 0x190c2008a8b0f62 0x394221dc43b0f8a 0x74c3c8864d0be6) (w 0x2bcc39b840702a6 0x1c2fd842d016e 0x1ec421d84011516 0x2cea0e9c68b0f6a)) (q (w 0xfd45be835f1bc2 0x50c3d687bb094a 0x2b2412287371802 0x1efc3d881d30eaa) (w 0x1c2008a8b0876 0x74e34587b50f12 0x1f141e7865911f9 0x1efc0e587ab0be6)))))) (q (q (q (q (q (w 0xc3c3d887ad0f76 0x1ed43c481d30286 0x31c40c741cb8d16 0x1ee45d3834109d2) (w 0x190c31b85870b3e 0x7cc252862d0f8a 0xc3c17282130396 0x1d545648a650286)) (q (w 0x1e243d880070f5a 0x1d520c7c68b0f6a 0x1edc003843502e6 0x2cac2d04173831e) (w 0xc5423f846f03de 0x23f45cc814f0d52 0x2e2a0e5c6030596 0x2d5c47441d38952))) (q (q (w 0x1c644c6865f16c6 0x18442b88acf0e26 0xefc65f41f383f2 0x185c30284e70572) (w 0x51433542458906 0x5cc2f887b48573 0xafc2fc87aa87eb 0x5cc3da87550f76)) (q (w 0x63c3db83f50f8a 0x5cc2f587c082e7 0x5cc58f87c0831f 0x12cc177855c87eb) (w 0x29e409386311c26 0x180c0c787b50f5a 0x1f042f487b90b12 0xc941b6440182e6)))) (q (q (q (w 0x1ec44e683410856 0x13e427a815307be 0x63c3da85e90f72 0x5cc3e0864b089a) (w 0x10043df879b06db 0xfd61fa860f1592 0x1cdc3d88aa5163d 0x13e43df81531d22)) (q (w 0x154c323849d06da 0x11342f487b907ea 0x1af21b6c1730f82 0x63c0b987c1178e) (w 0xf721fac36d0f6e 0x1ec446287bf0c8a 0x1af43da85e90f72 0x1f140b987c10292))) (q (q (w 0x1edc0c783f5144e 0x1f121b6c75506da 0x17a43dc8d87178e 0xdb425281730f82) (w 0x63e0c787b50f62 0x26e41e983db0b99 0xdb42a68575116e 0x1f040c787bf0c8a)) (q (w 0x17b45c4418f82e6 0x63c3e1836d094a 0x13243e281730f82 0x63c35e87b706da) (w 0x18d20b9c1730f82 0x1ed42c486290086 0x63e0b987b306c6 0x39aa1b6c04f1961))))) (q (q (q (q (w 0x7e418643d3857a 0x1d521edc23f0b76 0x2a740c743dd811a 0x5cc72e87b2831f) (w 0x1eec6f886d087eb 0x1f0c0b987b30f5a 0x10045d08c948803 0xba417787c30c06)) (q (w 0x2a1c2ca81730f66 0x1eda200c7c3113e 0x10042ba83f5013a 0x7ca04ec18f0f7e) (w 0x11ec49f830b054a 0x63e301889f0fb2 0x7ce0b985f114a9 0x1ecc3aa8ac903c1))) (q (q (w 0x7cc0f0c7c302e6 0x19fc6f88b4c83e7 0xfd60f987c48617 0x334579409d813a) (w 0x3342388d1e8803 0x100c08644078596 0x5cc2fa8b848877 0x119e3dc85e90f82)) (q (w 0x11c612c85690615 0x1ee42f481db08cd 0x89426641db813a 0x19241d988eb040a) (w 0x26ea102c543075a 0xce410287b7029e 0x15d44a18d9f0082 0x5cc3d987b10eee)))) (q (q (q (w 0x10604e87b903b6 0x1f143148b87113d 0x1ee402087c30bde 0xefc4864041813a) (w 0x76e1f88e72813b 0x206a102c3e30b71 0x1eb43dd86ad18c2 0x32d2112c1730f66)) (q (w 0x16242988225047e 0x1a8a112c4af0f72 0x1bfc2df85b903de 0x1eec46484b507d6) (w 0x162429884350f5a 0x1046448bba875b 0xeb41d9c1730f66 0x17d43dc8041044a))) (q (q (w 0x16e42b28508844b 0x89405483e3064a 0x14c42d680410aaa 0x17ac2fa87b90b12) (w 0x1ee42c48126844b 0x2c9c6478562875b 0x162429883f108cf 0x162423344838f72)) (q (w 0xfac1d988c888cf 0x1eb43dd8467077e 0x120c3dc8531086a 0x1042fa83ad044a) (w 0x189415d83dc844b 0xc3a021c6290086 0x15d4021411d823a 0x3192021c2250f7e))))))) (q (q (q (q (q (q (w 0x3460688bfb0bc6 0x32240a18bff00e1 0x129402187b70eaa 0x1ecc11287bf0082) (w 0x247a020c1e102e6 0x18c435185d90dae 0x8442b140439682 0x2a34431407195f2)) (q (w 0x1043d841e1877e 0x2a9c3d9404187ea 0x10602087b502e6 0xd8a112ca6b06c5) (w 0x28d43aa43ad94e2 0x10423581730f66 0xece0b987b31912 0x41c08680451275))) (q (q (w 0x1ecc3dd8c890286 0x125c6ce83bb02e6 0x1ec41d987c3093e 0xece3aa804108d6) (w 0x218a1ddc5971561 0xf842b884df046a 0x1a5432f86b90e36 0x375c29681690d1a)) (q (w 0x181c0dc8deb13aa 0xb2c3ec85db0c0a 0x1e621eecb1701a6 0xb2c3ec83dd0bba) (w 0x2444c58e2887bb 0x4ba1fac7bb0292 0x71c0fb8115028a 0x1b7c20885db07ea)))) (q (q (q (w 0x108c19386bf0d0e 0x2b3c3dd89d9081e 0xecc3db804108d6 0x7cc3e281730f66) (w 0x4c2097c7ad0f62 0x4560e38115028a 0x4bc08a80910119 0xc9c35f86df0d0e)) (q (w 0x27642118411081e 0x11ac56787ad0f76 0x1ec41d987b70082 0x5cc3d981f30f8a) (w 0x5cc3d987551912 0x108c1cd87808083 0x4be333827e822b 0x19a0b9c3f10885))) (q (q (w 0x131c5bf40678a82 0x7de758882883e7 0xece4148eb109ad 0x24da1fac0e106bd) (w 0x15ec2e9420f841e 0x42c0a189ea8887 0x120e00380e900ea 0x151c2f781131099)) (q (w 0x303224bc0eb000e 0x13a43ee85870c7a 0x239224fc2e505da 0x14ec28b87c70c92) (w 0x127a266c0070a6a 0x145c1a08d2b000e 0x120c02084cd092e 0xbcc61389208907))))) (q (q (q (q (w 0x127e399895c892f 0x10403d8079103d 0x1ee11682430136 0xc0409382ef1935) (w 0x25bc2c48155153a 0x2c14212409b8c06 0x12cc1e344258dc6 0x185a1e3c6f10b2a)) (q (w 0x2b2c02044cd940e 0x204c027852089bf 0x285c35385d90ac6 0x13d61658b110c2e) (w 0x5a41a48bf704d9 0xd2634780d31026 0x59c2c68ab91955 0x9cc2f0825d04be))) (q (q (w 0x269a0b3c53904de 0xbb431944fd88f6 0x38407286568aa7 0x33cc0238b1c8aab) (w 0x1a3434b855512d2 0x2dbc3f440479152 0x158e4fa87e88abb 0x1fb43f4800d0fd5)) (q (w 0x15ee12d80468ae3 0x1636176814f09e5 0x16862ba854d0a15 0x214442b85330725) (w 0x20aa2e6c2ed0bd2 0x1fac2d081630452 0x16862f488510bda 0x3b140368abd0499)))) (q (q (q (w 0x102126c10d020e 0x18de2d0862d82ea 0x58c31b896b140a 0x16862d080411046) (w 0x21440c385cd11bd 0x1fac02085a10bd2 0x179c42e45cd8bda 0x1d8c48e882a8c6f)) (q (w 0x168442b8dcb109e 0x131423585cd0532 0x13142e646478b9a 0x213c17a882a898b) (w 0x187c2b284c51b96 0x179c42e85890c8e 0x17a442885a110ae 0x5ba17ac5cd0532))) (q (q (w 0x13162e6829902ea 0x186c0ba85510a15 0x5d62e682f5098a 0x5d42f68aff0fd5) (w 0x3442d386e682eb 0xffc18a822d0ba6 0x15d43c783770ec6 0x20f405182bb0c92)) (q (w 0x3464ca86491d5a 0x34606886491535 0x1e744ee8af916a1 0x19b40e986df070e) (w 0x1020a8c60302a2 0x2a5400e41c38386 0x32143f241d38576 0xdde0b1816e85eb)))))) (q (q (q (q (q (w 0x1472262c53d0015 0x2a28ec5890682 0x14e453f45a18a5e 0x1336266899c8b4f) (w 0x1022a8c5510081 0xa945a041c18382 0x133c2658cb88b9b 0x133e4f188ec8997)) (q (w 0x28b42e9c3c91691 0x187e06888568c37 0x18c469f839f15cd 0x85c11a876b191e) (w 0x191e1e1804f1962 0xf232cc39f1185 0x1141878b9b0426 0xb240868107062a))) (q (q (w 0x17a44284667818a 0xdc41ac86ca8cdb 0x244440d853b0872 0x1407183f1029e) (w 0x21ca21cc0e90fe2 0x26d2343c5310a76 0x297a239c473090a 0x7f4103468b829e)) (q (w 0x21400a815702de 0x49c0eb864683fb 0x16cc04c83930c6a 0x1db417c875f0b12) (w 0x1da43ad83df0812 0x7fc10580a0840f 0x1d9c042820703fa 0xa040a18b070ee6)))) (q (q (q (w 0x79c172868b027e 0x17dc2f9801502ae 0x7f62f68cf88143 0xc1c52d40a18142) (w 0x34001889f0ebe 0x1dcc3b387630a6e 0x10409e8143094a 0x17e467c817f00ae)) (q (w 0x2842f682911bda 0x17cc09f80f70bee 0x36400e40578d16 0x28607d80f10fbe) (w 0x9ec00e80b505c5 0x1f7c51f80d905ba 0x9ea050c0a10bf2 0x6843ef8a43147e))) (q (q (w 0x24a205ac2910bf2 0x3c43ef801d147e 0x183c05080b501f6 0x50c02b868b0bee) (w 0x1d8c00387de8143 0x3663b885f9016b 0x2860a1868b0142 0x1f7c05a8a3f0b21)) (q (w 0x1a2c0a180a10bf2 0x372c4f5405780ae 0x15e02b81fc8143 0x3822078c3790969) (w 0x1c045ec40fb8286 0x18c444f85970b2a 0x259447e413d8c06 0xf1c09e8425060a))))) (q (q (q (q (w 0x26c3af83410eea 0x1d8c00680fb0a6e 0x53c14980410bf2 0x1da43ad814b0d16) (w 0x33e42f981430ee6 0x1a2c06c805704fa 0x15c13e8cf90286 0x1fac00388a480af)) (q (w 0xfc44c884e681b3 0x13041cb40fb8ac6 0xa7c1f6413d8976 0x1042238335027a) (w 0x96209ec281165e 0x7f62b281a18b52 0x293c190833913a2 0x310439083210e4e))) (q (q (w 0x7fe2f88b2f0e52 0xcec2fc813d0e59 0x1d43978325102e 0x7fc2a1854f0082) (w 0x1ca42f5881f0642 0x103c582413d8eba 0xef45a18af3083e 0xce41cc887b06de)) (q (w 0x10403a813d0e2a 0x1ca40ff852d0a9e 0xc9418b8707006a 0x4f63ae84d50642) (w 0x1043978341102d 0x15342a78543103e 0x1c820ffc3250e52 0x153462089d103fa)))) (q (q (q (w 0x7f61908b2f0e52 0x1c842d481ff13a5 0x7fe190875d05be 0x1cac0ff81fd0f41) (w 0x2b920fec321027a 0x179c40f828f1d66 0x1e9c6d686430682 0xc84394875d03fa)) (q (w 0xce20fec13d0e56 0x1e84394854d149e 0x1cac0fe8715001a 0x1c8209ec321027a) (w 0x1ca45978c410342 0x14b419089d10aca 0x7f62f6877e8343 0x11ec0ffc8fb127d))) (q (q (w 0x4f439881a10e2a 0x2cbc2968c410e42 0xc8414781a18e52 0x81c2f387a0840f) (w 0x68619081a10f4e 0x4f43988ad711a5 0x310439083210b52 0x7f43948b2f0a9a)) (q (w 0x153452783390642 0x4ba0fec3210e52 0x4be23d8c090576 0x72103c47b132e) (w 0x208c3ae80411392 0x1cc459787290f46 0x81c38a8321027a 0x1cc459783250e2a)))))))) (q (q (q (q (q (q (q (w 0x245c3954207827a 0x15942fb85f50e5a 0xd43948e3117d2 0x4f43988321165e) (w 0xa3e062801c84f7 0x9fc15d88970c31 0x1cc405b8565051e 0x1cc216ecb2f027a)) (q (w 0x2a4a16fc13d112e 0x9fc15d82df11fa 0x2ce216fc321165e 0xe1c23786050272) (w 0x2ec06486650e36 0xcfc1a283e905be 0x26a440b887b0e56 0xb744e8854f0082))) (q (q (w 0x1ca405b827b0e5e 0xc9418b8707006a 0x207c09e87310eba 0x4e60d0832103fa) (w 0x1cc416eca1d0039 0x137459842f9827a 0x53c405433990f6 0x1042a78253037e)) (q (w 0x18620b0c1610672 0x153c28585650b52 0x51451f82de8673 0x1044d48b310e56) (w 0x1cbc17c81610672 0x1ca4599827b0e6a 0x1d740d08b2f064a 0x4f43988321040e)))) (q (q (q (w 0x3b2439841398272 0xa7a09ec321027a 0x29c24f82790bf2 0x4f45988aef016e) (w 0x17c43938817068a 0x208c170872f0082 0x1ca409c87a309d6 0x2cbc19283170e0e)) (q (w 0x7f440f83210eba 0x4f63908a2b0273 0x11345f7854d0945 0xe441ca80070f96) (w 0x1c84394813d0716 0x2d744a7897482c3 0x4e40b0842b08d6 0xe2c39080070f96))) (q (q (w 0x58609e8391072a 0x1cb20d0cadd0081 0x17c439385f9057e 0x7464887310e0e) (w 0x4e439081610e56 0xb240a1866a82c3 0x81e1b1844883fb 0x4f213dc3631725)) (q (w 0x28fc3b0413d8032 0xb8628b8bb085bf 0xa17cc4c30995 0x9241b1400386c6) (w 0xc861c48a988493 0x2820f9c15303e5 0x156c30e40a18bd6 0xde62ac8d388673))))) (q (q (q (q (w 0x263206ec0dd02f5 0x854038417b8ab2 0xe5e2ac8bca80e3 0xf1a1dec6030d51) (w 0x159c2da4347868e 0x7be0f786b6878f 0x102013c0cb004d 0x4d4020424f849e)) (q (w 0xfa62a78040826b 0x1021f6c5470081 0xa5c02044258a92 0x94e1298040852f) (w 0x102125c24b0081 0xa4c020407980f2 0x65e0cb80408527 0x1020ccc1990081))) (q (q (w 0x5c4020419f833e 0x5de0bb804082e3 0x1020cec19d0081 0x6f402042998532) (w 0x6ee0dd8040837b 0xa7a020c1bf0081 0x69403e41bf834a 0x6960d2829a80fb)) (q (w 0xf5a14dc14f17a1 0xcdc187429f8ab6 0x8a43ae43378626 0x1cbc1f4851102c6) (w 0x1ca42ba85091b3e 0x1a7431587210272 0xe2c0b08391072a 0xbe209ec721027a)))) (q (q (q (w 0x26f20b0c4a5031e 0x8a40e9810902c6 0x111406f87a900ea 0x1c1c2f8872702c2) (w 0xe2c1918035062e 0x18ac3ae872f027a 0x63e49f872682c3 0x13ec2f881d388d6)) (q (w 0x10240a985650b8e 0x9040b187350a22 0x114c52d82290986 0x14b409e81610272) (w 0x61c3ae854d0e2a 0x1ca41f485430e5e 0x1cfa0b0c5f90e5a 0x111c39840db81b6))) (q (q (w 0x24fc23588970856 0x14442b285f10e4e 0x17e4396822902c6 0x150c3ae872f02c2) (w 0x4f4394813907d2 0xbe64bf871482c3 0x18ac09c8e690451 0x17d4397875d02c2)) (q (w 0xe2e316850e8647 0x4e41c58cd90039 0x28c400e43d7827a 0x3d42b281390716) (w 0xe541c883d70e2a 0x1cb200ec13d02c2 0x1cc42fc80db05f2 0x4e4191838b003a)))))) (q (q (q (q (q (w 0xe2a00ec161027a 0x17bc0c740db87d2 0x63e16e813c82c3 0x2ff439383bd06f1) (w 0x7d41d2873504ba 0x3564579826f04e6 0x1ca401a82cb162e 0x5f4147875d027a)) (q (w 0x63c3984035827a 0x11fc2b64035806a 0x1d74758875282fb 0x1ca406d85e90e5e) (w 0x10620c7c0350272 0x207a147c14f14c6 0x57c287418f831e 0x4e4394801d0a9a))) (q (q (w 0x760c7872b103e 0x215409e8963061d 0x2be400f415f8c56 0x57e48a815e803f) (w 0x139c1df80cf017d 0x15940b0872e817f 0x1ca406d85090a6e 0x2c29680350272)) (q (w 0x74006873108f6 0x58609e815f0e56 0x38f45988b2d0215 0xe6c03a805704ae) (w 0x1cbc1a089a906e2 0x1d7403a83170bee 0xd406d81610ef6 0x57c39587290272)))) (q (q (q (w 0x17bc0e9401d803a 0x2dc6cf85650862 0x1cb47588c6b0e5e 0x1c5406d875d003a) (w 0xd40af872b02c2 0x7609e87290272 0x231a01ac1231095 0x328a06dc4350906)) (q (w 0x48e02783411616 0x199a09cc4330d01 0x4f606282c90352 0x2084440815f8286) (w 0x1dbc0db8020831f 0x28f4330402190fa 0x92c0f241a98ad6 0x122401041d3849e))) (q (q (w 0x20f2010c76f103a 0xcd428642dd8986 0x2a0c3af42f98aee 0x2adc287838b02c6) (w 0x20ac00388390a5a 0xc5e24d83350f06 0xc5c191c57701e9 0xc5e296838d0712)) (q (w 0x14b41c683890645 0x58c541876c8723 0x1c445850f0716 0x14ec2a0839110ae) (w 0x126c19a8783062e 0x3a457543178a5a 0xe442fb87f68723 0x143c29f862d072b))))) (q (q (q (q (w 0x14b41c683211112 0x126c19a878310b2 0xf5e2268317106e 0xf5c34383231111) (w 0xe242968317106e 0x29ca18bc44d071a 0xc8e41b874b1d3a 0x10c21ebc6d5022d)) (q (w 0x126c19a883714c2 0x10662268cf9089a 0x3d2215c901111d 0xe341c4857707d2) (w 0x39e413940f58832 0x14440b1862d0596 0x113444783350832 0x1dbc06188b88713))) (q (q (w 0x1b8c0718b770806 0x21f425984b1070e 0x29bc6c38399103a 0xe2446588910b12) (w 0x21cc1a080f51112 0xcd43c18859106e 0xe2622683170936 0x33c417184df0fed)) (q (w 0xa8e44782a305ce 0xa8c33f81d90409 0x2994187823f046a 0x1dbc168881d10fa) (w 0x162c10242a3911e 0x186423b82a2840b 0xa8e447876f05a2 0x1b8c36a83e30ce5)))) (q (q (q (w 0x1b403284030cca 0x1134151883685c7 0x15942bf858319f2 0x21cc18b83990712) (w 0x113407a88890832 0x674014829081eb 0xfb41ca838a8547 0x3d424d878310b2)) (q (w 0x10aa1c4c335089a 0x90c0d881631a66 0x20dc18b838900ea 0xe3407a83211112) (w 0x3401a40f5889a 0x69c00382e0862f 0x1c41442e1886a 0x35144e0826e8643))) (q (q (w 0x34721c4c2c304ba 0x134084438d858e 0xaec13b404d8092 0xfb40bb8a0e872b) (w 0xe664a1886882ef 0x10665d28b3d0131 0x31fa215c21b03c5 0xe6c582439d873a)) (q (w 0x16fc1f58acc8863 0x10ce2c485391c6a 0x1a92224c62d04f1 0x872237c2ed0c46) (w 0x39aa24dc02f005a 0xf0c21e42c38586 0xce42dc443f887e 0x36e46a3423b8476))))))) (q (q (q (q (q (q (w 0xde219cc237169e 0x1e45bc449f874a 0xeee17783ba8947 0xed2265cc710805) (w 0x1b1c42f43b5895a 0x21a42f888c689bb 0x79409a81c289d7 0x169a029c19900a6)) (q (w 0x4d61a0892d094a 0x175a0ccc4c11029 0x93e1f48579049e 0x13ee1f4862d0a19) (w 0x142643a8eb10ff1 0x72029c0530379 0x4600d80170022 0x178c20986270ffd))) (q (q (w 0x131c0084017912a 0x3ec3fa401b8f22 0x6ea07dc7ed0fce 0x2da20ddc19d00f2) (w 0xd6424944c78cc2 0x3ee2f980fa8927 0x2e8c1a4868f1bf9 0xd260ec867f0d4e)) (q (w 0x2c23d83dd1055 0x1fa400587ea87bb 0x20141ee883c8a73 0x172c63886ea87bb) (w 0x152652c83868a8f 0xdca2a7c1eb0fe5 0x107c012840f02e6 0x34c24d821d0846)))) (q (q (q (w 0x13ca069c281000a 0x1594461862505ce 0x28e41e481e10b72 0x1a14273845708d6) (w 0xa04002810f1222 0x131a0b9c3f10016 0x786140800515a2 0x1fc31481730ee1)) (q (w 0x3ec1f884e708fa 0x143e8868b04ca 0x99407d828100fe 0xfc434584e682e7) (w 0x2ee404e440f88f6 0xc644f28675021e 0x5cc23d840f029e 0x3ec140807f000a))) (q (q (w 0xcc468c417384ca 0x5cc3e7875e881f 0x3ec140807f000a 0xfe4249417384ca) (w 0x1d241a08a6d1022 0x142f8883d0872 0x53c48884570502 0x184436980328873)) (q (w 0x218c1e18205078e 0x11fc3298a0d1472 0x244422b84390c1e 0x2104423881b029e) (w 0x18a403f81731052 0x3ec140800504ca 0x1c4458641738bf6 0xa0400287651b86))))) (q (q (q (q (w 0x21944f3868510c2 0x5cc41f868b105a 0x2fc27140fb81f6 0x5a43478716817f) (w 0x18ec1f4808082e7 0x159419284fa8103 0x3ec0a780808873 0x131e67d84e08927)) (q (w 0xaa42f883dd0ead 0x1fe21eec4930016 0x10e458444fb8be6 0x8f421cca391a32) (w 0xefc1dc8bd30016 0x18a423d84e709c6 0x1dc22b6c4fb029e 0xa0400288810f9e))) (q (q (w 0x2bd400584388aef 0xee4140800508f6 0x11ec27384e3077e 0x18a42b685770d16) (w 0xf7607d849307ba 0x214421cc5351055 0x14b40dc83630be2 0x84c15783788373)) (q (w 0xc5409881ed074e 0x13f41fb88f3061e 0x137c22482bb016e 0x4c623d829300ae) (w 0x7b607584390a2d 0x3604097836507f5 0xc4c1198211050e 0xefc48686ad05d6)))) (q (q (q (w 0x138c1dc8bb909ce 0x11ec57a8b1117a6 0x2db40988b75029e 0x6e431685f103da) (w 0x4be07d85ad07ba 0x202098c45919c9 0x118c05f4081920e 0x212c48388011156)) (q (w 0x4bc07d8081017f 0x3ee19383788103 0x2c097c5f1109d 0x20fc42f882d0a6a) (w 0x63c3b840818102 0x1d5c0af80b4831f 0x20400685f110a6 0x1df41a441b99782))) (q (q (w 0x356413785690bc2 0x7b61658d270586 0xf8c11a85930b7d 0x5a434686b90cbe) (w 0x229c6ac827303ea 0x2f04438834d019a 0x34ea108c2cb1a4e 0x7d40f68349046a)) (q (w 0xb0c6ac8273069a 0x33645e080cd0eda 0xb2c5d982cb1a4e 0x32cc1658bb30422) (w 0x31e20dcc2650372 0x7b65d182050c22 0x34102c5f11055 0x13d42b381d88423)))))) (q (q (q (q (q (w 0x2040dc821083b3 0xcbc4f383f48373 0x50c0638b0d0d0a 0x1d5c2f98539016a) (w 0x17c442b8853100a 0x8ce040800d04ca 0x36e4353856b06ad 0xc1418189e7158e)) (q (w 0xabe140800505d6 0x1aac353856b0875 0xa04002868513ce 0x24ec58485c08607) (w 0x140d981ed191a 0x63414641ed8502 0xa0400281ed01fe 0xabc56883030612))) (q (q (w 0x15c20c6c2cf0582 0x2ebc15d818d09be 0x17c442b87e110a6 0x3413284d50466) (w 0x2020c6c1b90102 0x1fa20c6c18d0422 0x135431485f303ba 0x17c441e80811082)) (q (w 0x636132818d1052 0x6e62f880d10ead 0x24a0b9c1730a55 0x18b41d4801107fe) (w 0x1a22049c64307d2 0x3443ab844115b6 0x2042fd800d0be2 0x86c65841ed831a)))) (q (q (q (w 0xd047598eba8423 0x210429a85f1107a 0x63432181ed1052 0xf444ab40818102) (w 0x1f3c3b1418d8936 0x8ce09e876483db 0xa040028221020d 0xc0e09e87608443)) (q (w 0x2674173823f19e9 0x1a1412d89551426 0x35621a4c14f07b2 0x7421a6c2c306f2) (w 0x256161826f012a 0x1d9a1abc2d10d11 0x122430c43658f9e 0xea61ab876c874f))) (q (q (w 0x17ec2208adb074d 0xf461ab87de874f 0x64007801502c1 0xf7603081c282c3) (w 0xfd623d89ad19c1 0xb444d783250401 0xbac42242018912 0x3a43a483f9038a)) (q (w 0x14e20e2c1430a5e 0x168442743fb9132 0x51409943ff90be 0x5860b0878a8267) (w 0x1f7a040c5ef0101 0xfc4619443993de 0x6361408005031a 0x5646dc80970625))))) (q (q (q (q (w 0x141f383870dbe 0x25e1f7814f0502 0x67c03c80f900bd 0xe24356405f86aa) (w 0x1b245ce82350d2a 0x1e6165814f1426 0x3e634d8d650cb5 0x19a1aac3b10841)) (q (w 0x201c6c640678312 0x17c44f543899b12 0x7621f3c38913de 0x349c34c8b8d1622) (w 0x214423d82cb0e16 0x14f426285f10eae 0x21bc140800504b6 0x7661f380810712))) (q (q (w 0xb9c4d780fb0745 0x11ec165870b0d32 0x21c44458b8d19d2 0x2041c4825b03b2) (w 0x35dc4cf40fb87ce 0xe241f380fb10d2 0x17c42f983fa81f7 0x3ee07d85f10872)) (q (w 0x3ea0ecc8070ebd 0x15fc46540fb8bde 0x2c2a088348713 0x370c69843a390ae) (w 0x2c221f3c0810d16 0x19421dbcd19076e 0x2ac3b1886308fa 0x214c12180571886)))) (q (q (q (w 0x14f426287eb109e 0x7b42f880fb0102 0x13144298805109e 0x1faa07dc5f10102) (w 0x20426281ed8be6 0x7d446143ef8be2 0x16fc2dd89b7073e 0x30342f785870fc2)) (q (w 0x14f417282e705d6 0x1d5c31e80810486 0xfec4ef80b487f7 0xfee04082430eae) (w 0xf8c1b883c503ad 0xf441fd43c580ea 0xe8c2f880fb07de 0x252a07dc0810be2))) (q (q (w 0x3ec423883f120e 0xe8e07d8a030102 0x7221f7c47f15d1 0x2cdc2aa81010d1a) (w 0x8ee2de823a87f7 0x210c40088d90ec1 0x53c2f883a3107a 0x3ec41f88470102)) (q (w 0x1f840e28eba8747 0x200442187610bde 0x211c1d185f1107a 0xe7421e40fb81f6) (w 0x18146d38cdf0c32 0xb3c4b785690bb6 0x218c25b439d8486 0x1ac6b58c768747))))))))) (q (q (q (q (q (q (q (q (w 0x10e603a8ac480d7 0x218c1d1834f060a 0x6142be8d1318de 0x1b6c1738243030e) (w 0x3a41ce8db90e0a 0x6bc0ef8660869f 0xe746dc834f1906 0x14f4121806b01d2)) (q (w 0x90c1ce806b0c42 0x252a1a7c0e90a7a 0xace15982cf00ae 0x2a5a1cec331083d) (w 0x1d8a1d1c0810bde 0x314c27d443b8be2 0x4bc07d8a130576 0x118e4a8845986c6))) (q (q (w 0x118e231897b08b1 0x243410b86951abd 0xb3c1dc83bf03a2 0x53c58a89a113ca) (w 0x2c445e9823d1426 0x16b431483bf88f6 0x118c21a808101f6 0x17dc559447d88b2)) (q (w 0x15043f38057062a 0x204307847d0a6e 0x1f9a23ec45908c6 0x20429c84898a82) (w 0x18a400583be8927 0xefe04080fb0b5a 0x17dc04085371565 0x124c02b8315077e)))) (q (q (q (w 0x118c22c860f08fa 0x11f629b8df8877f 0x1fb402b8a750629 0xefe22c8463077e) (w 0x186222cc9ff1915 0x118e23d8c090b32 0xee4271809d09cd 0x1ab43898463060a)) (q (w 0xb9c140800513fe 0x183c23d828305d6 0x2741678a12813b 0x340c0b284e0813b) (w 0xb9c140800504b6 0x61c0d5802505d6 0xc52249cceb0a6e 0x124c22c81f11466))) (q (q (w 0x33ac0c381ab004a 0xd8c11c88530a6e 0x2742f883bf0102 0x2761df80fb0b5a) (w 0xf9a11cce1b0101 0x6e407d409d813a 0x17c40f641b9801a 0x1d5a1dfc09d001a)) (q (w 0x24940688459133e 0x6ac02485e1004a 0x33ac0c3892d0a46 0x30342c3859f0fc2) (w 0xb942f888530992 0xa0400280fb0c86 0x27400683bf0102 0x7d41d38756804b))))) (q (q (q (q (w 0x1f840c381ab01a2 0x17c42f985710bde 0x135400683a3004a 0x9607d8081013a) (w 0x29d427540499a7e 0x1260248025061a 0x1d5a04ec0d101f5 0x2c186809d15b6)) (q (w 0xe8c01280490be2 0x292c1f0890c804b 0x118c18483b909ce 0x197c35686ef0e26) (w 0x2f4c23d8b110d56 0x17c42f985388093 0x2f5a04ec081152e 0x14330856b01c2))) (q (q (w 0x2c4f840e18502 0x12941728bea8357 0x1b9c3b180ab011a 0x58462982bb0356) (w 0x1d5c07d863b0016 0x23604e84eb0be2 0xa0c120822f0091 0x9423d8b0f0c1e)) (q (w 0x9604080fb0b5a 0x126140800506c9 0x2c0468025025d 0x2362f88850804b) (w 0x20429b886d0091 0x17bc04e80250472 0x1265d686a6804b 0x17c41e881b90049)))) (q (q (q (w 0x27675d8025804a 0x3ec31d81351051 0x20f4040809d1082 0x20fc05f80250be2) (w 0x2102055c5ef004a 0x4ac14640bf8bde 0x17c441e80e91986 0x2ac3218025030e)) (q (w 0x2fc04e808101f6 0x1504414409d804a 0x960128081013a 0x96c5c684c717ad) (w 0x1cc1884081829e 0x2ae0f78614813b 0x206405fc13d0ed9 0x4be24c80108257))) (q (q (w 0x20209ac2d10489 0x53c1ec899d057a 0x18b41f480408103 0x3c00a801c82c3) (w 0x2f143b8400f8032 0x4f43ac40158ff2 0x52409a4019800a 0x24841e5818c826b)) (q (w 0x50c00c41ab95a2 0x4d43af40198eb2 0x1a1438883f88373 0x8e655e896883df) (w 0x2cc2120c9ed06bd 0x954598424593f6 0x23343fa425580ea 0xc3600281b88507)))))) (q (q (q (q (q (w 0x9020dcc7fd0371 0x2ae44e5431193ce 0x35ac15281f1042e 0x252c52d88bb0626) (w 0xa9659885410486 0x254c17bc2f71099 0x47c1694365911a 0x9c5b2868f0806)) (q (w 0xe61b38038804f 0x7a08fc4e507c2 0x1a021d1cb2b02a2 0x8f21d3c65b014e) (w 0xcec01385570af6 0x10d425284450cd6 0x227406f810f1782 0x9e066810d00da))) (q (q (w 0x9e013878d023d 0xbdc49d83e109cd 0x1940878027110a 0x331c229810d00da) (w 0x9e26a85f10bf6 0x20043b08cc703f9 0x20a2013c435004e 0x8f2013c02703b2)) (q (w 0x47e2af855b145a 0x87e179821f0c69 0xbde317899b0c69 0xc72013c14f004d) (w 0x35242ca833f0bb2 0x76417d8026863b 0x12bc2ca8634804f 0x85610a8b4883b3)))) (q (q (q (w 0xc5217dc5f90fed 0x22421dcc25d0a92 0x1a1c41b43bf8be2 0xf861f6850a87a3) (w 0x12421f3c5eb0edd 0xd7420c41318262 0xcac0b9435d85da 0xfe667c894482e7)) (q (w 0x19c436181990021 0x17e471141998c92 0x114e2f5876f018a 0x2ed222cc1631285) (w 0x61c43b446385aa 0x124e387884c8923 0x126619f83451299 0x12de43e824d106d))) (q (q (w 0x12e2199c02f0665 0x1da25cc4bb0982 0xcfc25a40778656 0x2f2407281e08977) (w 0x3c0f244c185da 0x131e00786e683cb 0x88a0abc00f02ad 0x3c2d14223801e)) (q (w 0x2ce00780b289c3 0x14a0e9c00f03a5 0x12e40cc400f801e 0x20ea029c447093a) (w 0x23a41c3419986ca 0x6ba18cc2ed0632 0x149a0d7c18300e2 0x17c444643658312))))) (q (q (q (q (w 0x6f40d181c289d7 0x12cc652848c8347 0xd046c3835908ae 0x21f440e8837118a) (w 0x21cc1e8885906c6 0x114c42c888f034e 0xee450d43599122 0xee666482cb0286)) (q (w 0x2f7a246c48b0edd 0xee636f83b9029e 0x12341dc84770edd 0x22441ac887d103a) (w 0x8943b743b99112 0x89622988590772 0x8942c784b3150d 0x2164448888906b2))) (q (q (w 0x50c5ef422588a6 0x23043b743598dbe 0x162429085e11136 0x21cc41b83d10682) (w 0x2224448888f034e 0x185a1dcc45310b2 0x22441dc8603044a 0x8c40c08972844b)) (q (w 0x8946fd83b887a3 0x3d607a8784844b 0x114c42c83910fed 0x100c5bb80308723) (w 0x1204071810d00da 0xc60a780c511ba 0xe1c2018a470cb9 0x53c5db84ab19aa)))) (q (q (q (w 0x8942f983908773 0xe461d6876e844b 0x173c2eb8bbd07a9 0x100c58d43d598be) (w 0x3140a784ad021a 0x734240c8dd01c6 0x3a43fb887d103a 0x114c42c883711ba)) (q (w 0x2ddc03689fc839b 0x352423f838713e6 0x11fe0a78603142a 0x73643381cd0edd) (w 0x29dc2d584430df5 0x10240f9825317fe 0x4343a5806102a6 0x3a43fb85f31786))) (q (q (w 0x1dbc67c80c511ba 0x7343248a85093a 0x216444781a7044a 0x25c20d3c83708a6) (w 0x1d4221c76f19f2 0x18520d3c837034e 0x123630188fd130e 0x23bc13981f502e5)) (q (w 0x2420b9c2cb1ab2 0x1b74187866119f6 0x20743b78cf9018a 0x1b403282cb10fa) (w 0x114c42c88370886 0x2d6c22741a7834e 0x2ff429482fd09a6 0x41c3fb80df02a6))))))) (q (q (q (q (q (q (w 0x1dbc67c80c51162 0x3a74204845310b2 0x69c44886430886 0x7920d3c1cd044a) (w 0x23143af41cd8236 0x8963b687670ee6 0x51e46281470f0d 0xbf642e88f50ec5)) (q (w 0xe3a221c0e911b9 0x113e42f87ed0a62 0x12ae40c88790901 0x114c17e8b5f0449) (w 0x216a269c1a70bd2 0x146c44542fd85fa 0x69c2f484ad09a6 0x224a269c45305fa))) (q (q (w 0x134c446883b148a 0x17a422982fd044a 0x244c0ba44d3834e 0x5d425581a708a6) (w 0x8940a281a708a6 0x69c2f4845302ea 0x20d42f681468957 0x114c0ba84ab105e)) (q (w 0x206a0a3c1a70bd2 0x2214446883b0062 0x17a41128147104a 0xc60d3845302ea) (w 0x3a4c0a3c5ed0fd9 0x50c0d3845302ea 0x134c018c0310eca 0x114c17e8225028a)))) (q (q (q (w 0xbf601881a70bd2 0x75c2f0832917e1 0x286c07180e707d6 0x202474988dd06b2) (w 0xd04298858910c2 0x217c6c384b30962 0x1d944c481430bd2 0x2194416886b109e)) (q (w 0x69c229803105fa 0x1de2018c1a70bce 0xbf606282c908a6 0x50c164835f1bc1) (w 0x24c446e80e701c6 0x50c06288b10fe2 0x1f9a164c1a7000a 0x31417e82c91162))) (q (q (w 0x110c3fa42c98286 0xb2622982c910ae 0x16247098e491c69 0x17b416442fd8486) (w 0x2b8439d42c9834e 0xd7e2f3877286b3 0x1d9c3b18531071e 0x28414b87590bd2)) (q (w 0x13544c4876d0ebe 0x2842f681a4852f 0x114c26a8989052e 0xc61648031034e) (w 0x17a43b38c4706bd 0xc40d385ed0eb2 0x216a018c2c90eda 0x5f435340a182ea))))) (q (q (q (q (w 0x32405d865b0772 0x22c44f38b8d14c6 0x5d60a782cb04b6 0x180c2428c9b14f1) (w 0xf3415c876282fb 0x69c05082cb100a 0x1faa0d2c4531056 0x213c22685ed099a)) (q (w 0x2841658603034a 0x18dc229883d034e 0x2820d2c1a708a6 0x6940d384530fb6) (w 0x1dca14bcbcf034b 0x179c0d280e911ba 0x259a14bc1a7052e 0x2214435834102ea))) (q (q (w 0x1d620bac00510ee 0x1fb43f880050902 0x69c49887e7034a 0x11fc3f342b9852e) (w 0xc2164c4ad1716 0x2bcc39d435f9d5a 0xee606284ff02a6 0x101400884bf0165)) (q (w 0x10b471583b91752 0x1f9c3ac890508d6 0x1fec26a835f1312 0xc40d3844d0bce) (w 0x17b415c82970fd2 0x1aec1b140b3834e 0x69c2f680b3034a 0x17a45e787ee8167)))) (q (q (q (w 0x1fb214bc1a7034a 0x1458187f10592 0x2cc322864b1bbe 0xa5c0d381a50062) (w 0x53c5e787ec852f 0xc4059864b052e 0x20ea14bc1a7034a 0xa5c4d887fb02ea)) (q (w 0x192c31f85ad0bd2 0x69401881a70166 0x5ca018c1a70bda 0x2a2400840b3819a) (w 0x113428287910036 0x5ce48d87e68037 0xf5a0bac5e710ed 0x86c29241a596ee))) (q (q (w 0xa5e7508600834f 0x15e41ef89190a19 0x5c61a0824f02e2 0x45a127c1450499) (w 0x78c11c42b9809e 0x8e614080050d4e 0xbb4173888513ce 0x242418781e90426)) (q (w 0x78a164c3d9062a 0x47c47f89470796 0x53c5e782ed1282 0x279c342823886bf) (w 0xaf41af888d110a 0x53c1ec82c9058e 0xee658c826e86bf 0x87c647845f168d)))))) (q (q (q (q (q (w 0xaf40f18be5128e 0x25041e5838d0772 0x14ec1768ad3179e 0xd7c432886b10c2) (w 0xc4140800504b6 0x14062824e83c7 0x2b5c446421f8502 0x279c3308de30692)) (q (w 0x2e340a780c90176 0x1412d807f0102 0x93e01885350502 0x2ec5c781f50335) (w 0x96c484826f0056 0xae14080050062 0x2bf20cdc1eb1105 0x18ba0f1c1e3049e))) (q (q (w 0xdc20fac58f095e 0xd42026c065009a 0x276c25786db0742 0x206c2a5891117be) (w 0x53c01889a307e2 0x4ae0a7807f0256 0x14ec40c8879017d 0x2fe018814f0256)) (q (w 0x2fc43b85f70ff5 0x1941b840bf83c6 0x76c1d289da8257 0xc42c4881b1222) (w 0x53c09e876d029e 0xc429a807f08ca 0x78e09e877283b7 0x1fc0ed8825029e)))) (q (q (q (w 0x2fe01880bf0a6a 0x1a2c43088090465 0x91205fc0bf03b7 0x15040a782550486) (w 0x2cc2119c031017e 0x8cc05f868b14ba 0x8ce16b8c2e817f 0x91652d804b0f5d)) (q (w 0x1b4c33082b90359 0x1f2430b86ab04d6 0x93e0188c070a82 0x8c611889c31b49) (w 0xb0c1e282cb08e1 0x8c41bf8c07019a 0xc42a080750c06 0x17c42f785168573))) (q (q (w 0x48c09543498062 0x2ec145866f031a 0x96c0d58e3301d2 0x17c41a487f910b6) (w 0xc41f889a30a76 0x10ea091c0bf0be6 0x1fc4d180bf00f2 0x48c0188a1d0a76)) (q (w 0x215c17087d280f3 0xc405f85f100f2 0x48e28b887480f3 0x4ae3b880070ec5) (w 0x53c59888a312a5 0x114407d8957064a 0x1d42fd80bf0be2 0x1db401880790a82))))) (q (q (q (q (w 0x4aa03cc0791446 0x2fc2f880fb027a 0x1e429a89a300fe 0x514095418d8062) (w 0x2fc2f880fb031a 0x1c445418d8062 0x17c407d818d10ae 0x151a0c6c031017e)) (q (w 0xd0401885351346 0x63450e8a810eda 0x14d403f80bf0be2 0x1e60ed803100f2) (w 0x1fe19e83e31331 0x1dc205fc5f50b85 0x17d443b418d98ba 0x6ae05f83d90982))) (q (q (w 0xdcc18281031179 0x324405b8325133a 0x54018853b18ba 0x40e05f80790502) (w 0x540edc49d09e1 0x76c153428b8502 0x1e408183df0516 0xe2081c1ab027e)) (q (w 0x213201cc3e307d6 0x78415e82c7055e 0x279c1ec82c90982 0x4c20d5c0310a76) (w 0x1a3434985010df2 0x30420f83a102d2 0x19f412f82d30822 0xc429d8077009a)))) (q (q (q (w 0x1b401c404d819a 0x43467d804d00ca 0x1d8409e80cd020e 0x1e426a813d0356) (w 0x34c02340398206 0xc40a1853b04b6 0x11c0a18e10808f 0x40c01c81430ec2)) (q (w 0x4f43b1403995f6 0xe44ca8805008f 0x8f451688848073 0x1d8a026c55f0ab6) (w 0x50c3b380d38bea 0xe429d824304aa 0x19aa01cc031009a 0x8e2081c0c505ae))) (q (q (w 0x279c1ec849712ee 0x1d62098c603146e 0x6ae081813d8bf2 0x20945ca85b704b1) (w 0xb2c16483150356 0x1a7a0d5c0310a76 0x19343b988fd08d6 0xc42fd82cb0286)) (q (w 0x6ac09f84470c1e 0x1b845ed8a868357 0x1b4c1e385b10d5a 0x258459583bd11fa) (w 0x28dc16585191732 0x201420b81db8c06 0x2d4a0f0c1ab10ba 0x11ac22a80cf03e6)))))))) (q (q (q (q (q (q (w 0x23f43a286f9091e 0x52c28c82ad0c9a 0x180c0f082cb0286 0x17ec20b81ab10ba) (w 0x183c018853b09aa 0x5a46ae85e48357 0x19f412f82d30822 0x41c086806500da)) (q (w 0x76c3018a37019a 0xe40d58c1b0262 0xfb4203413180f2 0x4c40f0c877109a) (w 0x4c603c80390356 0x1d0c22a89cf086d 0x824185848d05ba 0x19341de830705d2))) (q (q (w 0x50c0a58633055a 0x17ec3018a370596 0x306c307853b09aa 0xc403c80390356) (w 0x6ac0f08131027e 0x1d9a098c0790072 0x2cc4062813f8bea 0x12616180488357)) (q (w 0xa244f48185115d 0x12405d80ff12d2 0x28dc09e825b0c4e 0x301c30182330462) (w 0xe409881ab00ea 0x1c0a024c0310a76 0x12601c80491442 0x42412182cb0489)))) (q (q (q (w 0x1d40188c070a76 0x12411987628357 0x183c15480390262 0x97c1d340398072) (w 0x1734353868f0806 0x41c335806500da 0xa9a024c589021a 0x12405b8c5d06ba)) (q (w 0x4c622380310a76 0x19ac15380b718b9 0x4c40e3819b0056 0xae2c480310a76) (w 0xf8c1f58ae71749 0x14ec23382ef17ca 0x19ac0cd80488263 0x4c40158303019a))) (q (q (w 0x1624018853b09aa 0x194036803c8057 0x2e5c139403d821a 0x632024c0310b02) (w 0x66c02480b7018a 0x6362c480310a76 0x119403c802b008d 0xae01c80310a76)) (q (w 0x28b404c86090975 0x148a023c58905da 0x22ca0e3c52106da 0x17842ec826f060a) (w 0x1aac3828047038e 0x11e29d812705ee 0xc426a81310b12 0xa9c62e876083c3))))) (q (q (q (q (w 0x33406280ff1792 0x1220f0c1e1016e 0x7840cd818d198e 0x6362c480310a76) (w 0x11e2c480470061 0x19840f0c345022d 0x32405d81050467 0x1aac3698047019a)) (q (w 0x162401881270a76 0x1e40c68994808f 0xe4018853b08ca 0x66c024402b8056) (w 0x63641281e28093 0x2dc0668c5d1099 0x636524818c83c7 0xb2c335402b8056))) (q (q (w 0x91617183708473 0x2a7446484990de2 0x14ec2c486030602 0x95605d80cd0062) (w 0x8e611c80cd03b5 0x180c51b83bb008d 0xc429d84650472 0x20940818772808f)) (q (w 0x11c52484d5008e 0xe403c84d50056 0x11e1a283648057 0x2dca024c5890091) (w 0x90c0eb8aab07d6 0x198c38d80ef05a6 0x1ebc2e686ab0d5a 0x1ea403a81090092)))) (q (q (q (w 0x4c429d8589008e 0x40e01884d5180e 0x90c0938d351175 0x40c06480bb0cc2) (w 0x11c60384d50262 0x11e018853b0b12 0x217444981e31c89 0xac01c8079008e)) (q (w 0x95422b824e808f 0xae40d580c90176 0x2a743018a370462 0xc403a8c070a76) (w 0x118c54881668207 0x40c4bc8031180e 0x1e426a802b008e 0x17bc015c04d0072))) (q (q (w 0xe601585f110a2 0x23c415d899d03d9 0x71a023c5f110b6 0x25469d82350b62) (w 0x356413785690bc2 0x18a429d82cb133e 0x11c16185f110a6 0x59a04ac03101f6)) (q (w 0x11c04a8463058a 0x201442980fb00f2 0xc401c802b0be2 0xe42f883cc8073) (w 0xb840c7402b8056 0x11e018802b0073 0x25634d8c1d0cb5 0x10d424186cd1125)))))) (q (q (q (q (q (w 0x1f7400388928207 0xbf46584167886a 0x17641378be50b9a 0x12455086390bc2) (w 0x59c2c483cf0f26 0x9ec10380470206 0xc4015853b00f2 0x100c2d783728093)) (q (w 0xccc247838300ba 0xef436986f90d4e 0xb2c29d800b0a32 0x159c2b480311966) (w 0x1741f0887680bb 0x159412f816300de 0x356458b826f04e6 0x17616184d50596))) (q (q (w 0x221457a87d7091d 0x40e2ac837b070a 0x35444b982171a75 0x1bd408181ab8d4e) (w 0x20cc08480e3012a 0x301c03a846318d6 0x14ec00584d500ba 0x225202ec0310586)) (q (w 0x178c5d187931902 0x9bc2b389650bc2 0xd041658d59162e 0x1e426a804900ba) (w 0xb843b840498056 0xc40158049018a 0x40e08083d680bb 0x162431c8a6f148e)))) (q (q (q (w 0x81c0b3805d0682 0x14ec015800b00f2 0x17602480c90062 0x249c3718d5506dd) (w 0x14ec005837f02cf 0x39dc26841c78062 0xab43a888fc83af 0x2c165851903b6)) (q (w 0x180c018853b03ae 0x8ea0edc0c50ed2 0x59c30383eb0ace 0x1d429d800b038e) (w 0x1dca0e3c03100fe 0x31403c84d503b6 0x126015804900ba 0x3ec21a806f0255))) (q (q (w 0x17cc284405d8062 0x1c023851300ba 0xc4015804901f6 0x176062812a808f) (w 0x8320edc3e10fdd 0x58c30a856507c2 0xb2c13782730bba 0x364a0f1c0470056)) (q (w 0x78e02481e3018a 0x2bd45788125091d 0x1bd40d5837b070a 0x20cc08480e3012a) (w 0xb0c598846318d6 0xc4603853b0016 0x2ddc372409580ea 0x104c067843d0bca))))) (q (w 0x9ac13481c70c0a 0x3240188c071176 0x1c04a82430176 0x13540f180311966) (w 0x12407d862900f2 0x25602380310056 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,558512881160347676),(2,1491011),(3,139102516093015),(5,66527433515093),(6,123703179010133),(7,574460400068223070638363279400),(8,14631420108),(9,4161241117),(10,138550679928885),(11,17614360265098335838291609188156481577),(12,100062672109621),(13,9445854494552758067360),(14,9798992004),(15,2576168110887181696817338991837200),(16,9150152582840517009493),(17,9298118361792853803060),(18,17114497145),(19,7933054781343073476661),(20,1116993323036344440),(21,1080926038747848757),(24,983093),(25,14905478176593353826336),(26,76170222797018133806350391),(27,1416267480067650652310865052586768851905495086),(28,558512881093238837),(29,13221855373),(30,2150116177182302602104842408427540),(31,127557577244821),(32,8560081975006121230376),(33,172881721430971722680908198335741566500908),(35,1080932087873740853),(36,1144046254331338805),(38,17046528086),(40,855785096552194183),(41,1139543211977138389),(42,999917878961578119),(43,12281348129),(44,15436669071),(45,999917878961823879),(46,7896165798446159536149),(47,1040449721154461736),(51,4464575976734726627335),(53,3837314610738959294469),(55,47832312905757),(56,572014334193311791),(59,468421095860019205),(60,131956428316725),(61,5030433766649328198130347639971889),(62,75325540171817),(63,4464621020429662363689),(64,32040334685952308727422996),(65,1044929682556952708),(67,8389115933),(68,9445872500154771120212),(70,140203168415830),(71,835651),(72,1819524075560099884),(73,77077913344505912628772904),(74,1080926039821590581),(75,262472608100423056806059016209),(76,4685981958661636407358),(77,314474553079791146386464628802),(78,2271810634803806764752607134236681),(79,139649050722388),(80,136903559970902),(81,139104395993308),(84,468426593351049284),(85,20771662150581448055390039674863435825),(86,887266307572621385),(87,1416267481397000367316132224252052124035547158),(88,7933059301438864654364),(89,37783433372961039249219624),(90,1139534415145148444),(95,14429241398),(96,50583239565331),(103,68725852823612),(104,1139543211977130070),(105,15502852124),(107,117107988783156),(108,1139528365683712054),(109,9334597489634342150199),(110,8855482107601922080820),(112,14942299595601526964228),(117,16979255381),(118,1764777631509220854799904452812804),(120,12913153249393488019533),(121,1144032512986611838),(122,1013427027905249400),(124,982955222011022847953982242820),(126,2147663877),(129,1010190507227562090316681093124),(135,436895898267099168),(137,1044962115666501687),(138,32039928803547739469381652),(139,97926828689894800309157892),(140,1139534415213011077),(142,4161118240),(143,8523702358),(144,21104030014093391627327606410210394158),(145,1035945570361876582),(147,8523726907),(149,963887426568134684),(150,2292174755704676234238832385720349),(151,1139532216055480524),(152,21103948884454070547646636531982549039),(153,62128917159965),(154,68725986836509),(155,633900261816929527804703006813),(156,2150079035051746160541279254118404),(158,14428848156),(159,14429241372),(160,38387859362267956112711720),(163,136904230830134),(168,38388006936217795735076881),(170,572025879736934462),(171,12819292332),(172,15089819494550314680328),(173,563009333156831302),(174,139103791587380),(175,58278545891357),(176,8892123368331013423144),(179,1182081067942341867115518555442037328109961220),(180,1315075283132653572),(181,1315079681179164676),(182,1315079681447600132),(183,103366442385460),(184,5192893615757843761351985279344680),(185,819724957680066632),(186,136904633729126),(187,127007888285736),(188,11611185204),(189,33853944744784538091667500),(190,1416267480067650669642932407658787813928058924),(198,139646433312821),(199,16912449589),(200,10847144907794660253702),(201,954832948380205111),(202,10847144912193109417990),(203,100617059360808),(204,9372026969911710195744),(205,508967238012215341),(206,100616522227752),(207,127004801294376),(208,139104394575912),(209,574473698252265859756737200168),(210,2109586025736745132088580187947012),(211,4095645615356193062959),(212,14942277077604128309252),(215,4685941425711475925000),(217,40135865565191),(218,1139543211977121980),(219,136347495604245),(220,8389402696),(221,55617340003327623834951720),(222,8560118009300832780328),(223,136351858475049),(224,8560118003803140194344),(225,8560118009300698333224),(226,299615645572639802021003059229),(228,88255421988844984502124548),(229,4686036002956273795125),(230,120408201592987),(231,4685950429614880497685),(232,38085074311363111413989420),(233,132503634845736),(234,67625804152854),(235,468422194901835797),(236,572013784035090494),(237,8707682948089888817192),(238,38085000704551694606344247),(239,47832446869511),(240,802216581328644020178752954372),(242,12483674284),(247,279806488106237632376050262022),(249,1153045214430617745),(250,572024230469443663),(251,7821883405848862449705),(254,3173168779738281648148),(255,1044925282027282524),(256,1044925281892737053),(258,17113464904),(259,68177841807427),(260,4686036006805034360880),(263,76774980719640782813904943),(264,274854727395639739822861770758),(266,33854018585804027250221100),(268,4685941425712012869679),(270,30240126828564),(271,38387305919397402442637341),(272,1787959292192882708),(273,12819341489),(274,9372026979805368606748),(275,8191183131675536392342),(276,463910897484898340),(277,144295842370696156140246871918623695454214),(280,38387896287282397079478280),(281,67298739044845610317568568657470095364),(286,7181353014),(288,122406432757883779657474054),(290,153825244228801788998000423815418672070674),(292,572010484829167648),(293,132503030849576),(294,2576128492271235292016912732758036),(297,132503030603816),(299,26297235971934075337547784),(300,69827377856572),(306,131956831363177),(307,70125704383946569150660660),(314,103916265185332),(315,846777896022474804),(316,101166076821556),(317,68177841971287),(318,136901614297140),(319,103365100077108),(321,8855256879238753099830),(327,309517049934625066598818832425),(329,101717106917416),(330,139100906020916),(331,77380587629366378151715000),(332,136901613223976),(333,119995037722297792964403229),(334,136351858475061),(335,171520924371698959144977193805694269505554),(336,32038969464750270773895174),(337,614075690251206363318582181928),(338,20106865610997418876350007738863075334),(339,138546787303478),(345,824227458869207081),(346,819701866325000233),(347,1080990362527146057),(351,572015433302335517),(353,68723436593172),(364,262472608211103519600257024055),(365,307041168527758110209454997532),(367,671110017394835484),(368,1139477233024032821),(378,170161456459297296288763959029941179629612),(379,4685968442361840410644),(380,1085495067840979108),(381,136353871233078),(383,8456593494),(384,4612235519711716900941),(390,100063947530312),(392,14942191498765109821469),(395,623989789773346277936035717175),(396,21103644608689586732477848897953652768),(398,38387859348754407243718697),(400,1139477232017375304),(401,9150233644884560773190),(404,89160972718468832767918086),(406,563017027187785773),(407,122105677222650005162295325),(408,1459208065542299652),(411,3911007015290383106070),(412,14905446623357677412390),(419,572025879065714767),(421,56630687752199),(422,37783064275932384474791956),(423,20937876534428527029646231429437644841),(426,1135039063399112893),(427,8389304349),(428,6715263429899719090205),(429,33539064520726),(432,37783433377478385121165357),(433,8322211925),(436,4058752127208774164559),(442,12839492374438441771036),(443,103366441467941),(444,4132561606655657492524),(448,1013431426489106504),(451,15053020595190753755202),(452,1148557008301686989),(453,127556502585384),(455,38387564205356126590017591),(456,136347495620693),(457,4685981958661636341798),(458,828752501322260532),(459,309519165997400627436425879556),(460,8892371098198235644000),(462,97926127704614449493213188),(465,1416267481563153866787433504103039652340236320),(468,131949784858709),(469,468430991934496847),(470,5839167517),(471,5839167560),(473,7821959967042527748137),(474,572013784035155975),(475,90168342831189),(476,279256165802983447),(477,69827377815599),(478,69827377463343),(479,136353871282296),(485,34088551882759),(487,572019280922140745),(488,508946893758652457),(489,3959857172),(490,42540427928838137779627639007297798264),(493,508967238012223533),(494,8560118009300697546761),(496,129757875568680),(499,14429388828),(500,16175145000),(502,15638257704),(503,563012082338471968),(505,436900845800652817),(506,563003285440004116),(507,126451958226972),(508,136347495243796),(509,257511477476758796391613128725),(511,69521499733023047719583829),(512,46734143561745),(513,1787969188669833225),(517,4685968447862754230310),(519,97927603484677690974863364),(524,534855082268683806469490794558),(528,1135039063399170237),(530,132506789404712),(531,572017632728244265),(533,274854729018971232707811794950),(535,69827377422365),(536,2271892347914856037619194072154128),(537,172884047721938733699864818031156235960361),(540,31434764818372136452562976),(543,47834259382294),(544,1117016417009041436),(548,101165002293288),(549,20771337580030681127413450389388836868),(551,569520124632360207799183663177),(556,139104396042277),(557,2576128489248662461534013315137540),(558,544994385696464934),(564,7895778489427089432662),(566,138555176239228),(567,38388006936220543708790839),(569,2576175536713659902441901108248638),(574,8264965570281188622377),(577,76472860089295311148228663),(580,819721659681783849),(582,21104029996758301810114578388970078236),(584,9371981886631671308327),(585,9372081013107238641757),(589,37936842579973),(591,4132561616001506328620),(593,6493974569610130808872),(595,53332421566486),(603,5030352054746946305785731714621460),(604,1013432526470570197),(606,9408956494009484279928),(610,544997683157966889),(611,139100905914420),(613,14647178713120658440201),(615,1135039059707691062),(616,57179504140296),(619,116556286443604),(620,418881500093194260),(622,1035951067718557792),(623,103366374359080),(624,132503634845841),(628,33249297426088228964261943),(629,131955824771184),(630,69823015346224),(631,572019281995743291),(633,12684083232),(635,1148550411231813822),(643,7315234848),(654,3732416491514292774933750411354185),(674,76773504727881966607212585),(676,279806488733480985624857493553),(679,508963937866719277),(680,16712015912),(681,4686036000755170074677),(683,544994385696727110),(686,9298113876332685008950),(688,990910679572701236),(689,954863183070994486),(693,1824004582758588422),(695,2576165633193382422804859657199645),(697,1416251145350639387828178981908067832138088452),(704,29140346839060),(706,1135039063399170220),(710,103912372445239),(717,13503584177088541343790),(718,13503584176538181550126),(722,138553968263222),(737,126458266435638),(738,1148541614803345562),(744,2150173131189781296628164591108116),(745,33854018585813373099032620),(766,9372062951427111821353),(767,4685941425713019543593),(774,959370085729984564),(781,2576168110887034289502884068704300),(783,1139534415145074774),(785,572025879736582199),(790,11073388584),(793,4686036000755170132021),(800,8855400972983868850193),(810,436899747228983351),(811,1751936540138848260),(812,4575283467173465800748),(813,1787965337157812228),(815,1751958533056086060),(816,1823994134176776196),(818,1842008532686258180),(820,178283314408939000453610389508),(822,136903559790678),(825,97926828689898649003040838),(827,3252501),(828,207993875794555023565875363844),(829,3252503),(830,25994340335139282386731012),(831,262470492037476332793191841836),(833,2875675),(834,62126098341920),(835,1117019159009239113),(837,1835041),(839,3252517),(840,572010484829167636),(842,3350821),(845,3252519),(848,3350823),(850,314474553042897657137050665020),(851,1783483730447679532),(853,1819512527466643500),(856,123627312162239812714364957),(857,33539064520742),(864,572010485097168925),(866,121503618965577),(868,1010196855158174857030407831584),(870,4686017986907825840183),(871,3252549),(873,3318085),(876,3252551),(879,14942340130748496445506),(880,69827377619015),(881,14610298737421724516418),(884,12281626691),(886,68722496970784),(887,3318097),(889,68725986664489),(891,1116961435118379090),(892,3318109),(893,1117016417612955768),(894,314470926228392185669124931588),(897,139652406165558),(898,3318111),(902,22542136090629),(910,68725986951197),(911,436900846203641888),(924,4685981958661636603974),(926,140204713058524),(936,8214690355266556165292224770646037),(939,138552828133500),(954,4686036001855420047430),(960,32039928803546090067722260),(961,1013430876867567812),(970,69826370822199),(971,2535563672762512274618840083185730),(975,572025879535558743),(978,436896997912944672),(980,314468810350093051878288302121),(983,2150098844208105591415721020260358),(990,68726725271643),(996,68725651234869),(997,1117012568181407864),(998,17614360195764928077464281604348329988),(999,3911146639523953696797),(1002,20771337580031890126993015319470374932),(1006,9371959417022582866041),(1007,1013427578130604060),(1008,8486515701484524347494),(1009,391853303446970400),(1025,144297005627682157265778081338262139756562),(1031,490925348289355796),(1032,30239724142614),(1035,544975691784421417),(1037,62128917282889),(1039,1116972980930379896),(1043,572025875709927444),(1058,32038969469258819210313750),(1073,508963938873499696),(1079,131949516382249),(1087,8892267504412428337297),(1091,468412297619251205),(1103,69827377741886),(1104,4685936918815998140457),(1110,463922444504735766),(1113,572024230469492798),(1114,168797668231356120405593561662920270807068),(1119,572010483016982557),(1121,4575283464424686731308),(1122,4685981958111478079561),(1123,1139533865389334624),(1124,262472306053458114634320543810),(1127,4464621033075656753200),(1128,572010484829167671),(1130,954832948380311636),(1131,572013783632502857),(1133,626454483561356895021456293920),(1136,819723859241910313),(1137,7822239195716244652073),(1139,455617247499208736162452267081),(1144,1148557008301629628),(1147,62126568054816),(1148,572019278774345760),(1150,69827377725500),(1151,69822679744544),(1152,1116961435118608425),(1153,69822679760934),(1157,5839020054),(1159,2150148367250544283765036835766278),(1160,508960090515644448),(1165,69825498636343),(1169,563003284903239712),(1173,100061262823465),(1176,136901412503606),(1177,468430990793498671),(1178,29139004432392),(1180,1044925281893040220),(1182,9194176534),(1183,69827377856604),(1184,69822679785510),(1185,139104396042404),(1187,69822679752751),(1188,91817744195634),(1189,62126433837088),(1191,69825498677335),(1193,508960090381426720),(1194,6510067772),(1196,463918594536169513),(1197,8560329651539981877303),(1199,633902372972501819284898897942),(1202,51133398310982),(1206,72542264363739312596639814),(1207,68727664943149),(1209,508946893288841254),(1214,1134976933408022583),(1216,572019281593032745),(1217,138552894521398),(1218,47834460635191),(1220,138555176222816),(1223,100061262823445),(1225,9150593932853005426708),(1228,544979540276461609),(1230,32989040254996),(1234,468430989786751023),(1236,463918595274473513),(1237,9371594577066536345673),(1238,68725651431484),(1241,139646433239073),(1242,2576175536713659888931101622157374),(1243,508963386433019940),(1250,69826370789398),(1251,5704491016),(1259,1139533865390080096),(1262,1842040974185308206),(1264,100061397295158),(1265,138550679412790),(1266,563003286044188704),(1267,40135865663495),(1275,1044951674131873844),(1279,1751958533391704108),(1280,24741763350557),(1283,118761550749717),(1284,16711139382),(1285,68727060627497),(1286,77380660763244850986950711),(1288,47833453879334),(1292,819723858168496182),(1295,40134791921671),(1297,436889299586457629),(1298,120960574455941),(1300,4686036001855554265096),(1302,69827176546359),(1303,140204376522806),(1307,563017031214342189),(1308,311992929939422362203222278210),(1309,9371981886633818906665),(1310,50583239294995),(1312,990910679572586548),(1313,16912982191),(1315,1842008535035191302),(1318,69822142816288),(1320,68727060373533),(1323,47832447033364),(1325,468414496642506790),(1329,68723436609568),(1330,8389001245),(1332,563009331076177940),(1335,4058752127208035762198),(1341,7895769475630026637385),(1342,314470321470415540720478142508),(1346,1139547059529613432),(1347,69827377872990),(1351,314474553079809162984198832194),(1354,572025877857533981),(1355,126451958226985),(1357,140754468872380),(1358,572025879736934494),(1359,463918595878494230),(1360,4058752127208035786790),(1361,563012082002665501),(1364,455617247499249269109257125975),(1367,309519165997544756919495245870),(1368,69827377872958),(1369,138553900974141),(1370,16912023613),(1373,436896997912944662),(1375,123314603042287727034376258),(1377,68726724984883),(1383,572010485164662857),(1384,4161200147),(1385,69822679760918),(1386,572010485097603104),(1387,69825498415159),(1388,391851654649405462),(1389,117656133484605),(1391,1823994134915096582),(1392,68722228437009),(1393,572019281995833361),(1398,314474552821442126820361445408),(1399,40134926139414),(1400,16912310332),(1401,4899110929),(1402,8389484636),(1403,17613751723477725221684742364699222034),(1404,69827176046639),(1408,9999482888),(1410,2271892347914856037619194541916176),(1411,1179681),(1413,40135731363845),(1414,1946337300),(1416,8389361723),(1417,468430992672219143),(1418,46731995906053),(1419,68725651185684),(1421,8032148671856153285989410246230045),(1422,88859811125191751070040070),(1424,103911432462368),(1425,69825297080375),(1426,8523595835),(1428,572024229395554336),(1429,69827377455136),(1432,40134926139412),(1434,30239321489415),(1439,572024229395554366),(1442,9335047914476721348704),(1444,33854018585804027250196524),(1445,68727664525357),(1447,1819512527466668073),(1448,69822209974304),(1450,136347831435325),(1452,14647012062339306545173),(1453,9150598491986426708088),(1456,1013423728363749521),(1457,122408425186410819356295234),(1458,119688342092277903713206338),(1459,1139547610023633084),(1461,52232909922372),(1462,1135033558257049705),(1464,132506721820724),(1466,1035927977974374454),(1469,8388976657),(1472,69827377520690),(1479,17614360195764928077450771906454241284),(1480,38387564205351728073539616),(1484,68727664902197),(1486,68723033874464),(1487,828762947890700311),(1489,508963389319012425),(1490,572019281996005438),(1493,117110337478708),(1499,563003285842878496),(1500,68725651120160),(1501,52232909922324),(1503,5839020087),(1508,69822679785494),(1510,69827377668125),(1511,69824827285557),(1513,68725986992195),(1515,6509740052),(1518,819723857899986998),(1520,67074706038837),(1525,9445881516150320775343),(1529,37783433377475084505653318),(1530,4058752127208505663561),(1534,1148550411231920273),(1538,66525352976425),(1539,8120721449),(1546,14429438019),(1553,123153825849411),(1554,69823015346208),(1556,436896996301971476),(1557,1139547610023633044),(1560,69827377741879),(1563,572024230469492791),(1568,139104396050596),(1569,508960089911697440),(1571,572025879736934455),(1574,40134120751121),(1575,47832447057928),(1576,572025878663061559),(1577,140204713058492),(1581,66528037658665),(1582,1139534415213011092),(1584,123314344747336099095494722),(1585,468430988847120391),(1590,139104932995284),(1591,5839044627),(1592,56630687899667),(1594,4058752127208774099017),(1599,311992929976338370547801489474),(1601,47832447107091),(1608,1139534415213011140),(1613,2576128491667288936085707345477676),(1614,53332622811168),(1624,262460819745340580137078677510),(1625,8389484597),(1627,16711139430),(1630,14905446626106859135008),(1635,14227513365),(1636,2150173130585465956269840052797468),(1640,572004986935435337),(1641,12281954332),(1643,13503521126143398363185),(1653,4464575966839121977352),(1660,16643981345),(1661,29140078297108),(1662,1842018981268070406),(1670,69822948048925),(1674,468414496642506788),(1676,68725584339012),(1684,572008833883758630),(1685,47833453936695),(1686,508967238012370989),(1695,6510067760),(1700,572024229798355023),(1707,4899127313),(1708,68726724927508),(1712,8389492795),(1718,7181320242),(1720,122105344938054601393897476),(1722,8560329651540653170743),(1725,1639378441399410732),(1731,4685981958111276752969),(1737,17113595932),(1746,572024230469156911),(1748,807160482324201356930176049158),(1753,855785096552431751),(1754,139104395993301),(1755,68723637968928),(1756,1819512527802261548),(1762,139646433140757),(1763,1116958685869342761),(1765,1139547610023633080),(1767,1153061708514443439),(1768,16711139400),(1770,727940178971584252433408524311),(1772,9371513499628188876822),(1776,14905541230839514759200),(1777,1819512527668027438),(1784,2535563671855448907461402672087084),(1786,5192928275054083547768540738543638),(1788,123157584068704),(1793,7583793169),(1812,1819512527667970077),(1815,262463237855265752722788368388),(1817,3763527634444456624148),(1818,4685981960860659482665),(1819,589857),(1822,47831507533831),(1823,53331213230100),(1825,40134926114836),(1827,1035883995092934709),(1831,136904231075936),(1837,131956831232041),(1843,1080963974248079414),(1850,119861063303365),(1856,15503179804),(1863,69825095983126),(1869,140204376522854),(1870,136349106503689),(1874,1153061708514320559),(1880,463918595274367017),(1882,8486511133005321936967),(1887,126450683093025),(1890,436891499951816733),(1895,62871669742819887916654734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610890 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25942f08ba31991 0x356458b826f0ace 0xd042ab853b0016 0x332207dc2cb0062) (w 0x33c4d6858b17e6 0x22b454f8a6f03aa 0xd042ab853b0016 0x4040d240cf8062)) (q (w 0x291c06481028203 0x1d6c06780e701f6 0x14ec00582cb00de 0x402037c0310682) (w 0x135403740cf8192 0x254023802b00f2 0x1f244018aa080df 0x259451b85af0b6e))) (q (q (w 0x5c63f860502b6 0x26a403f899907d6 0x31c42ab806f180e 0x18a402380950682) (w 0x135429d802b0092 0x1db2015c03100f2 0xac40c887902be 0x19fc4998ab08057)) (q (w 0x235c3ba882714fa 0xb0c1a08535068e 0x132c0b340478062 0x1dd402386e30192) (w 0xd0429a834711ae 0x1522024c03118e2 0x1be2dc85bb07c6 0x1e642f821f0ecd)))) (q (q (q (w 0x1cc086814d0731 0x1d1a039c21d02c6 0x25240de407f8282 0x58c039807f04a6) (w 0x109412d8031043a 0x3140a0876480e7 0x17ec03c829d00e6 0x1ce00c80310056)) (q (w 0x5601581b50029 0xee203cc0d110b5 0x541768bc90576 0x210200ac07304b6) (w 0x116410e40739c8e 0x5fc12981bc80ff 0x212c20089030e9a 0x96c10e816300fe))) (q (q (w 0x1cc14e8cc7084a 0xc401585fb002a 0x23443b40158032 0x27c4a1889280e7) (w 0x57c095407f8be2 0xc4039841700fe 0x21ac013885c80ff 0x9e0188025109a)) (q (w 0x2363f585f10ff5 0x9e002807f004d 0x1e42f8815f0ee5 0xac0028015004e) (w 0x20340af8766802b 0x5414080be804f 0x1e42fb812280f3 0x7f200ac031002a))))) (q (q (q (q (w 0x1e64068767018a 0x5442985f10099 0x224c2f8885a802b 0xc402e8e3280ff) (w 0x48c2d284350eae 0x541708031086a 0x17d403c40158062 0x231c511876280bb)) (q (w 0x5600a803100ba 0x1e400a85f501a1 0xc401c818f0056 0xc460381ca802b) (w 0x1762a980148073 0x1402e823d0031 0x17630180b28033 0xe941de882706f1))) (q (q (w 0xb2c47e86031732 0x17e42fb885080f3 0x72c3f640198032 0xd3204accb3000a) (w 0x23f41d283bd104e 0x2ce3018b990596 0x25465981cb1bf1 0x123204acc23179e)) (q (w 0x3fc2f18e8f19a2 0x1d440488b9d065a 0x18cc0af82e900f2 0xb2c47e83a51966) (w 0x23c03cc6031732 0x16b402e809509aa 0xe4005807880bb 0x32cc02e8541180e)))) (q (q (q (w 0xc401585ad0032 0x17c44354019802a 0x32cc0c64039909e 0x9c2f78019002a) (w 0x310200ac0151966 0x3c417b401987d2 0xdbc19f851f07fa 0x884201849b06e6)) (q (w 0x1a9c5c786ef0e0a 0x7c415e8de30102 0x26744a0800515a2 0x96c10c82ed043a) (w 0x2bcc08f85350502 0xbbc69f40278062 0x97c09c405d80e2 0x47c01e867d057a))) (q (q (w 0x19467d8107004e 0x1740a7810d00da 0x1201ec0310a6a 0xf601e805d8dd2) (w 0x4f442d80d1109d 0xf4013811f02be 0x17401585ad002a 0x198420181e0804f)) (q (w 0xee201ec6a70da6 0xbb456983cb1c5e 0x2ec064825b0432 0x1e6369823280bb) (w 0xc541778091013a 0x1aaa040c535061e 0x2d4201ec535007a 0xc429a803d00e2)))))) (q (q (q (q (q (w 0x4f43b14071857a 0x47c02ec53500ba 0x5401380c50062 0x9e01380c50eb6) (w 0x9c05980c500b9 0x16b400a8031023e 0x2e74658405d8056 0x2f84292810504ba)) (q (w 0x2418f84d11702 0x180c059805d0636 0x16b408f80270776 0xc400a85350056) (w 0x1d8c2f88772804f 0x23e17f815f00bb 0x30544024095804e 0x8aa013c027012a))) (q (q (w 0xed45fa88ad0b2a 0x155c6388535095a 0x25601888d70682 0x53c4a787a51169) (w 0x3643fc40b3895a 0x57c023800281b3 0x11e01883410aae 0x1c601880710101)) (q (w 0x9b42f18101153d 0x1c4163831503d2 0x14d400580c918e2 0x1c601883410aae) (w 0xdbc1b884b30861 0x52c07f8105115a 0x235c023809500e2 0xd042ab85350b5a)))) (q (q (q (w 0x19408b40478062 0x1a3434986570da6 0x2a7c025821080e3 0x17842f18c750a4a) (w 0x155c29a816904e2 0x1f32025c0310682 0x8744ce8b0b03e2 0xd042ab8c7101d2)) (q (w 0x1492040c0310586 0xb542f08c750422 0xdbc017827304e2 0x155c29a800100da) (w 0xbe01882c30682 0x12c16a880f14d1 0xb0c040802f00e2 0x31c429a800b0682))) (q (q (w 0x57c001402f8062 0xc41a08557005e 0xf240d3829e805f 0x2a7c53785df0826) (w 0x31c41a08535115a 0x324080804b8062 0xd042d68047005e 0xbe01885350016)) (q (w 0x32c439288270b35 0x3754161821b0d42 0x242c0eb8c750a4a 0x2418f8bbf040e) (w 0xd042ab802f06fa 0x14d401585ad004e 0x1ea2004c031002a 0x9e018818708ba))))) (q (q (q (q (w 0xbe0b285811a29 0xbdc31886090969 0xc243828a5b0a3e 0xcfc3d78de3060a) (w 0x8f40178b31068a 0x1d40d78c07004e 0x11e71f80310a6a 0x1ebc13785e11625)) (q (w 0xff41ba80c08103 0x19c443865b022e 0x1a9c36986ef0df2 0x2bcc1e98de30612) (w 0x266440b839b02be 0x20471f8b31008e 0xbc013823d035e 0x14d460380750212))) (q (q (w 0x6bc04082cb0062 0x4246038027047a 0xc429a802f00ea 0x5401585ad011e) (w 0xbe0048031180e 0x301c29a80790d55 0x32406680750062 0x1a0c08840478176)) (q (w 0xac42ca8461096a 0xba4305812712aa 0x1e615e825d164a 0x11c0b282371a29) (w 0x9c0d7823d00f2 0x1d40188c070a6a 0x172013c0bb018a 0x540178027018a)))) (q (q (q (w 0x24d400140278012 0x235c2568049160a 0x5c00580750b5a 0xeac60389a90736) (w 0xd042ab85351332 0x2c5c001402f8062 0x136c63f896502be 0x26a41cd80171662)) (q (w 0x155c29a89990756 0xc4603802f0682 0x2c017804b019e 0x2460380270682) (w 0x16b401880150a6a 0x1c7c36f40038056 0x52476286c116c6 0x56250812e8013))) (q (q (w 0x5e08380450219 0x9e001815f0ebd 0x20ea015c4eb10ad 0x20c4013402f8be2) (w 0xe00187fd0006 0x8f2013c5f90fcd 0x9ec429403184f6 0x60c177840a808b)) (q (w 0xda2023c5370b2e 0x28b402186350bb2 0x20aa021c2ed023e 0xbc41540498642) (w 0x12e012884c805f 0x1d9203cc5c310a1 0x364c3b94081875a 0x25609a805c811f))))))) (q (q (q (q (q (q (w 0x1cf42638ea50029 0x5642e863b18a6 0x1fa05dc2bb117d 0x30642d898312fa) (w 0x2b5c0a084ef05b5 0x31600182ed057e 0x3274059807504ad 0x239c46b82931352)) (q (w 0x12b40a7883916da 0x2084440891b01b2 0x17dc00184350246 0x10d420b891b01b2) (w 0x129c14f40b38182 0x34ac17584e918e2 0x3a455d85350682 0x3362f781228193))) (q (q (w 0x30421a88210192 0x20e42d680b31126 0x39e2f980d8819f 0x224c0608435019e) (w 0x281c08340cf8166 0x17ec22888391036 0x222c21a814f09aa 0x39c06080e9019e)) (q (w 0x30421a80b31126 0x21145688af68167 0xc3c16688ff128e 0xa9c060c2ed0286) (w 0x208403f87711072 0x256c09140cf9102 0x10d41f488390d9a 0x2712073c0cf05da)))) (q (q (q (w 0xfb408940f18b12 0x39c44580f10246 0x39e06780e9086a 0x17bc0918b6d1419) (w 0x2cc43486431072 0x39c44980cf086a 0x20840e2812a8167 0x222c06684351102)) (q (w 0x10d407388930166 0x15cc37e40b3819e 0xa342c7835b009e 0x13b47478d2b15a2) (w 0x1ac07482ed138a 0x4aa027c53d0486 0x20e403a810b0286 0x33c21a80e90166))) (q (q (w 0x41c0ce8b9e80d7 0xaec05b8023061e 0x15c14984df0892 0x33c21a806b01b2) (w 0xb408040238006 0x26a459883410216 0x8c41c802d80ea 0x17dc02b812316da)) (q (w 0x33c21a806b01b2 0x8e0018821082e 0xbb44e280df0831 0x10a413f406b8b12) (w 0x20b415f875e8167 0x1c0178053019b 0xba067c8310046 0x3364188007019a))))) (q (q (q (q (w 0x17d4132806b105d 0x1c01780cd088e 0x33601180cf106a 0x2ce00180b30c49) (w 0x1db2067c0030341 0x34fc08e89a5018a 0x47c176814f0282 0x1ac3b340c5800e)) (q (w 0x1d94223876d0bea 0x1c08f80c1018a 0xada035c281000a 0x1b4c19740c58bea) (w 0x218c1e182350ce6 0x174073c133025a 0x206c1f8891108ae 0xa040028417029e))) (q (q (w 0x3ee003802b05fe 0x1641978153041d 0x11140a182410e9e 0x3cc02e81b315e6) (w 0x111c2fa84c3016e 0x3ec4358c5d0232 0x1c03582ff0056 0x31414080050be2)) (q (w 0x1660668023019e 0x8d40048e291bc1 0x53c2728b910eb2 0x1ae3fa800507e2) (w 0x2a41f584551191 0xd4c39c836b1cea 0x37c22280bf0676 0x1d641928b0d003a)))) (q (q (q (w 0x324405b80d70972 0x317408c849d088e 0x234002806b0fda 0x1ae00187f5000e) (w 0x33c2fc87e71cce 0x16601180590062 0x8c02c84170091 0xc0d080228153)) (q (w 0x115c0738762818b 0xfc440d814f09ca 0x14ec0038805082e 0x201406080b481cf) (w 0x7cc3a240b5800e 0xaec0448e030022 0x2174478863d0712 0x39c4278b45016a))) (q (q (w 0x3140038857082e 0x16402280230152 0xc3c5cf81068023 0x2dc02b8089832e) (w 0x137c22482bb098e 0x16400880d90526 0x9a008c0030046 0x61c3b34027819a)) (q (w 0x2cc4577856f07f6 0x301c003814f023e 0x2bba02cc0030a82 0x15046038b3107f6) (w 0x21dc0c389b30006 0x2444aa405980b2 0x301c0048a011c52 0x4f4004c14f149a)))))) (q (q (q (q (q (w 0x9c2fa80590062 0x1c0c01180110be2 0x17c401185f500b2 0x1aa018c011004e) (w 0x3043b240598bf2 0xf2054cc0700d7 0x1d943868a011a1a 0x15c598810b014e)) (q (w 0x21ac6038075082e 0x14c2fa885f0be2 0x11c05487ed0006 0x14c2fa886b10be) (w 0x440138031009a 0xf601180070be2 0x2c43b684190ecd 0x2a462e84470bea))) (q (q (w 0x13460382ed0182 0xc00385f10a82 0xc400880270046 0x150402c4031807a) (w 0x44013804d0062 0xf401180070be2 0x25cc248808c8063 0xac12185f90bea)) (q (w 0x17c4013803d0062 0x9e0088023000e 0x4400380090ec5 0x8c20b8049008a) (w 0x1c0138015004e 0x122004c0030046 0x252c15d88db07e2 0x14f420b814f0486)))) (q (q (q (w 0x1c008800910ae 0x187a004c0270046 0x443b1814311f2 0x1c0138009109e) (w 0x2c8447840158046 0x1d8c0a1801510ba 0x1c004884f0c3e 0x5600880270046)) (q (w 0x2cc405c80670549 0x1d8c12188050092 0x3642fb80570246 0x24427861f002a) (w 0x105c0088027008a 0x1e0018023000e 0x2600385eb111d 0x932008c00304fd))) (q (q (w 0x21f405d8011016e 0x20dc3fb876f029e 0x18b42fc80050bd6 0x1c1df8003000e) (w 0x8b447f40118bd6 0xc31685030082 0x5427980b2802b 0x16c448814305da)) (q (w 0x207c25c876f00aa 0x111c64885f101ae 0x219c62e8119093a 0x17e42f587f70022) (w 0xc00480070c5a 0xc1bb82288023 0xa040df876f0176 0x17d443985f11122))))) (q (q (q (q (w 0xbec0088007106e 0x23e44484015800e 0x17c467c87f71112 0x5443385f900a6) (w 0x17ac0088009000e 0x92c007881e8013 0x2eac263829501ae 0xa4c26f844907d2)) (q (w 0x246c46287f71112 0x3e001862d106e 0x17dc1f68d750fed 0x89a007c00f10e6) (w 0x54c5d584c70052 0x12943fb829309be 0x2b8c6c3838f0e96 0x222441b88730d0e))) (q (q (w 0x46001849d0146 0x56001862d04fd 0x1fdc00a82bb1849 0x21403d40158bee) (w 0x35c1898083103e 0x5740bb862d002a 0x355c3a5815307da 0x22242fb87f705da)) (q (w 0xc41b849d0146 0x17dc3fb80e919f2 0x216400788670022 0x3e003888f0012) (w 0x314c1ea829503a5 0xc2ba83e90c76 0x20dc362842c8023 0x2dc6148a2e802b)))) (q (q (q (w 0x44444876f002a 0x2442c84d508a2 0x1c0078891111e 0x1a1c1a08df48023) (w 0x1fdc2f780e910e6 0xe242f98889097a 0x219c24e863d0e7a 0x20dc00788910022)) (q (w 0x1c447800910b2 0x12b414d8b1a801f 0x460a7881d10fa 0x1fdc00aceb11d35) (w 0x1dbc00888910be6 0x1c0048859106e 0x36d44334011801e 0x8e003888f0022))) (q (q (w 0x16ec21981f91295 0x21cc6c385890962 0x90c40e85f700ae 0x9e001853f079e) (w 0x61458682a10629 0xf444b9876f19f2 0x21f401387f701d2 0x20dc0048859103a)) (q (w 0x3c01188890486 0xaec6e34027800e 0x2224013889111e2 0x3c00888670046) (w 0x702003c007111e 0x28441b8817f00c2 0x262448d846c801f 0x2405085ed0ff2)))))))) (q (q (q (q (q (q (q (w 0x191414b4011800e 0x8e00185510532 0x30ac6e5827516cd 0x5cc41640278006) (w 0x361c1a0896c8053 0x24444384031895a 0x12b411281450062 0x113c43240318c52)) (q (w 0x8c2f680290062 0x9c00480a10bd2 0x2a6a018c011000e 0x175a01ec003052a) (w 0x139439d83df09c2 0x1fba022ceb107e6 0x11625680450fc6 0x11442f8eb10fd9))) (q (q (w 0x17b43458029007a 0x17a42ba86450a9a 0x2aa441a403d804e 0x17a43f3827d1cb6) (w 0x20bc00188a1095a 0x116013882d0bd2 0x361c75885ed0fe9 0x3afc2724047895a)) (q (w 0x12b4023887107e2 0x3ac40a340478bd2 0xf4022804710be 0x2405085e90062) (w 0xc60088007004e 0x20ec2f6854510ed 0x8e2f480230bce 0x223429883f1001d)))) (q (q (q (w 0x18b414c85510bce 0xc1a080231d62 0x440188dd11412 0x393c00380090142) (w 0x1c0088031004e 0x1e0038031196e 0xfb41f083550a1d 0xc31680070c1e)) (q (w 0xa0400280948013 0x461a0895e801f 0x2d2c0a88db7003d 0x7e1768d3f029e) (w 0x8e3018281000a 0x180c4178d49003d 0xbc418882d0bea 0x1c14080051056))) (q (q (w 0x2a3c0fa8120803f 0xbcc3018831105a 0x5542c48a9d05e2 0x9e1408005000e) (w 0x9c41881411059 0x17d44174027803e 0x7c013852f1056 0x8c003401f805e)) (q (w 0x35c13c4023823e 0x180c6a48022804f 0x140354031800e 0xc44308281007b) (w 0x3afc5944031803e 0x1c30185f50046 0x17d442f40238062 0x8e0188023008b))))) (q (q (q (q (w 0x21441f0856508d1 0x18b40188023109e 0x34fa011c003000e 0x53c5a58b3f0746) (w 0x180c140800505da 0xe400780068063 0x311c09f400f8046 0x8e00383f10e3a)) (q (w 0x1c0118c470089 0x29ec4274023803e 0x7c00780070046 0xfc438e805c8047) (w 0x7c00780230072 0x44c42f400f800e 0x21941f4882d0d9a 0xc3200fc00718a2))) (q (q (w 0x1b8a011c0070502 0x19e407c84151ada 0x42c07e806501da 0x4d45eb89230f4a) (w 0xa0400280c9029e 0x7c00180e9094e 0x3c0118417000e 0x13740ee885e8047)) (q (w 0x8c435882d0bde 0xca00fc00f003e 0x10fc36486df13ba 0x19e413184151ada) (w 0xfbc08580fd03be 0x53c09a8bd70d0a 0x3a42538281000a 0x3c00384170006)))) (q (q (q (w 0x2b7c0194023803e 0x1a2c52b82d113ce 0x218414080050eca 0x8c003800f105a) (w 0x2ad4009400f803e 0x183c01782ed0ebe 0x1ef44da401f800e 0xcec28587750aca)) (q (w 0x37c3b18447088a 0x30c45a584a5015e 0x1430182ed023e 0x7c26a862d0502) (w 0x8e00183e9000e 0x1d8c3b3805f160d 0x85447f827f05be 0x8c35282bb0582))) (q (q (w 0x1408f862d082e 0xf241768b4b0502 0x1746188603145a 0xfda011c003000e) (w 0x8e01187630bea 0xec0a984a30039 0x1e0c3a785611482 0xe600185f1088e)) (q (w 0xe442e8bfd0e89 0x79c5bd8bb908d6 0x31345ac8af28073 0x27fc35386af048e) (w 0x84c17682e70072 0x29945788013045a 0x183c01182d10286 0x1c00f8281000a)))))) (q (q (q (q (q (w 0x8e060876c8027 0x14009802b10f2 0x4e007801f0502 0x2b64146851f105d) (w 0x180c1768a2d0226 0x2dec334403981d2 0x2e40ef86610d56 0x42c07e8a631022)) (q (w 0x20c43af8143161a 0x1c0748281000a 0x9841a1842a8077 0x2b645a5828d0ab6) (w 0x1b341768a2d15a6 0x772023c0e90c06 0x2b0c58e40498a6a 0x279c04e83290a0e))) (q (q (w 0x299405c810b1022 0x23c52b82d10286 0x1240748281000a 0x1c01d804709aa) (w 0x2aca009c00f0026 0x12d43de856507c2 0x36944ee858f0e12 0x188c6188a2d02aa)) (q (w 0x183c301811f05da 0xee00180070c5a 0x50c026c3110065 0xec17f805d05a2) (w 0x13540038281000a 0xfb4417401f803e 0x3a402380f10072 0x42c0ef8ade8073)))) (q (q (q (w 0xb440a18b0d0066 0xa0400288310ebe 0x124047403381d2 0x7c00380390066) (w 0x2bc4026403989aa 0xcc01c82d10286 0x7c14080050c1e 0x3e0078013000e)) (q (w 0x94c0b040138ede 0x7e00180611d3a 0xce1688cf91849 0xefc007876f000e) (w 0x42a01cc00f10b2 0x53c508817f003e 0x21cc41b834101d2 0x314444888890bde))) (q (q (w 0x3c4338039000e 0x1a1c0088872803f 0x7c2d686530bde 0x1c3078c511122) (w 0x219c01c80e9106e 0xc0134011801e 0x46c5b881e4803f 0x373c5ad87cb0b8a)) (q (w 0x224432184bd09ee 0x9e00182e505da 0x9c67c8b55061d 0x18b400383e905f2) (w 0x460018011001e 0x2a8c2b4812903f5 0x1a4c355816b047e 0xb4452b80c315be))))) (q (q (q (q (w 0xd04508818b0026 0xa0400288730696 0x298c444883710fa 0xe4003800f0022) (w 0x24f402040138006 0x183410180dd033e 0x241c583b10b0a 0x183c00983ed07c2)) (q (w 0xe4074862d000e 0x3c67c80030022 0x2cac370890e8013 0xbc41785ff149a) (w 0x2d22007ca971062 0x1cc5588db71452 0xfec0c38181050a 0x3c03a8b310216))) (q (q (w 0x1454b8b350dda 0x30c2007c0030502 0x180c5268b2b0c36 0xc3c04f83948023) (w 0x2dc1fd82850bde 0x150403a8b310216 0x144c3768011005e 0xa040028417001e)) (q (w 0x1852007c003000e 0x17741308617093e 0x8bc1838309050e 0x61c1148ceb03d2) (w 0x50c71b876700ea 0x2d240c08a5a8027 0x28a45a582c10612 0x47c176846f145a)))) (q (q (q (w 0x150403a805d0c06 0x1400985131c6e 0x3c0a180070502 0x180c61b8766801f) (w 0x2994069800700ba 0x6fc003800f0486 0x36a2007c0090502 0x10546418c6f087e)) (q (w 0xa0400286d90cb6 0x20c4353401381d2 0x38f437680750026 0x42c4088a6301fa) (w 0x38dc009c00701d2 0xe6027834e804f 0x3a0201dceb10ecd 0x50c01d85430226))) (q (q (w 0x50c3b680270026 0x316c01c40278026 0x3c009814f004e 0x241408005000e) (w 0x4e1cf817a801f 0x9e2b3848b127d 0xefa01cc00f0edd 0x216401c80070066)) (q (w 0x50c6274033801e 0x20dc004876f00ea 0x1d62004c00f0066 0x1fb40028007026a) (w 0x141c1bc400f8012 0x2cac47e82590916 0xeec0a189e30067 0x1d6430785f50fde))))))) (q (q (q (q (q (q (w 0xe604680070fd6 0x11ac261815309f1 0x133c32689e311fa 0x16b401dc6290c1e) (w 0x3c3f584470072 0xe6004808d000e 0x50c4f18af90065 0x180c3ac860f14ca)) (q (w 0xda019c0070b5a 0x8d459588fd08ee 0x183c532814313c6 0x1d6401387f1000a) (w 0x105c01987f5079e 0x7342e24027800e 0x13240498beb092a 0x2994043822d05ca))) (q (q (w 0x1fbc0b88759000e 0x1fec32183e90bde 0xc26a87e7004e 0x11dc2db8244806f) (w 0x181c5888d6117e6 0x141a08c7103a2 0x8d411f80870fe2 0x35840e8404194ca)) (q (w 0x8d402081db0aca 0x105c5328087047e 0xdc3fa87590fe2 0x1c31684d5004e) (w 0x962013c0030fce 0x17bc2b287fb13c6 0x9c29a8b7503b6 0x183c31680390fce)))) (q (q (q (w 0xc00780070012 0x9642458378804f 0x8dc1178b2b11fa 0x183c532814313c6) (w 0x23400385ad0eb2 0x2343f584470076 0x9c0078009000e 0x1fbc0a1802c801f)) (q (w 0x105c01987fb0bde 0xce3ac87e7000a 0x1d640198a510fe9 0x1c00780270012) (w 0x3e00480270912 0x3dc14882e5010d 0x142019c75f004f 0xa4c0de81c10446))) (q (q (w 0x36ca01bc003033a 0x217201cc15505ca 0x214442b80390be6 0x137c01b83e90bee) (w 0x18b400f801d033a 0x1c14985f91756 0x9c3b640398006 0x1d9c28e8cd28077)) (q (w 0xec01380030526 0x17dc0ce80330072 0x7401b83e9000e 0x137c1498bab003e) (w 0xdc29680030c5a 0x137c00f8bab003a 0x76001862d0526 0x19ec06a800101dd))))) (q (q (q (q (w 0x42c35380a70cee 0x2cc43768a4d1656 0xc03a823d00ae 0x9e2fc882a8003) (w 0x722000c00100b9 0x19f450f834500e2 0x29c000870d00f2 0x1d402b8b310216)) (q (w 0x105c0138003180e 0x3c00e85f7000e 0x6e400340018012 0x13dc1c08bfc804f) (w 0xb943a0845b1076 0x20b40438ae10e1a 0x1ff43af8831156a 0x1c0138e3d0c1e))) (q (q (w 0x7402b8a0b106a 0x3c0008003000e 0x8bc0ca8d70804f 0xc54194870d15be) (w 0xb40718ab30ece 0x15c5988e3d0216 0xc60280750c1e 0x1c20b8001004e)) (q (w 0x24007801d0bee 0x3c2fb801d152e 0xa8c11181ba8003 0x14b41f488890646) (w 0x216440f8341006e 0x17e426f801f1756 0x21cc41b862d0526 0x400487f70bee)))) (q (q (q (w 0x17e442c400f8006 0x7600080090fee 0xe1c37186b10edd 0x21f440e8923176e) (w 0x7400780070f4a 0x43fb8057106e 0x1f2a00ec0030012 0x54c09d8b610236)) (q (w 0x7e0ab81e50df6 0x2945ad8a2500f9 0x3b3c10580850116 0x7c0bc825104fe) (w 0x43fb80f510fe 0xc0a984090012 0x1d2c08580df1602 0x1d4003876f15c2))) (q (q (w 0x1fdc02b8837001e 0x400e88670012 0x240444440098006 0x400780070012) (w 0x68a004c5eb0003 0xcd452184210b92 0x5bc300850f0a16 0x183c31682990aa2)) (q (w 0xc00085e9000e 0x21742178762801f 0x1fac00080070bce 0x108428540098012) (w 0x1c307850f066a 0xa475a8ad8803b 0x7e07482ed15ae 0x68c12989ab0e39)))))) (q (q (q (q (q (w 0x374443587731486 0x17a4003860f0bce 0x18b4007844d04ce 0xc00082990aa2) (w 0x17a400f801d004f 0x99c22682bb0012 0xa642a8800f0c5a 0x286200ec0030002)) (q (w 0x9c141401f895a 0x743f387ed003e 0x24003800f089a 0x8dc10a400f8002) (w 0xc5444f8a630792 0x1d9c5598143145a 0x17a4004860f12b2 0xbb40038603001e))) (q (q (w 0x1d9a00ec0010b5a 0x17a44ac887114a2 0x7417680070002 0x28ea00ec00f0012) (w 0x24007801d0bce 0x24200ec0010bd2 0xe1c4ee830f0de6 0x2edc49185970dbe)) (q (w 0x180c0a7879f1a92 0x1d640a98358803f 0x7c3f6864b0036 0x17a43f787f1000a) (w 0x2400387e71262 0x26000801d001e 0x7400488e10fe9 0x2003c007001e)))) (q (q (q (w 0x212a000c0070bda 0x9442681931882 0xc1f4862d0002 0x139c0ac8c60800f) (w 0x17540b083df00c2 0x1acc594858702fe 0x193c16d82ab0f2a 0x251c0f587cf0062)) (q (w 0x47c1878c41045a 0x9426a82ed11fe 0xfa431685ad029e 0x260018001000e) (w 0x3e44287cf00b9 0x401280070012 0x260008562800f 0x139c257898f0229))) (q (q (w 0x1fc4046800909c6 0x14003801b8fd2 0x2132003c14f0002 0x124a00ec0251236) (w 0x74075865511a2 0x73c348401d804a 0x743f487f10ff6 0xafc3b0401d804a)) (q (w 0x4012884d1086 0x61c5948cd6803f 0x2d3c19c82ab0f2a 0xbb408f88ff061e) (w 0x3c013c723029e 0x7c59a8b1501c2 0x16b40a78025000a 0x6c000801d000e))))) (q (q (q (q (w 0x1e000801d029e 0x6440348589048d 0x1a6c32d86b502b2 0x2ca45b28b6318c2) (w 0xaac59187950d66 0x7ac23d847905b6 0x1ad4123401b8006 0x25c67e856b157e)) (q (w 0x138c27384af022a 0x251c0f580e50036 0xcdc1878ad10f9e 0xbb408f88ff15aa) (w 0x7c012800f029e 0x90c013400f8002 0x167200dc14f11fe 0x153c0f883c1136e))) (q (q (w 0x90c69f8db90336 0x6c44686850a7a 0x21bc0708723197a 0x7c0078b35162a) (w 0x3e0a78001004a 0x138c257898f0f01 0x23462187f10012 0x1c00787e90fea)) (q (w 0x53c0008005003a 0x139c2548012800f 0x24e2004cb2909c6 0x3e00186030c5a) (w 0x53c47e82cf15d9 0x2b3c08783188027 0x51425b401b829e 0x7e16883f4803b)))) (q (q (q (w 0x21241b185f110b1 0x224400f80278002 0x6dc0008849003a 0x1fdc3b780011092) (w 0x212a003c007000a 0x9da00ec00118da 0x17ac050401f807e 0x7600e802986c6)) (q (w 0x6e0ec82d90035 0x1a018cdc50219 0x2bd4009401d803a 0x53c124401388f6) (w 0x179c46a884c8067 0x3c41d40398002 0xf74086400f88f6 0x3714579874f04a6))) (q (q (w 0xa642f3800f03fe 0x11ec0a7854d0c5a 0x812007c0030072 0x4c418883b051e) (w 0xc201dc039001e 0x179c03a8013029e 0x1401c800f0076 0x1fea007c007003a)) (q (w 0x157431685e703fe 0x4003854d0c1e 0x447140138006 0x7400787e70026) (w 0x4e176801a801f 0x21e400985e71119 0x211c41a85e910e2 0x1c00787f50002))))))))) (q (q (q (q (q (q (q (w 0x400f400f800a 0x18b414c85510006 0xd8c05040138006 0x761d687668037) (w 0x16b40cc401f90a2 0x4c2c685e7029e 0xc6000800f000e 0x17a472d8a5b1051)) (q (w 0xe60c382430b5a 0x90c0a7843911ed 0x1b5403181588077 0x32c05e83310896) (w 0xf9451c8bbb16d6 0xa3c4f28c4309ce 0xa40a788f908f6 0x396c01c803b1062))) (q (q (w 0x1c2f480050062 0xa6000800f0b5a 0x4c2f3858d10ed 0x26040ba40138bd2) (w 0x1c2f480290026 0x158c4a94007801e 0x1c3f3814f001e 0xc0b640078002)) (q (w 0x4e00184c6801f 0x27da014c0030391 0xc16f40318006 0xee00183968073) (w 0x18b201fc0030531 0xc02b40418006 0x1260018292808f 0x1122026c00309bd)))) (q (q (q (w 0xc1fd404f8006 0x1465e6876e8007 0x2d2c2f1826105e9 0xbb448183bb0dc2) (w 0x14dc30181870bfe 0xb0416785d280a7 0x156352889f1562 0x15e2e884d90839)) (q (w 0xa341e185e30006 0x14dc2ff89031a52 0x1417680cf030e 0x20fc012886b10c2) (w 0x7fa02cc001000e 0x1041f483c90f2e 0x140298c31145a 0x21a4301883f10c2))) (q (q (w 0x21ac432843500b2 0x1660038001004a 0x178c13080030fa9 0x28b202dc287051a) (w 0x2c4c286030a2a 0x1644eb884f0eae 0x1c41f802510d6 0x11600380450002)) (q (w 0x20fc0228081109d 0x219a022c0070002 0x11600380450bd6 0x40038081107d) (w 0x1160038045109e 0x16600080cf1095 0x17e02080191071 0x1402f80c10ee1))))) (q (q (q (q (w 0x33c21a807f1102 0x156c23981fe80bf 0x1400081931562 0x2122031c2ed000e) (w 0x10d4031406580a2 0x19e02f83e90082 0x4025820100b9 0xefc1f48041086a)) (q (w 0x17e02f85eb00ce 0x19e41480c10ec1 0x240c00185e300ae 0x156c2ca8d29051a) (w 0x1400084270a6e 0x61c1768435000e 0x21240db83f88007 0x17ac000800300af))) (q (q (w 0x1d9c060882e8007 0x10d4002811f0bea 0x390c01740038006 0x940258dc500ba) (w 0x9c44840698002 0x17ac21a800300d2 0x440a187668007 0x156c5a585f500a6)) (q (w 0x1400081931562 0x17c001860305da 0xc2f5800100ca 0xd5c02e401180be) (w 0x9e00084350096 0x40d681630061 0x9c001405380ea 0x17c02b801100be)))) (q (q (q (w 0x20a2001c0010bd6 0x40688483001a 0x14dc1dd805a8023 0x180c5a5855b030e) (w 0xbb45588c310792 0x1041f48062804f 0x150c0c0805280af 0x9c2a087e100aa)) (q (w 0x156c4158057037e 0x1d5c01a8ab1001a 0x943ee82ed0022 0x11400280010bf6) (w 0xecc02c40118006 0x43ab80d101d6 0xc601f8030804f 0xd61f480410002))) (q (q (w 0x44013800100ca 0x20f201fc0450006 0x14e17684d712b2 0x9c000803f00a2) (w 0x15602280030022 0x256456d8a950ec5 0x1542f4801f05da 0x44013800100a6)) (q (w 0x7e01f80450006 0x135a013c1f71079 0xeb4220403f803a 0x212402ac85900a7) (w 0x224202bc001006a 0x5642c8837002a 0x441e89c70ec5 0xeba02cc82b00ea)))))) (q (q (q (q (q (w 0xfc00080271d62 0x15c00a85e900b2 0x40018011003e 0x140114003808a) (w 0xac0018879106a 0x1db2008c003086a 0x215c0008847075a 0x7fa001c0030022)) (q (w 0xfa406787f917ba 0x1fd400087e90082 0x24ac3f440118006 0x4600880030002) (w 0x1a5433281890051 0xd200ac0cb017a 0x1fec01287f71256 0xc3f487f50022))) (q (q (w 0x1c41640038002 0x1c430803c8023 0x35ec20d40118022 0xfac19387130b72) (w 0xcfc0c5867f0cbe 0x2641c985db0c12 0x1e5417683db1166 0x19c0c580430b12)) (q (w 0x311c08f839307b6 0x1624000800505da 0x16b413284350006 0x3043b3401f8006) (w 0x7c417886d000a 0x262011c3e7003f 0x107424388c9067e 0x21f421a8023018e)))) (q (q (q (w 0x22cc30485db174a 0x21cc41b868705da 0x17ac00f80011092 0x7e00280070006) (w 0x8e6f88aaf06c1 0x8a00fc5f5003d 0x1dc2118d1907c6 0x20a2011c32b0196)) (q (w 0x3441540278002 0xa600f8011004e 0x6e3ab801b1509 0x9c000801f00a9) (w 0x20ba015c0110052 0x6c01585e9188e 0xc0008029004e 0x19b442c401b803e))) (q (q (w 0x214c06087de8053 0x400f8011000a 0x36c18b402b8036 0x4400380010056) (w 0x1d5a008c01b003e 0x444248a8500a2 0xc2008c01f0002 0x402080110aa2)) (q (w 0xa462380a08057 0x7442040298bf6 0x442f480291d62 0x7c00180010056) (w 0x12c42440118036 0x76008802e8037 0x7e42c802510b9 0xa6012800d10d5))))) (q (q (q (q (w 0x10d4014805310cd 0x6c003801d0053 0x7ba00ec0010022 0x371402e81b30286) (w 0xc012800505fe 0x4008801b003a 0x741df8858803b 0xa400d401d8022)) (q (w 0x7400080070022 0x3a42068dd8803b 0x179c42e884d10ee 0x400e85e90bd6) (w 0x943ee40118022 0x144405686de803b 0x25bc2b28091076e 0x55454e8301151e))) (q (q (w 0x1043f880050c06 0x443f480030b12 0x34b446140298002 0x121c23a836700de) (w 0x19f42088a3d083e 0x2c3400b810d00da 0x4c43ac898f0286 0x142c481270052)) (q (w 0xc2d68e670fe2 0x2343f380010fd2 0x1c2f587f7086a 0xe00880bf0022) (w 0x49c71a80230075 0x1d429f81b10462 0x1630182430b12 0x1fa43f382b50005)))) (q (q (q (w 0x1faa001c0110002 0x400187e913c2 0x326c54340038022 0x212a003c6130ace) (w 0x10400088470032 0x5e2fc80028023 0x5c42b80190ead 0x104000801106c6)) (q (w 0xd1c59580aa8023 0x23f418a848b08ee 0x210c023804b0c06 0x4420883d1002) (w 0x212200cc0030bee 0xe400b8019006a 0x442383e9006e 0xaec024804f0082))) (q (q (w 0x660088003009a 0x1840e183e90751 0x10418a822d021a 0x13c05b804d0576) (w 0x6400180470092 0x264c42c40118022 0x4e04480128033 0x13c05b804d0576)) (q (w 0x8e00180470092 0x212400d852f0135 0x5c41e88011086 0x212c00185f71082) (w 0xa600080110046 0x9c42685310a39 0x8c42580290bce 0x17dc0008841107a))))))) (q (q (q (q (q (w 0x5c00880030092 0x400987568047 0x13c05b804d0576 0x5c00180470092) (w 0x17dc1fa83fe8027 0x13c05b804d0576 0x4400b80030092 0x2dc00c80230026)) (q (w 0x5c0018049009e 0x4dc54340198046 0x19042c488fd0e8a 0x343f0801d0c9a) (w 0xaec2fb8001004a 0x11c00885ad009a 0x183c01180170006 0x14a008c0190026))) (q (q (w 0x216400c80230002 0xc2f68011002e 0x38d40cd86588023 0x252c5268127119e) (w 0xc2998243008e 0xe1a009c5890022 0x2cc418e810f002a 0x56008853700ea)) (q (w 0x180c23d8009127d 0x12141ce400997a6 0x19840d48b310822 0x4200ccc630ad6) (w 0x76000801b0bfa 0x8f456a80151055 0xa042fb8851100a 0x441e801f10b2)))) (q (q (q (w 0x275c00b8003008e 0x5c00087570c3e 0x1b3c0078018802b 0x2cac35386ab0d1e) (w 0x293458a80150dda 0x11c42c801f0a6e 0x201411e8001107a 0xa0400b85f710a2)) (q (w 0xa007c0110006 0x17b400740158bda 0xb4414400f8006 0x17dc42085371002) (w 0x11c00780011092 0x11f200cc0110006 0x11c00586ed0012 0x641b180110006))) (q (q (w 0xcc4334009801e 0x2600780190012 0xd8c004800d0ded 0x260078019081a) (w 0x2400e80250721 0x17b400780010032 0x2c5420740098006 0x8243698567155e)) (q (w 0xb041778091151e 0x162400982b3000a 0x7c29983150626 0x8f4402885110b2) (w 0x17dc1408001107a 0x90c00b8003008e 0x4a002c0110012 0x4400485330136))))) (q (q (w 0x200442088490036 0xc2fb80011086 0x5f40034001800a 0xc4c17782e912de) (w 0x90c02385890c06 0x21cc43e881d06c6 0x17dc0028001098a 0x8400880090006)) (q (w 0x140008363098a 0xa80090022 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h32 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4081,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1105 85),Z2046,(R Z3104 u122 122)⟩,⟨⟨(R Z270 u5 5),Z4158,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1341,Z2344,Z3441⟩,⟨(R u12 Z567 12),(R Z1601 u96 96),(R Z2511 u50 50),Z3753⟩,⟨Z941,(R u37 Z1880 37),(R u114 Z2797 114),Z3989⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4099,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1154 u151 151),(R (R Z2142 u58 58) u170 170),(R (R Z3206 u122 122) u125 125)⟩,⟨Z403,(R (R Z1446 u76 76) u96 96),Z2372,Z3506⟩,⟨Z683,(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u59 59) u179 179),Z3823⟩,⟨Z985,(R u37 Z1910 37),Z2839,Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1199 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3296⟩,⟨Z469,(R u32 Z1504 32),Z2413,Z3602⟩,⟨(R u12 Z788 12),Z1773,Z2667,(R Z3906 u100 100)⟩,⟨Z1039,(R u37 Z1961 37),(R (R Z2885 u64 64) u184 184),Z4031⟩⟩,⟨⟨⟨Z141,Z4135,Z141,Z141⟩,(R u57 Z1248 57),(R u37 Z2291 37),Z3325⟩,⟨(R u12 Z515 12),(R (R Z1547 u78 78) u96 96),(R (R Z2457 u44 44) u176 176),Z3663⟩,⟨(R u85 (R u65 Z868 65) 85),Z1825,(R u101 (R u85 Z2736 85) 101),(R Z3950 u78 78)⟩,⟨(R u85 Z1069 85),Z2016,(R u57 Z2927 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4085,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1109 85),Z2057,(R u57 Z3117 57)⟩,⟨⟨(R u79 Z334 79),Z4162,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2348,Z3447⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1620 32),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3757⟩,⟨Z946,(R u101 Z1889 101),Z2811,(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4103 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1171 85),Z2161,Z3211⟩,⟨(R u1 Z417 1),(R u21 Z1455 21),Z2385,Z3522⟩,⟨Z689,Z1725,(R (R Z2620 u59 59) u179 179),Z3866⟩,⟨Z995,(R u101 Z1932 101),Z2855,Z4017⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1214,Z2252,Z3304⟩,⟨(R u12 Z473 12),(R u32 Z1512 32),(R u79 Z2418 79),Z3613⟩,⟨(R u32 Z793 32),Z1784,Z2680,Z3913⟩,⟨(R u21 Z1048 21),(R u37 Z1972 37),Z2900,Z4036⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4139,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1296,(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨(R u12 Z522 12),(R u32 Z1557 32),Z2469,Z3670⟩,⟨(R Z906 u50 50),Z1834,Z2768,(R Z3955 u78 78)⟩,⟨(R u21 Z1077 21),Z2022,(R u123 (R u121 Z3027 121) 123),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),(R u57 Z2074 57),Z3178⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,(R Z1388 u89 89),Z2353,Z3493⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3774⟩,⟨Z959,(R u101 Z1894 101),Z2815,Z4000⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4108 u100 100),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1189,(R (R Z2168 u105 105) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),(R Z1470 u157 157),Z2394,Z3546⟩,⟨(R Z694 u142 142),(R Z1735 u50 50),Z2653,Z3872⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1937 101),Z2863,(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1224,(R (R Z2274 u76 76) u100 100),(R Z3315 u96 96)⟩,⟨Z478,(R u32 Z1516 32),(R u79 Z2427 79),Z3637⟩,⟨(R u32 Z797 32),Z1791,(R u114 Z2688 114),(R Z3941 u78 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z2908,Z4040⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4150,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2333,Z3359⟩,⟨(R u79 Z550 79),Z1566,Z2478,Z3742⟩,⟨(R u114 Z922 114),(R (R Z1843 u44 44) u164 164),(R Z2776 u50 50),(R Z3959 u78 78)⟩,⟨(R u21 Z1081 21),Z2028,(R u123 (R u121 Z3037 121) 123),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1141 21),Z2135,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z379 u136 136),Z1435,Z2361,Z3500⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1666 1) 37),Z2606,Z3816⟩,⟨Z968,Z1905,Z2829,Z4008⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4112 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1194,Z2188,Z3291⟩,⟨(R u12 Z460 12),(R (R Z1496 u89 89) u125 125),(R Z2408 u15 15),Z3553⟩,⟨(R u79 Z772 79),(R Z1760 u100 100),Z2657,Z3901⟩,⟨Z1033,(R u101 Z1941 101),(R (R Z2880 u64 64) u184 184),Z4027⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1232 u96 96),(R u37 Z2281 37),Z3319⟩,⟨Z505,Z1520,Z2439,Z3645⟩,⟨(R u21 (R u1 Z842 1) 21),Z1819,(R u37 (R u21 Z2710 21) 37),(R Z3945 u78 78)⟩,⟨(R u85 Z1064 85),(R u101 Z1997 101),(R u57 Z2923 57),Z4045⟩⟩,⟨⟨⟨Z173,Z4154,Z173,Z173⟩,(R (R Z1336 u89 89) u122 122),Z2340,Z3417⟩,⟨(R u79 Z556 79),(R u79 Z1595 79),Z2484,Z3747⟩,⟨(R u114 Z927 114),(R u37 Z1875 37),(R u114 Z2792 114),Z3983⟩,⟨(R u21 Z1085 21),Z2033,(R u123 (R u121 Z3041 121) 123),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1106 85),Z2047,(R u57 Z3106 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4159,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1352,Z2345,Z3443⟩,⟨(R u12 Z570 12),(R u32 Z1608 32),(R u114 Z2579 114),Z3754⟩,⟨Z943,(R u37 Z1882 37),(R u114 Z2798 114),Z3991⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3207 u122 122) u125 125)⟩,⟨Z404,Z1447,(R Z2379 u78 78),Z3517⟩,⟨Z684,(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u59 59) u179 179),Z3824⟩,⟨Z988,(R u37 Z1911 37),Z2840,Z4014⟩⟩,⟨⟨⟨Z88,Z4118,Z88,Z88⟩,(R u32 Z1200 32),(R (R Z2196 u59 59) u171 171),Z3298⟩,⟨(R u12 Z470 12),Z1507,(R u79 Z2415 79),Z3608⟩,⟨(R u32 (R u12 Z789 12) 32),Z1774,(R u114 Z2674 114),Z3907⟩,⟨Z1041,(R u37 Z1969 37),Z2889,Z4032⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4136,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1251 57),(R u101 Z2304 101),Z3326⟩,⟨(R u12 Z516 12),(R (R Z1550 u78 78) u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨Z883,Z1828,(R u101 (R u85 Z2742 85) 101),(R Z3951 u78 78)⟩,⟨(R u85 Z1073 85),Z2017,(R u57 Z2928 57),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1110 85),(R Z2060 u100 100),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z335 79),Z4163,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2349,Z3449⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3765⟩,⟨Z954,(R u101 Z1890 101),Z2812,Z3996⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4104 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,(R (R Z2164 u105 105) u122 122),Z3227⟩,⟨(R u1 Z420 1),(R u21 Z1456 21),Z2387,Z3524⟩,⟨Z690,Z1727,(R Z2643 u113 113),Z3868⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1933 101),Z2858,Z4018⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1215,Z2255,Z3307⟩,⟨(R u12 Z474 12),(R u32 Z1513 32),(R u79 Z2421 79),Z3632⟩,⟨(R u32 (R u12 Z794 12) 32),Z1785,Z2682,Z3915⟩,⟨(R u21 Z1050 21),(R u37 Z1973 37),Z2903,Z4037⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4140,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1305,Z2329,Z3352⟩,⟨Z528,(R u32 Z1558 32),Z2472,Z3689⟩,⟨(R Z907 u50 50),(R (R Z1839 u44 44) u164 164),Z2769,(R Z3956 u78 78)⟩,⟨(R u21 Z1078 21),Z2023,(R u123 (R u121 Z3028 121) 123),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z369,Z4167,Z369,Z369⟩,Z1422,Z2354,Z3495⟩,⟨(R (R Z642 u5 5) u15 15),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2594,Z3810⟩,⟨Z960,(R u101 Z1895 101),Z2816,Z4003⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4109 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1190 32),(R Z2169 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2399,Z3547⟩,⟨(R Z695 u142 142),(R Z1737 u50 50),Z2654,(R Z3896 u78 78)⟩,⟨Z1016,(R u101 Z1938 101),Z2869,Z4023⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4127,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,(R (R Z2275 u76 76) u100 100),(R Z3316 u96 96)⟩,⟨Z479,Z1517,(R u79 Z2428 79),Z3639⟩,⟨(R u79 Z812 79),Z1809,Z2691,(R Z3942 u78 78)⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),Z2909,Z4041⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4151,(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2335,Z3372⟩,⟨(R u79 Z551 79),Z1571,Z2481,Z3743⟩,⟨Z923,(R (R Z1844 u44 44) u164 164),(R Z2778 u50 50),(R Z3960 u78 78)⟩,⟨(R u21 Z1082 21),Z2029,(R u123 (R u121 Z3038 121) 123),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3199⟩,⟨Z400,(R (R Z1441 u76 76) u96 96),Z2366,Z3501⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1672 1) 37),Z2607,Z3817⟩,⟨Z969,(R u37 Z1906 37),Z2830,Z4009⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4113 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1195,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3292⟩,⟨(R u12 Z462 12),Z1500,Z2409,Z3557⟩,⟨(R u79 Z773 79),Z1765,Z2664,Z3902⟩,⟨Z1036,Z1958,(R (R Z2881 u64 64) u184 184),Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1239 57),(R u37 Z2284 37),Z3321⟩,⟨(R (R Z506 u76 76) u78 78),Z1525,Z2444,Z3649⟩,⟨(R u21 (R u1 Z847 1) 21),Z1821,(R u37 (R u21 Z2716 21) 37),(R Z3947 u78 78)⟩,⟨(R u85 Z1065 85),(R u101 Z1998 101),(R u57 Z2924 57),Z4046⟩⟩,⟨⟨⟨Z179,Z4155,Z179,Z179⟩,(R (R Z1337 u89 89) u122 122),Z2341,Z3425⟩,⟨(R u79 Z557 79),(R u79 Z1596 79),Z2485,Z3749⟩,⟨(R u114 Z929 114),(R u37 Z1876 37),Z2793,Z3984⟩,⟨(R Z1102 u150 150),Z2034,Z3052,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4083,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1107 85),Z2051,(R u57 Z3111 57)⟩,⟨⟨(R u79 Z331 79),Z4160,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1358,Z2346,Z3445⟩,⟨(R u12 Z576 12),(R u32 Z1609 32),(R u114 Z2583 114),Z3755⟩,⟨Z944,(R u37 Z1885 37),Z2803,Z3992⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4101,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1159 85),Z2154,(R (R Z3209 u122 122) u125 125)⟩,⟨Z405,(R u21 Z1449 21),Z2382,Z3519⟩,⟨Z687,Z1712,(R (R Z2618 u59 59) u179 179),Z3825⟩,⟨Z989,(R u37 Z1913 37),Z2841,Z4015⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4119,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1202 32),(R Z2218 u105 105),Z3301⟩,⟨(R u12 Z471 12),Z1510,Z2416,Z3610⟩,⟨(R u12 Z790 12),Z1775,(R u114 Z2675 114),Z3908⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),Z2890,Z4033⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4137,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1256,(R u101 Z2311 101),Z3327⟩,⟨(R u12 Z520 12),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨Z894,Z1830,Z2753,(R Z3952 u78 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2019,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4089,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1111 85),(R u57 Z2067 57),Z3129⟩,⟨⟨(R u79 Z344 79),Z4164,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2350,Z3488⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u114 (R Z2590 u113 113) 114),Z3769⟩,⟨Z956,(R u101 Z1891 101),Z2813,Z3997⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4105 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,(R (R Z2166 u105 105) u122 122),Z3231⟩,⟨(R u1 Z421 1),(R u21 Z1458 21),Z2388,Z3525⟩,⟨(R Z692 u142 142),Z1730,Z2647,Z3870⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1934 101),Z2859,Z4020⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4123,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1218,Z2261,(R Z3312 u96 96)⟩,⟨(R u12 Z475 12),(R u32 Z1514 32),(R u79 Z2424 79),Z3633⟩,⟨(R u12 Z795 12),Z1787,(R u114 Z2684 114),Z3916⟩,⟨(R u21 Z1052 21),(R u37 Z1974 37),Z2906,(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4148,(R u12 Z156 12),(R u12 Z156 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3353⟩,⟨Z532,(R u32 Z1560 32),Z2474,Z3690⟩,⟨(R Z908 u50 50),(R (R Z1840 u44 44) u164 164),Z2773,(R Z3957 u78 78)⟩,⟨(R u21 Z1079 21),Z2025,(R u123 (R u121 Z3029 121) 123),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z371,Z1424,Z2356,Z3496⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2600,Z3811⟩,⟨Z962,(R u101 Z1898 101),Z2823,Z4004⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4110 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1191 32),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1481 85),(R Z2404 u15 15),Z3550⟩,⟨(R Z697 u142 142),(R u114 Z1755 114),Z2655,Z3899⟩,⟨Z1022,(R u101 Z1939 101),Z2872,Z4024⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1229 u96 96),Z2276,Z3317⟩,⟨Z484,Z1518,Z2435,Z3641⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z1811,(R Z2698 u100 100),(R Z3943 u78 78)⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),Z2910,Z4043⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4152,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1326,Z2336,Z3375⟩,⟨Z554,(R Z1579 u15 15),Z2482,Z3745⟩,⟨(R u114 Z924 114),(R u37 Z1873 37),(R u114 Z2790 114),Z3981⟩,⟨(R u21 Z1083 21),Z2030,(R u123 (R u121 Z3039 121) 123),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4097,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1143 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3204⟩,⟨Z401,(R (R Z1443 u76 76) u96 96),Z2367,Z3503⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1677 1) 37),Z2610,Z3820⟩,⟨Z970,(R u37 Z1907 37),Z2832,Z4010⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1196 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3293⟩,⟨(R u12 Z463 12),(R u32 Z1501 32),Z2411,Z3559⟩,⟨(R u79 Z775 79),Z1770,Z2665,Z3904⟩,⟨Z1037,(R u37 Z1959 37),(R Z2882 u184 184),Z4029⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),(R u37 Z2287 37),Z3322⟩,⟨(R (R Z507 u76 76) u78 78),Z1533,Z2450,Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),Z1822,(R u37 (R u21 Z2719 21) 37),(R Z3948 u78 78)⟩,⟨(R u85 Z1066 85),Z2009,(R u57 Z2925 57),Z4047⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4156,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R Z1338 u89 89) u122 122),Z2342,Z3427⟩,⟨Z558,(R u79 Z1598 79),Z2486,Z3750⟩,⟨Z930,(R u37 Z1878 37),Z2794,Z3985⟩,⟨(R u85 Z1103 85),Z2035,(R u123 Z3085 123),(R Z4079 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4084,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),Z2052,(R u57 Z3112 57)⟩,⟨⟨Z333,Z4161,Z333,Z333⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2347,Z3446⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u32 Z1614 32),(R u114 Z2586 114),Z3756⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),Z2806,(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),Z2158,(R Z3210 u122 122)⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),Z2383,Z3521⟩,⟨Z688,Z1723,(R (R Z2619 u59 59) u179 179),Z3854⟩,⟨Z992,(R u37 Z1915 37),Z2842,Z4016⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4120,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1205,Z2250,Z3302⟩,⟨(R u12 Z472 12),(R u32 Z1511 32),(R u79 Z2417 79),Z3612⟩,⟨(R u32 Z791 32),Z1782,(R u114 Z2677 114),Z3909⟩,⟨(R u21 Z1046 21),(R u37 Z1971 37),Z2896,Z4034⟩⟩,⟨⟨⟨Z151,Z4138,Z151,Z151⟩,Z1288,(R u101 Z2317 101),Z3328⟩,⟨(R u12 Z521 12),(R u32 Z1554 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨Z897,Z1831,Z2767,(R Z3954 u78 78)⟩,⟨Z1076,Z2020,(R u123 (R u121 Z3026 121) 123),(R Z4053 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R u57 Z2070 57),Z3158⟩,⟨⟨(R u79 Z346 79),Z4165,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u123 Z1376 123),Z2351,Z3491⟩,⟨Z618,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3773⟩,⟨Z957,(R u101 Z1892 101),Z2814,Z3998⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4107 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1187 32),(R (R Z2167 u105 105) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z429 u137 137),(R u21 Z1461 21),Z2390,Z3545⟩,⟨(R Z693 u142 142),(R Z1733 u50 50),Z2652,Z3871⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1936 101),Z2862,Z4021⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1221,(R (R Z2273 u76 76) u100 100),(R Z3313 u96 96)⟩,⟨Z477,(R u32 Z1515 32),(R u79 Z2426 79),Z3635⟩,⟨(R u32 (R u12 Z796 12) 32),Z1788,(R u114 Z2686 114),Z3917⟩,⟨(R u21 Z1057 21),(R Z1983 u167 167),Z2907,Z4039⟩⟩,⟨⟨⟨Z157,Z4149,Z157,Z157⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3355⟩,⟨(R Z538 u15 15),(R u32 Z1562 32),Z2475,Z3694⟩,⟨Z920,(R (R Z1842 u44 44) u164 164),(R Z2774 u50 50),(R Z3958 u78 78)⟩,⟨(R u21 Z1080 21),Z2026,(R u123 (R u121 Z3036 121) 123),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),Z2117,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z372,Z1429,Z2358,Z3498⟩,⟨(R u79 Z656 79),Z1659,Z2604,Z3813⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),Z2824,Z4007⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4111 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1193 32),Z2181,(R Z3261 u125 125)⟩,⟨Z459,(R u85 Z1487 85),(R Z2406 u15 15),Z3551⟩,⟨(R u79 Z751 79),(R u114 Z1758 114),Z2656,Z3900⟩,⟨Z1028,(R u101 Z1940 101),Z2875,Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4129,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1230 u96 96),(R u37 Z2278 37),Z3318⟩,⟨Z495,Z1519,Z2437,Z3644⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),Z2700,(R Z3944 u78 78)⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),Z2911,Z4044⟩⟩,⟨⟨⟨Z164,Z4153,Z164,Z164⟩,(R Z1335 u89 89),Z2339,Z3415⟩,⟨(R u79 Z555 79),(R u79 Z1591 79),Z2483,Z3746⟩,⟨(R u114 Z925 114),(R u37 Z1874 37),(R u114 Z2791 114),Z3982⟩,⟨(R u21 Z1084 21),Z2031,(R u123 (R u121 Z3040 121) 123),Z4062⟩⟩⟩,⟨⟨⟨⟨Z35,Z4098,Z35,Z35⟩,(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3205 u122 122) u125 125)⟩,⟨Z402,(R (R Z1445 u76 76) u96 96),Z2369,Z3505⟩,⟨Z681,(R u37 (R u1 Z1678 1) 37),Z2613,Z3821⟩,⟨Z972,(R u37 Z1908 37),Z2837,Z4011⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1197 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3295⟩,⟨Z466,(R u32 Z1503 32),(R u79 Z2412 79),Z3560⟩,⟨Z777,Z1771,Z2666,Z3905⟩,⟨Z1038,(R u37 Z1960 37),(R (R Z2884 u64 64) u184 184),Z4030⟩⟩,⟨⟨⟨Z139,Z4134,Z139,Z139⟩,(R u57 Z1245 57),(R u37 Z2290 37),Z3323⟩,⟨Z512,Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u85 (R u65 Z862 65) 85),Z1824,(R u37 (R u21 Z2720 21) 37),(R (R Z3949 u78 78) u100 100)⟩,⟨(R u85 Z1068 85),Z2011,(R u57 Z2926 57),Z4048⟩⟩,⟨⟨⟨Z247,Z4157,Z247,Z247⟩,(R (R Z1339 u89 89) u122 122),Z2343,Z3428⟩,⟨(R u12 Z566 12),(R u79 Z1599 79),Z2487,Z3752⟩,⟨Z936,(R u37 Z1879 37),(R u114 Z2796 114),Z3986⟩,⟨(R u85 Z1104 85),Z2045,Z3097,(R Z4080 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
