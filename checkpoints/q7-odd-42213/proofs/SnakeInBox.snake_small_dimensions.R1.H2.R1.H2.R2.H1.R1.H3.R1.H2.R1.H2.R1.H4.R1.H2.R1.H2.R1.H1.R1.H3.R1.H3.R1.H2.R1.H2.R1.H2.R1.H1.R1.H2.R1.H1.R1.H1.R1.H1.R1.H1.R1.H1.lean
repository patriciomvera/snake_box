import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (lf 10625612834976808796176) (lf 581699) (lf 15906414757)) (node (node (lf 110511187370117) (lf 3277179) (lf 110511187370117) (lf 110511187370117)) (lf 483373) (lf 8560262142083443769480) (lf 2072813)) (node (node (lf 46730922074117) (lf 92369580261406) (lf 46730922074117) (lf 46730922074117)) (lf 106114751733905) (lf 14027432081) (lf 16846119099)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 6241869851) (lf 3178785))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (lf 12148121765) (lf 117111478853765) (lf 13208364209916567371814)) (node (node (lf 112711552966797) (lf 98965710602256) (lf 112711552966797) (lf 112711552966797)) (lf 7315234853) (lf 1925339) (lf 1076488969238724782)) (node (node (lf 99516071190661) (lf 12080021539) (lf 99516071190661) (lf 99516071190661)) (lf 837769598330101906) (lf 186922681532436) (lf 8523833439)) (node (node (lf 981871590655615122) (lf 14227767363) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138605) (lf 68725718556701) (lf 3506473))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 118211393167559) (lf 66527500754985)) (node (node (lf 927837190414786694) (lf 92369177608216) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449485359) (lf 15906611405) (lf 2023635)) (node (node (lf 100615985504407) (lf 13087604776) (lf 100615985504407) (lf 100615985504407)) (lf 170428463505458) (lf 135804653084887) (lf 3260675)) (node (node (lf 846763051944411276) (lf 126457259802696) (lf 846763051944411276) (lf 846763051944411276)) (lf 69823350956087) (lf 139103053652125) (lf 3359031))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (lf 57727112224777) (lf 57729259986953) (lf 16712016041)) (node (node (lf 10403094675) (lf 10469269532) (lf 10403094675) (lf 10403094675)) (lf 26941189333009) (lf 16040714439) (lf 25233924200)) (node (node (lf 18143619751945) (lf 117659824472116) (lf 18143619751945) (lf 18143619751945)) (lf 3959840795) (lf 119311441666201) (lf 3522835)) (node (node (lf 999886538786652302) (lf 138552827412566) (lf 999886538786652302) (lf 999886538786652302)) (lf 860289795624386718) (lf 14967087321) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (lf 811043) (lf 1728707) (lf 129757540286628)) (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433773) (lf 745551) (lf 16980484269)) (node (node (lf 46732801187861) (lf 10603749406) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 1712273) (lf 8389615677)) (node (node (lf 10404368998033204142098) (lf 13087801408) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570810925) (lf 16846135515) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3473751) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 13758931077) (lf 131407277777063)) (node (node (lf 918828892453707908) (lf 13087408144) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685025453) (lf 6241787981) (lf 130857723298000)) (node (node (lf 117108525670533) (lf 13422362659) (lf 117108525670533) (lf 117108525670533)) (lf 1387141674136125460) (lf 990910679573217476) (lf 69827243532351)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 14832853149) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (lf 100617059360903) (lf 118210990497927) (lf 1908967)) (node (node (lf 82209907356971112272592904) (lf 10201096216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12819243183) (lf 1695823) (lf 2056371)) (node (node (lf 118209782161559) (lf 126455112319016) (lf 118209782161559) (lf 118209782161559)) (lf 855784546461073558) (lf 9076798002144061571222) (lf 3416479)) (node (node (lf 990895282651824268) (lf 138551887888456) (lf 990895282651824268) (lf 990895282651824268)) (lf 34638307647519) (lf 52232909938719) (lf 3522871))) (node (node (node (lf 40133852274697) (lf 3391859) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331913224) (lf 99135754491495030974873608) (lf 15638012073)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (lf 11215908654132681342992) (lf 16040714383) (lf 136905708339416)) (node (node (lf 153933305774088) (lf 136351522422836) (lf 153933305774088) (lf 153933305774088)) (lf 16845873339) (lf 14564368537) (lf 3293461)) (node (node (lf 8191210140077751713934) (lf 136354877866086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4362575921) (lf 122060556402896) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (lf 10773096719422698307588) (lf 46734143692805) (lf 57731273482279)) (node (node (lf 9887797121271134789636) (lf 3383707) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1925295) (lf 1695949) (lf 15906480301)) (node (node (lf 99516071190675) (lf 117658348077086) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 14698602707) (lf 139105067180253)) (node (node (lf 120407194837147) (lf 126456722931776) (lf 120407194837147) (lf 120407194837147)) (lf 95509714830349899919687708) (lf 14698569883) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3244381) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 47834058006599) (lf 9076870068535266394310)) (node (node (lf 87420906365063) (lf 9664552976) (lf 87420906365063) (lf 87420906365063)) (lf 15906218149) (lf 6241755149) (lf 130857454665904)) (node (node (lf 7822122132367603810436) (lf 1925155) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 990910679573102740) (lf 8523849793)) (node (node (lf 51131384569883) (lf 16643981379) (lf 51131384569883) (lf 51131384569883)) (lf 139100905971869) (lf 14832804045) (lf 3178801))) (node (node (node (lf 13355835527) (lf 3457383) (lf 13355835527) (lf 13355835527)) (lf 819750800968704134) (lf 127008023044231) (lf 16712016103)) (node (node (lf 792713258540826760) (lf 117657945423896) (lf 792713258540826760) (lf 792713258540826760)) (lf 11745419407) (lf 5302181903) (lf 1126035161941164210)) (node (node (lf 100615985488007) (lf 138549740404776) (lf 100615985488007) (lf 100615985488007)) (lf 1107989974220062870) (lf 14564384981) (lf 3383707)) (node (node (lf 86441664369572614550798350) (lf 15772319828) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115691405495) (lf 12913288357382577569822) (lf 3277117))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289417) (lf 114912455614661) (lf 876643)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (lf 12953460911) (lf 14027448521) (lf 8389615707)) (node (node (lf 119307280507017) (lf 12214362166) (lf 119307280507017) (lf 119307280507017)) (lf 16845856923) (lf 16711885001) (lf 3490073)) (node (node (lf 18144022437905) (lf 16644923512) (lf 18144022437905) (lf 18144022437905)) (lf 106115624304816) (lf 14765719760) (lf 3162439)))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 117111747322053) (lf 61029808365607)) (node (node (lf 95118293082253) (lf 83572547584016) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 1695939) (lf 13503584176538449985582)) (node (node (lf 117110136283283) (lf 136350046027806) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 1744981) (lf 139105000063164)) (node (node (lf 120407194820755) (lf 138551351017536) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472891) (lf 68725718605909) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3244383) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 56630687948871) (lf 9076870068535266164902)) (node (node (lf 96217938911367) (lf 9664708624) (lf 96217938911367) (lf 96217938911367)) (lf 8707709976289488437388) (lf 14027432077) (lf 811059)) (node (node (lf 87421443301523) (lf 98967321215016) (lf 87421443301523) (lf 87421443301523)) (lf 846776247694688404) (lf 22951944262) (lf 3187075)) (node (node (lf 86322065875085) (lf 1032259) (lf 86322065875085) (lf 86322065875085)) (lf 9298010295745849426076) (lf 14832738461) (lf 3375413))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 8486466157489704943750) (lf 2040041)) (node (node (lf 936845489248239752) (lf 136349643374616) (lf 936845489248239752) (lf 936845489248239752)) (lf 16040452239) (lf 14966989007) (lf 16577781975)) (node (node (lf 6715326495144419672198) (lf 12080144436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094124083) (lf 14564384969) (lf 3244303)) (node (node (lf 122606218076311) (lf 126458199326806) (lf 122606218076311) (lf 122606218076311)) (lf 106115691307167) (lf 14967038111) (lf 3326271))) (node (node (node (lf 110512261111943) (lf 3506553) (lf 110512261111943) (lf 110512261111943)) (lf 1044928033423917192) (lf 8560262142083443769540) (lf 1925347)) (node (node (lf 46732801122323) (lf 15771861020) (lf 46732801122323) (lf 46732801122323)) (lf 11879686313) (lf 14027432137) (lf 8255135803)) (node (node (lf 118757524684948) (lf 117659958689846) (lf 118757524684948) (lf 118757524684948)) (lf 35738222026781) (lf 9150562459341049888920) (lf 3391773)) (node (node (lf 35736342732825) (lf 1925246) (lf 35736342732825) (lf 35736342732825)) (lf 12953567408) (lf 15235326117) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 155653) (lf 155653)) (lf 303139) (lf 811075) (lf 129757943185604)) (node (node (lf 110512261111941) (lf 3309947) (lf 110512261111941) (lf 110512261111941)) (lf 876589) (lf 8560262142083443753096) (lf 1941709)) (node (node (lf 46732801155093) (lf 98966650126366) (lf 46732801155093) (lf 46732801155093)) (lf 12953460905) (lf 1712329) (lf 1135045110511911098)) (node (node (lf 17044376608787) (lf 138550679928886) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977629) (lf 8255168603) (lf 3211553))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (lf 11611185285) (lf 13490495621) (lf 13208337187768711561254)) (node (node (lf 774704907479523460) (lf 100065222246416) (lf 774704907479523460) (lf 774704907479523460)) (lf 4094009357) (lf 1053962173398220994) (lf 16040960209)) (node (node (lf 117108257235077) (lf 12214255651) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 1531274456545656852) (lf 8523735135)) (node (node (lf 981886983952629915) (lf 14228676692) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138589) (lf 12839492372788972978204) (lf 3522857))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 127007486189767) (lf 57731273269289)) (node (node (lf 927837191354310790) (lf 98966247473176) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243495) (lf 14832738445) (lf 2023603)) (node (node (lf 118208171548823) (lf 109962437656616) (lf 118208171548823) (lf 118208171548823)) (lf 170427993702438) (lf 122610110881943) (lf 3293443)) (node (node (lf 990878240020267148) (lf 13422649416) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823350956063) (lf 9298154428528259072156) (lf 3408183))) (node (node (node (lf 40133852209157) (lf 3342703) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929636) (lf 57729259970569) (lf 15638012073)) (node (node (lf 14161191059) (lf 92369446043676) (lf 14161191059) (lf 14161191059)) (lf 35737416605737) (lf 13893165199) (lf 136905708339416)) (node (node (lf 1261025489527668744) (lf 126455917625396) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 94905178124558541550665754) (lf 136903762043033) (lf 3178773)) (node (node (lf 999903581552459926) (lf 14362329174) (lf 999903581552459926) (lf 999903581552459926)) (lf 1581121) (lf 14967087313) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 1859779) (lf 129757942939812)) (node (node (lf 7379382255801213173892) (lf 3441021) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1532077) (lf 876623) (lf 15906480301)) (node (node (lf 46732801122309) (lf 13087522846) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 14430150867) (lf 68727731888189)) (node (node (lf 10404369013426501156891) (lf 109964048269376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723570810909) (lf 14832853147) (lf 3260709))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 14295801989) (lf 128108608413863)) (node (node (lf 17043571204103) (lf 109960827043856) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 6241755205) (lf 130857723297968)) (node (node (lf 117110136348821) (lf 14227767331) (lf 117110136348821) (lf 117110136348821)) (lf 1387137825643986964) (lf 990910679573217428) (lf 69826438225983)) (node (node (lf 51129505521691) (lf 15436636262) (lf 51129505521691) (lf 51129505521691)) (lf 139101174472861) (lf 139103053766869) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (lf 127005875364007) (lf 127007083520135) (lf 16712016103)) (node (node (lf 82209907429028706310520840) (lf 13087473688) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879702671) (lf 5436465223) (lf 1859795)) (node (node (lf 100615985488019) (lf 11275165736) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220161190) (lf 9076770979996205891734) (lf 3482023)) (node (node (lf 1302559) (lf 13422805064) (lf 1302559) (lf 1302559)) (lf 69823216672815) (lf 69825364418639) (lf 3359035))) (node (node (node (lf 40134926016521) (lf 3506547) (lf 40134926016521) (lf 40134926016521)) (lf 92919941079177) (lf 12101532526851584983048) (lf 136904835670185)) (node (node (lf 12013756563) (lf 10469531676) (lf 12013756563) (lf 12013756563)) (lf 106114751783081) (lf 8781650092566125265038) (lf 16712007896)) (node (node (lf 153933775577096) (lf 138550545711156) (lf 153933775577096) (lf 153933775577096)) (lf 12819325083) (lf 136903762026697) (lf 3375385)) (node (node (lf 18144022470681) (lf 138553901154406) (lf 18144022470681) (lf 18144022470681)) (lf 4362477601) (lf 14899970264) (lf 3260741)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 10773132750418740527108) (lf 46734412128261) (lf 61029942616103)) (node (node (lf 86321394720901) (lf 3441023) (lf 86321394720901) (lf 86321394720901)) (lf 128655344124076) (lf 1679555) (lf 1957999)) (node (node (lf 117108257235091) (lf 126454441230366) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 14430134419) (lf 139105067049149)) (node (node (lf 120407060603027) (lf 12885778496) (lf 120407060603027) (lf 120407060603027)) (lf 95509714830349899919622172) (lf 16846119067) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 56627600613383) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 96217938927759) (lf 15771762704) (lf 96217938927759) (lf 96217938927759)) (lf 12684992653) (lf 14027432133) (lf 129757943038128)) (node (node (lf 7822230220957885309074) (lf 16643981347) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 103366241173668) (lf 1761367) (lf 8523817025)) (node (node (lf 51131384602653) (lf 16644595832) (lf 51131384602653) (lf 51131384602653)) (lf 139100905906333) (lf 16980353237) (lf 3244337))) (node (node (node (lf 11208417415) (lf 3506535) (lf 11208417415) (lf 11208417415)) (lf 1035923583082487942) (lf 7896134315035445444742) (lf 15638257865)) (node (node (lf 936828446616682632) (lf 126454038577176) (lf 936828446616682632) (lf 936828446616682632)) (lf 16040452263) (lf 7449862223) (lf 16712130791)) (node (node (lf 118208171532423) (lf 11275321384) (lf 118208171532423) (lf 118208171532423)) (lf 9076653868811560468630) (lf 119311441764553) (lf 3178761)) (node (node (lf 10551960982613844549646) (lf 136353669906516) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 106115691405471) (lf 14967070935) (lf 3309885))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 110510650499207) (lf 110510650499207)) (lf 792726454291169416) (lf 119311039013061) (lf 1007723)) (node (node (lf 29138736029715) (lf 117658213859356) (lf 29138736029715) (lf 29138736029715)) (lf 11879702673) (lf 14027448521) (lf 8389615675)) (node (node (lf 119307280490633) (lf 13087719478) (lf 119307280490633) (lf 119307280490633)) (lf 9224227824150620029082) (lf 14564270233) (lf 3522841)) (node (node (lf 35736342749209) (lf 16912449643) (lf 35736342749209) (lf 35736342749209)) (lf 106115624304816) (lf 1859683) (lf 3211591)))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (lf 12148088997) (lf 13758963909) (lf 56631493189671)) (node (node (lf 112710479126669) (lf 85771570872336) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 1794255) (lf 16040911055)) (node (node (lf 86321931657349) (lf 138549069316126) (lf 86321931657349) (lf 86321931657349)) (lf 12148170899) (lf 51132995510293) (lf 139104999932092)) (node (node (lf 120409073901723) (lf 12885934144) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 51133398294557) (lf 3375401))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811120685952352403462) (lf 56630687883271) (lf 9076870067985174806694)) (node (node (lf 113810124955783) (lf 85772107743256) (lf 113810124955783) (lf 113810124955783)) (lf 1433647) (lf 14832738501) (lf 203417839222834)) (node (node (lf 100615582834835) (lf 100066832859176) (lf 100615582834835) (lf 100615582834835)) (lf 103366241058964) (lf 188022797295686) (lf 3195139)) (node (node (lf 103914386186389) (lf 1597566) (lf 103914386186389) (lf 103914386186389)) (lf 1564735) (lf 16980353181) (lf 3391797))) (node (node (node (lf 22541666164743) (lf 3244397) (lf 22541666164743) (lf 22541666164743)) (lf 57727112241189) (lf 1646665) (lf 1908937)) (node (node (lf 3422724115) (lf 138548666662936) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715618958) (lf 16040730831) (lf 16577781943)) (node (node (lf 7895918115861830975622) (lf 13087703092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8254890043) (lf 16711885015) (lf 3522833)) (node (node (lf 105014031999119) (lf 14362173526) (lf 105014031999119) (lf 105014031999119)) (lf 105015911309471) (lf 14966972575) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957384) (lf 7969930299079227113608) (lf 2056427)) (node (node (lf 29139004497941) (lf 136349911810076) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 14027432137) (lf 114248139091603012690067514)) (node (node (lf 972861642219094152) (lf 126456051843126) (lf 972861642219094152) (lf 972861642219094152)) (lf 33539064504349) (lf 1794139) (lf 3522845)) (node (node (lf 35736342732817) (lf 138555109113976) (lf 35736342732817) (lf 35736342732817)) (lf 12953551024) (lf 15906709701) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3539273) (lf 155655) (lf 155655)) (lf 319523) (lf 1614019) (lf 129757943185572)) (node (node (lf 110511187435657) (lf 3342715) (lf 110511187435657) (lf 110511187435657)) (lf 876603) (lf 647245) (lf 1941677)) (node (node (lf 29139004465157) (lf 100066161770526) (lf 29139004465157) (lf 29139004465157)) (lf 11879653521) (lf 14027399313) (lf 2072701)) (node (node (lf 32437673631771) (lf 12214845494) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 14967087323) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (lf 12148056197) (lf 14295867589) (lf 13208364209916567142438)) (node (node (lf 918828891648401540) (lf 105562780467216) (lf 918828891648401540) (lf 918828891648401540)) (lf 90673421238059478307602444) (lf 1679437) (lf 16040960177)) (node (node (lf 117110136316053) (lf 12885426211) (lf 117110136316053) (lf 117110136316053)) (lf 33538661720085) (lf 121510599237781) (lf 8523735103)) (node (node (lf 981886983818403986) (lf 14362001475) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472885) (lf 14832853205) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 113812943986823) (lf 66527500509225)) (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 15906480269) (lf 2056419)) (node (node (lf 100615582834823) (lf 116559507521576) (lf 100615582834823) (lf 100615582834823)) (lf 170428463505446) (lf 9076798002144061571270) (lf 3326211)) (node (node (lf 990895282651873428) (lf 15772221512) (lf 990895282651873428) (lf 990895282651873428)) (lf 34638576148511) (lf 1826911) (lf 3473719))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 40134925950981) (lf 40134925950981)) (lf 10920940888539839889416) (lf 12101532530700077023300) (lf 16712016073)) (node (node (lf 10403111059) (lf 98966515908636) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 16040845519) (lf 16712122600)) (node (node (lf 1261025489527668744) (lf 12080472116) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12819341499) (lf 14564368585) (lf 3227925)) (node (node (lf 999903581552459918) (lf 15435915366) (lf 999903581552459918) (lf 999903581552459918)) (lf 35738356260897) (lf 14832836817) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (lf 29140078370853) (lf 1613893) (lf 1892455)) (node (node (lf 7379454313395251101828) (lf 3539325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1925293) (lf 876635) (lf 16980484301)) (node (node (lf 83417800140907063963435012) (lf 109961766567966) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959857203) (lf 14698586323) (lf 8389369917)) (node (node (lf 87421711769747) (lf 116561118134336) (lf 87421711769747) (lf 87421711769747)) (lf 68723570745373) (lf 14967070931) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 7822338331541218279556) (lf 135805726941383)) (node (node (lf 25840603766799) (lf 116557896908816) (lf 25840603766799) (lf 25840603766799)) (lf 12684992677) (lf 7315497029) (lf 1071986469257216176)) (node (node (lf 117110136283269) (lf 14362001443) (lf 117110136283269) (lf 117110136283269)) (lf 11363464594523139899412) (lf 972894631594852500) (lf 14093884496544365527102)) (node (node (lf 33537051025429) (lf 1925187) (lf 33537051025429) (lf 33537051025429)) (lf 103915996946589) (lf 121510733455517) (lf 3326251))) (node (node (node (lf 10134610055) (lf 3359079) (lf 10134610055) (lf 10134610055)) (lf 127005338427527) (lf 127008023109831) (lf 15638257865)) (node (node (lf 82209907429036952849072140) (lf 109961363914776) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16040468655) (lf 6376005711) (lf 1859763)) (node (node (lf 118208171532435) (lf 15771959336) (lf 118208171532435) (lf 118208171532435)) (lf 1107989974220161174) (lf 9076798002144061472918) (lf 3514795)) (node (node (lf 52231030448159) (lf 117661971955796) (lf 52231030448159) (lf 52231030448159)) (lf 69823216672799) (lf 52232641437727) (lf 3178813))) (node (node (node (lf 40134926082057) (lf 3539315) (lf 40134926082057) (lf 40134926082057)) (lf 97318121808009) (lf 12101532530700077023240) (lf 893035)) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (lf 11879702697) (lf 1712209) (lf 2056315)) (node (node (lf 1261025489527668744) (lf 12080627764) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16845889723) (lf 119311307448473) (lf 3408153)) (node (node (lf 18144022470673) (lf 15436071014) (lf 18144022470673) (lf 18144022470673)) (lf 11806208975238779502624) (lf 14899970256) (lf 3293509)))) (node (node (node (node (lf 106662426886276) (lf 3342673) (lf 106662426886276) (lf 106662426886276)) (lf 99517413531813) (lf 11953832472922519257092) (lf 57731273252903)) (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 1794253) (lf 69826438291535)) (node (node (lf 99516339626131) (lf 10604077086) (lf 99516339626131) (lf 99516339626131)) (lf 92484965266054652776169490) (lf 14698569875) (lf 139104127525053)) (node (node (lf 120409073885339) (lf 15772155968) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 9224371956933029675162) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3342685) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 56630687899719) (lf 8781695141208057757862)) (node (node (lf 113810124972175) (lf 136349106503696) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 14832771277) (lf 1007715)) (node (node (lf 7822230220957683957892) (lf 16912449571) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366241173652) (lf 188022797295686) (lf 8389599297)) (node (node (lf 85835946946058649289785356) (lf 16912449603) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 7084401006900703232156) (lf 14832803997) (lf 3277107))) (node (node (node (lf 13355901063) (lf 3539303) (lf 13355901063) (lf 13355901063)) (lf 1035927981531652230) (lf 8486430125394151096454) (lf 15638257833)) (node (node (lf 936845489248256140) (lf 10201423896) (lf 936845489248256140) (lf 936845489248256140)) (lf 12819226767) (lf 6375989263) (lf 16712130775)) (node (node (lf 118209782210711) (lf 100067638165556) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 136903762043093) (lf 3178765)) (node (node (lf 87421577519247) (lf 138552693194836) (lf 87421577519247) (lf 87421577519247)) (lf 106115691372719) (lf 14967070879) (lf 3326269))) (node (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957412) (lf 114912455598217) (lf 1941739)) (node (node (lf 46730922074131) (lf 126454307012636) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 1712335) (lf 8523833435)) (node (node (lf 84122707067016) (lf 109963377180726) (lf 84122707067016) (lf 84122707067016)) (lf 1548349) (lf 16711884953) (lf 3277083)) (node (node (lf 35736342749201) (lf 16913358972) (lf 35736342749201) (lf 35736342749201)) (lf 12953567420) (lf 13060772241828601151522) (lf 3227975)))) (node (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (lf 11342749829) (lf 112713432342661) (lf 61029808136231)) (node (node (lf 112711552868493) (lf 86871082516496) (lf 112711552868493) (lf 112711552868493)) (lf 4094009381) (lf 1925327) (lf 16040911023)) (node (node (lf 99516339658901) (lf 10604232734) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 186923151433796) (lf 1139548160517701820)) (node (node (lf 120409073868947) (lf 13422362691) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 68725718556749) (lf 3408169))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 98531217785703672605851654) (lf 1908841)) (node (node (lf 113811198828687) (lf 86871619387416) (lf 113811198828687) (lf 113811198828687)) (lf 3288719399) (lf 15906480325) (lf 2056439)) (node (node (lf 118207768879251) (lf 105564391079976) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 188022797295686) (lf 3227907)) (node (node (lf 121508719730843) (lf 116561655005256) (lf 121508719730843) (lf 121508719730843)) (lf 35738356244535) (lf 139103053717709) (lf 3506485))) (node (node (node (lf 40133852209159) (lf 3309933) (lf 40133852209159) (lf 40133852209159)) (lf 26940786663433) (lf 44535120453701) (lf 1908905)) (node (node (lf 1234013787435204627) (lf 10201579544) (lf 1234013787435204627) (lf 1234013787435204627)) (lf 1450033) (lf 14027448463) (lf 16577650871)) (node (node (lf 7896026205551422750854) (lf 109963242962996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228341787) (lf 14564384921) (lf 3391763)) (node (node (lf 122608365592727) (lf 15772336214) (lf 122608365592727) (lf 122608365592727)) (lf 105015642808479) (lf 122610245099679) (lf 3375425))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (lf 1044931881915941000) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 46731190542357) (lf 138548935098396) (lf 46731190542357) (lf 46731190542357)) (lf 12953460909) (lf 1712333) (lf 16980599003)) (node (node (lf 118757524684936) (lf 12214689846) (lf 118757524684936) (lf 118757524684936)) (lf 68723570860085) (lf 6376104027) (lf 3490079)) (node (node (lf 35736342700049) (lf 16644030584) (lf 35736342700049) (lf 35736342700049)) (lf 1597507) (lf 15906709669) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 417827) (lf 1630403) (lf 127558517031076)) (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609442) (lf 745549) (lf 16980484301)) (node (node (lf 46731190509573) (lf 105563719991326) (lf 46731190509573) (lf 46731190509573)) (lf 12953460881) (lf 14027399313) (lf 8389615709)) (node (node (lf 50029859676187) (lf 12885450816) (lf 50029859676187) (lf 50029859676187)) (lf 33538661785629) (lf 14832853203) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (lf 810742502202318980) (lf 117111747289221) (lf 131407277777095)) (node (node (lf 918828892453732493) (lf 9664225296) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686309) (lf 5436448837) (lf 15906513073)) (node (node (lf 99516339626117) (lf 1597475) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136125476) (lf 119311307415701) (lf 8523604031)) (node (node (lf 981886983952621714) (lf 14362894422) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 16980353243) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 127008023060679) (lf 1621353597059530792)) (node (node (lf 44533509529617) (lf 105563317338136) (lf 44533509529617) (lf 44533509529617)) (lf 11879702695) (lf 8707854109071898083468) (lf 2056403)) (node (node (lf 118207768879239) (lf 117659019165736) (lf 118207768879239) (lf 118207768879239)) (lf 1396149973036711974) (lf 8191327264458147414166) (lf 3350935)) (node (node (lf 990895282651873420) (lf 136352864600136) (lf 990895282651873420) (lf 990895282651873420)) (lf 69823216705591) (lf 69825364451415) (lf 3506487))) (node (node (node (lf 22541666230281) (lf 3359091) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 12101424440460528091144) (lf 16712016041)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 14966972559) (lf 16712122584)) (node (node (lf 153933775577108) (lf 15772057652) (lf 153933775577108) (lf 153933775577108)) (lf 12685107355) (lf 16711885013) (lf 3277077)) (node (node (lf 999903581552427150) (lf 15772467302) (lf 999903581552427150) (lf 999903581552427150)) (lf 4362592289) (lf 122060556402896) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 46734412161093) (lf 61029942616163)) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1532079) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 83418980840616371454885892) (lf 116558836432926) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557187603) (lf 14295916691) (lf 14020088513050138345532)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 95507501207548606221221916) (lf 14967070875) (lf 3326245))) (node (node (node (lf 10000375941) (lf 3178845) (lf 10000375941) (lf 10000375941)) (lf 30239321546759) (lf 1630279) (lf 131407143297191)) (node (node (lf 9961593105864873598982) (lf 117657408552976) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11611185293) (lf 7315628109) (lf 130857723101360)) (node (node (lf 6641530511650192507012) (lf 15435874339) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136010772) (lf 990909030104334484) (lf 8523849849)) (node (node (lf 51129237069837) (lf 1597547) (lf 51129237069837) (lf 51129237069837)) (lf 139100905971885) (lf 139103053766813) (lf 3457325))) (node (node (node (lf 11208351879) (lf 3408231) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 118211393151111) (lf 15638257833)) (node (node (lf 114910844559497) (lf 116558433779736) (lf 114910844559497) (lf 114910844559497)) (lf 12819226791) (lf 6375989319) (lf 1728691)) (node (node (lf 118209782145171) (lf 136350717116456) (lf 118209782145171) (lf 118209782145171)) (lf 1107986125593821334) (lf 9076798001593970114710) (lf 3547567)) (node (node (lf 10551960982613844549658) (lf 126458065109076) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 96114251527134608856825886) (lf 69825364418591) (lf 3244349))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447385737) (lf 12101532530700077006856) (lf 909419)) (node (node (lf 7748434236364146507923) (lf 109961632350236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783057) (lf 1513254010252525584) (lf 8523849851)) (node (node (lf 84122774184073) (lf 105565330604086) (lf 84122774184073) (lf 84122774184073)) (lf 12550824091) (lf 136903762026649) (lf 3473689)) (node (node (lf 35736342749213) (lf 16643981419) (lf 35736342749213) (lf 35736342749213)) (lf 106115691421873) (lf 14899937488) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (lf 11611218085) (lf 11953868503918561476612) (lf 61029808365639)) (node (node (lf 112709673787525) (lf 3539327) (lf 112709673787525) (lf 112709673787525)) (lf 3288703013) (lf 1925325) (lf 69826438291503)) (node (node (lf 117108525670547) (lf 15771877406) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 8043744303020015894674) (lf 139105000063196)) (node (node (lf 102815008776339) (lf 136352327729216) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187741) (lf 1810525) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (lf 56628540137479) (lf 47833655336967) (lf 9076843046387410583718)) (node (node (lf 113811198713999) (lf 138548129792016) (lf 113811198713999) (lf 113811198713999)) (lf 15906218125) (lf 15906513101) (lf 1007667)) (node (node (lf 7822230220957885309060) (lf 1032227) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 99517749035156) (lf 22952001623) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 16913031292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808194401632412) (lf 16980353229) (lf 3309875))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 8486466154191170060422) (lf 136904835915945)) (node (node (lf 936845489248256136) (lf 15771828248) (lf 936845489248256136) (lf 936845489248256136)) (lf 16040583343) (lf 14027448519) (lf 16712130743)) (node (node (lf 118209782145159) (lf 105565196386356) (lf 118209782145159) (lf 118209782145159)) (lf 4228358203) (lf 119311441764505) (lf 3211535)) (node (node (lf 105014032031895) (lf 14228111444) (lf 105014032031895) (lf 105014032031895)) (lf 106115691372703) (lf 14967038159) (lf 3277119))) (node (node (node (lf 110511187370119) (lf 3473785) (lf 110511187370119) (lf 110511187370119)) (lf 8560081976655523119240) (lf 119310502109321) (lf 1958123)) (node (node (lf 46731190509587) (lf 10469859356) (lf 46731190509587) (lf 46731190509587)) (lf 97318390276241) (lf 14027448465) (lf 8523833403)) (node (node (lf 972861642219094152) (lf 116560447045686) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738222026805) (lf 136903761928345) (lf 3326235)) (node (node (lf 18143888220177) (lf 1032299) (lf 18143888220177) (lf 18143888220177)) (lf 106115624304816) (lf 1892579) (lf 3260743)))) (node (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (lf 99517413499013) (lf 14295834821) (lf 13208364209916567371846)) (node (node (lf 112710479093893) (lf 92368640737296) (lf 112710479093893) (lf 112710479093893)) (lf 3020201997) (lf 1794243) (lf 16040714415)) (node (node (lf 117108525703317) (lf 11274616867) (lf 117108525703317) (lf 117108525703317)) (lf 12282388627) (lf 186923151433748) (lf 139104060407996)) (node (node (lf 837756402579759250) (lf 13423370312) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 51132995575837) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3342687) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 98531217821735768159698950) (lf 66527500755017)) (node (node (lf 927828394321764486) (lf 10200834072) (lf 927828394321764486) (lf 927828394321764486)) (lf 4228259887) (lf 13758931085) (lf 2023651)) (node (node (lf 87421443301511) (lf 11274838056) (lf 87421443301511) (lf 87421443301511)) (lf 1396149973036711974) (lf 122610110882003) (lf 3252619)) (node (node (lf 103914386137229) (lf 117661166649416) (lf 103914386137229) (lf 103914386137229)) (lf 35738356211743) (lf 139103053717661) (lf 3522869))) (node (node (node (lf 40134925950983) (lf 3244399) (lf 40134925950983) (lf 40134925950983)) (lf 57727112241161) (lf 40136939708425) (lf 16712016073)) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 14966972615) (lf 2039929)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (lf 8254906427) (lf 136903762043081) (lf 3490067)) (node (node (lf 855771350710796430) (lf 136353804124246) (lf 855771350710796430) (lf 855771350710796430)) (lf 864796144299262110) (lf 1004422578034032798) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (lf 385069) (lf 8560262138234951729288) (lf 1639370194860736556)) (node (node (lf 29138736029701) (lf 10470015004) (lf 29138736029701) (lf 29138736029701)) (lf 11879686289) (lf 14027432081) (lf 16980598971)) (node (node (lf 118757524668552) (lf 15772074038) (lf 118757524668552) (lf 118757524668552)) (lf 68723570860061) (lf 8255152219) (lf 3522847)) (node (node (lf 10625612834976808796184) (lf 16912466044) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 565315) (lf 15637979301) (lf 3408201))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd4237dc6730df5 0xcea1a4c3490d86 0x87e093821f075a 0xcea1a8c3170699) (w 0x702500c1270432 0x13aa501c2ad055e 0x69c2ed81e700aa 0x281614782c9059a)) (q (w 0x1dac3a888230a75 0x40c1944a0782d6 0xe8c19a4a098616 0x283644888229417) (w 0x1ae41a14a0f8ffa 0x1d3442887c70c46 0x14ec414882b0e96 0x1d2e21a86430462))) (q (q (w 0x1dac3a6c8910f81 0x59c509c3411423 0x285e0818a158616 0xcfa443c889110d) (w 0x84414383cb0456 0x1ce439f87850f4e 0x286600387370e7a 0x286e36186cd0c65)) (q (w 0x1bf450ec6810e2d 0x7241b381a6943f 0x28343b54a218386 0x176c2ea84a29447) (w 0x289e1858340944b 0x702447c891111d 0x1532514c18d022a 0x11042a3c5470d82)))) (q (q (q (w 0x1084296454d8bae 0x3ec1944a2b825a 0x28be340896a945b 0xa4a518c6bd0e2d) (w 0x271a519c3d307b2 0x233251ac5750ae6 0x28de51a88d90ae2 0x14aa3bcc8890ef1)) (q (w 0x224440b4a39824a 0x22243ef48239046 0x28ee33289ca8fbf 0x140c2f34a3d8dd6) (w 0x29064118520947f 0x219c35d4a438a6a 0x19ac37547518ea2 0x214443288288cd7))) (q (q (w 0x29163a687b890cf 0x222440c4a47867e 0x24f433089969493 0x233432f88d89497) (w 0x293e3318602949b 0x1eea528c4470c6d 0xcaa3efc3ed0fbe 0x152a529c7490f76)) (q (w 0x21d440d4a55888e 0x295e2ec85489037 0x262a20cc4190a51 0x15cc4e54a598ae6) (w 0x2976224854694b7 0x1baa52fc74d0fb9 0x1b0c19a46658cca 0x298e17a829294c3))))) (q (q (q (q (w 0x17c2532c30307f5 0xc2c1954a678a06 0x29ae36a89e294d3 0x29b64b4812513a5) (w 0x275a537c6810e3d 0x203a538c96d024a 0xa1c24787ab107a 0x29d636a86e694e7)) (q (w 0x1b9a53bc243069d 0xc6c19a4a798dae 0x1c6a53ec11914f7 0x1d1c3d64a7f874a) (w 0x291c53447ad850e 0x1eec4448872948f 0x2a0e285852a9503 0xd22523c30b148d))) (q (q (w 0x1c6a542c3d70486 0x1bfc1494a878762 0x2a2e2df852a9513 0x2a3623f84b30901) (w 0x1eea547c2a70525 0x26cc00a4a919112 0x2a4e343871e9367 0x21043de4a958b82)) (q (w 0xec419a4a97903e 0x2a6e11e83489533 0x9f240fc841103d 0x21ca54ec21b0606) (w 0x297254fc5211492 0xaac1494aa18ba6 0x151a551c3d907a6 0x22444264aa58bb2)))) (q (q (q (w 0x2a9e34086a8909b 0x2aa636086cf069d 0x1aaa555c5b70bcd 0x1eac1434aad8d02) (w 0xd9416783e08f57 0x2ac62dd8a86955f 0x128a559c4e10d41 0x17c426f85850976)) (q (w 0xc0c1fc4ab58bde 0x1a2417c86b2956f 0x2aee35e871a9573 0x1eec1a087490f85) (w 0x523a4ca690616 0x51c09e890b9216 0x1b741a74abd8286 0x2a6618b8a98957f))) (q (q (w 0x2b060a2813b0029 0x2b0e334830304f5 0x2b064dd8ac11309 0x14b2562c3ab07f5) (w 0xf0419f4ac7883e 0x1eec444879c9593 0x2b3608d817e9597 0x1b42567c41f0c0d)) (q (w 0x21d44134ad18e02 0x1ac44c48279126 0x1e9c437873c90eb 0x10343014893800e) (w 0xe741d7829295a7 0x2b5e185832695ab 0x1ffe40c88890ffd 0xcd240cc68d0c05)))))) (q (q (q (q (q (w 0xc2c19f4ad986ea 0x2b76110833295b7 0x2b7e1cf83b30525 0x3ba3a2c7470e89) (w 0xab414947478636 0xd4419b833507b6 0xc743684ae1862e 0x2b4e569851c95c7)) (q (w 0x1f1c572c8411055 0x1ce43f3841495cf 0x2bae247880715d3 0xa4a53dc11514f5) (w 0x82c3034aed863a 0x2bc636986e495df 0xf441fa462b8c56 0x2bd6341860295e7))) (q (q (w 0x14ea57bc37507ed 0x2b9c1a14af995ce 0x200e420880295f7 0x1aaa3b9c74f0ee5) (w 0xe9c5194afd8cfa 0x239257fc3fb07f2 0x206c4454b0181fa 0x1cfc39e80069037)) (q (w 0xb3c16383f28e7b 0x222e0c781e28e7f 0xd32568c51115a1 0xcca576c24b15da) (w 0x1d3c3d14b03862e 0x1f22582c2670f47 0x90414947c98e9e 0x2c260818a68960f)))) (q (q (q (w 0xfc23a7c74f0f7d 0x224c14347bf8602 0x2c2e1108b029127 0xcfa3d3c7a7050d) (w 0x1b42354b0d8d72 0x202e405848e961f 0xa4a588c3950525 0x1652589c3ad0736)) (q (w 0x1a043024b158322 0x1eec444876c962f 0x2c6607e88ee8f77 0xcd258dc0350669) (w 0x40c1954b1d855a 0x2c861e68a16963f 0x1dbc400c8651001 0x2c060818b009647))) (q (q (w 0x1482190c0eb0641 0xc2419c4b258ffe 0x1b4034889e964f 0x2ca63478604913f) (w 0x1a595ca490ed9 0xd1239cc7390e6e 0x28343dc4b2d879a 0x1e7e432879e965f)) (q (w 0x1cde0038ae90e6d 0x59c574ca230a71 0x2cce57d85389663 0x147c59acb2b02cd) (w 0x2ce6595851e966f 0x2cee1018207163d 0x147228ac5150da1 0xc741b94b3d881a))))) (q (q (q (q (w 0x2d061df8344967f 0xd0a5a1c7bb0655 0x10ac3034b458616 0x2d2604c80d4968f) (w 0xd32591cb2302d5 0xbfc06a4b4b8612 0x2d36215853085ff 0x14a25a7c41f0905)) (q (w 0x6340774b51883e 0x1e6a5aac11716a7 0x7123e0c7c11122 0x3c40bc4b578322) (w 0x2d6e3e4834696b3 0x15225aec05908d9 0xdbc3684b5f8a16 0x1640ba4b6186e2))) (q (q (w 0x2d9616880c096c7 0x14e25b3c08702fd 0x2da61a38ae795ce 0xeda588c3a11621) (w 0x89419b4b6b855a 0x2dbe522832896db 0x2cc25b8c5710dd5 0x7a25b9c0fd03f2)) (q (w 0x2dd61ed814b032e 0x1aaa5bbc3cd16d1 0x30a5bcc6b1096e 0x1b41334b7b85a2) (w 0x2dfe2b8866496fb 0x1ad630f86b50e59 0x1b5c5c0c6590dc9 0x10d42e7853a9707)))) (q (q (q (w 0xfd41778b10970b 0x3f44734b8787f2 0x2e2e2d0851e9713 0x17f41994b8d81fa) (w 0x1b9c35e86c30e32 0x156c53a45fd8dd6 0x1b24153833294eb 0xfe25c7c2ab0e32)) (q (w 0x61c5394b9185e2 0x209c3964187830a 0x159c37348278a6e 0x1b4c32886e49727) (w 0xa2414583de972b 0x192c2fb8636972f 0x240ad4b998da6 0x1ffc237415b8016))) (q (q (w 0x2e6e2eb85448fff 0x2c6e18b8b1b1605 0x2e7628885d30a89 0x26ca5cfc5130a95) (w 0x18a43594ba1829e 0x173c4fe46298d5e 0x14dc411851e9747 0x1b403388aa974b)) (q (w 0xe944fa8b10974f 0xe5c1d382929753 0x7242d481a6872f 0x2eb617e83fa9757) (w 0xd3a5d7cb3902c9 0x29ca5d8c05500ae 0x120a5d9c6950d2e 0x15c43734bb58a06))))))) (q (q (q (q (q (q (w 0x283e507846a976f 0x94a5dcc5f70c65 0x1b3c554834d059e 0x2ef6024817c9777) (w 0x10d428f88230a71 0x5fc01583369047 0x19643754bbf8242 0x188a5e1c5751783)) (q (w 0x20ac35c884110a6 0xfec1ea83969057 0xe5c5794bc587f2 0x2f1417e82f10526) (w 0x2f1e1788b1095e7 0x20ae29c882b16d1 0x17c25d6c3a11759 0x1c3a5e4c5b709f2))) (q (q (w 0x2894481481b9036 0x28ca512c95b12ce 0x2f2e1fa83fb05fa 0x17ba428c86510a1) (w 0x17642f74bcd89ea 0x13d42eb85ee979f 0x2f4e2d485ea97a3 0x2b44494bd58ba6)) (q (w 0x74c0c281830156 0x14b2055c1ed039e 0x2f0c46940ad8bfe 0x74e27685f0830b) (w 0x27844ff85cf1235 0x2f6632586ea97af 0x2f6e0be802902f1 0xcdc19a836516d5)))) (q (q (q (w 0x2f7616383f896d7 0x2f7e1d08b111466 0xfd41fd82fb1465 0xbbc05982da97c3) (w 0xe845888bdf1466 0xbf41494bdf97c2 0xfd41fd83d107aa 0x2f9639788dc97c7)) (q (w 0x2f9e281865b0d61 0xa4a5f4c72f11b5 0x63c1b94beb87a2 0x2fbe2a88b5e97db) (w 0x2fc6014802b0675 0xd425f9c18f0389 0x23725fac6db01be 0x19044e04bf797d2))) (q (q (w 0x1a0438c4bf98c8a 0x2ff62ae817c97f7 0x1aaa5ffc72f13a9 0x1cbc4c24c018c92) (w 0xb245474c039306 0xcec18c83fb151f 0x2e2c47d4c05866a 0x18da603c0f1023a)) (q (w 0x2e40f34c098096 0x3036092852c9817 0xcda607c6cd0665 0xb341fc4c118d9a) (w 0x30562858c0c9827 0x1a60bc4b70be1 0x174c2a347458e8a 0xfe416b86ae9833))))) (q (q (q (q (w 0x1b6431b4c1b85e2 0x11ba60ec5f70c92 0xeec1fa4c1f80d6 0x1241a74c2186ea) (w 0xfe41ea8b109847 0x1cbc4fa4c2587f6 0x20aa614c9f9184f 0x2cc0f34c2b886a)) (q (w 0xf7e1b283de985b 0x1aca617c731132d 0xeda618c5030cb6 0x1cc44fe4c33851e) (w 0x30de169834a986b 0xc5c1a882cf069d 0x1af437f82931873 0x30f636d83509877))) (q (q (w 0xf7e1a88c3907bd 0xcda61fc72f1331 0x2c942354b1d963a 0x31060908b6c964b) (w 0x79a3f1c7e50fc5 0x310e1ee834905a2 0x722622c2c70691 0x2b841ef4c478062)) (q (w 0xf7e18b83351872 0x11aa624cc2f13f9 0x194c2404c4b886a 0x28cc1fc4c4d8a06) (w 0x3c0048130989f 0x314e029834a98a3 0x14aa62ac57514f1 0xf545c84c578b66)))) (q (q (q (w 0x31661d483990526 0x257262dc5c50bd5 0x1cbc4b64c5d8ae6 0xea41cc829298bf) (w 0x318e397896a98c3 0xee2632c1091715 0x18c2633c289051e 0x31141fc4c698bee)) (q (w 0xbc46304c6b87aa 0x31be016852c98db 0x31c6360812302fe 0xd22639c4350a69) (w 0x1f943bf4c7587ae 0x316e2cb8c5a8eff 0x2722626c44b1899 0x31de37087350c8a))) (q (q (w 0x2f1e6128bc717c5 0x1c5c612c6c50c11 0x1b2433a871898f3 0xe941fa8335180a) (w 0xc5c18d815c980b 0x2dee0278b7a98f7 0x1c0a5b2c04f16c9 0x19dc35047038cf6)) (q (w 0x116620384588d43 0x114a22ac40708a9 0x102428b4453880e 0x10b6202842c8a2f) (w 0x115a2a6c5590a99 0x19dc5594457880e 0x31f636b83509567 0x1b92190c36f0641)))))) (q (q (q (q (q (w 0x155c60a4c7f8dae 0x320608e8a0a982b 0x8ea33fc66d0cfd 0x81411c423b840a) (w 0xc5610383148473 0x105220bc3ff082d 0x100421f441587fe 0x10f6200843c887f)) (q (w 0x17d234cc66f0d31 0x80c10845f58ce2 0x84e10182128423 0x2e3a542c1511509) (w 0x101455a4b8f875e 0x2bb636d8aec956b 0x2eca5ddc6c11775 0xb2c5024bb38cde))) (q (q (w 0x281661c8ae08597 0x1a50cc2031431 0x1cec00347438e86 0x1e3a080068e77) (w 0x3723a0c75d01b9 0x1d8406e475d8ebe 0x1d7e3d2828681bb 0xa92143c7a9050d)) (q (w 0x1ed418a42a58f5e 0xc563db83148ec3 0x123a1b1c7cb06c5 0x202424747a5900e) (w 0x1ebe406848e8f53 0x123a3dac80f091d 0x211c2fa448f9022 0x1f2e42585f48f6f)))) (q (q (q (w 0x17d2403c8450be9 0x210c2fa48099092 0x203643486ba8beb 0x1aea407c86d0d75) (w 0x220437d46bb90d6 0x210e44286fa9023 0xd8a37dc8830df5 0x22243a043639122)) (q (w 0x2036444880c8e83 0x1dc2152c8650549 0x21043be47719082 0x1d76420875c8efb) (w 0x1d6a3bdc7e50ef5 0x1f9406e475b8fca 0x1e4643e879081bb 0x1d7a3f2c87d0fe1))) (q (q (w 0x21f43d2475f90fa 0x17d643e85f48f4b 0x1cea3c3c87f0f0d 0x21fc3d4473b90fe) (w 0x1fc643f88068f53 0x1e223b2c86f0ec9 0x21bc3ca478990de 0x1fa643787e88f2b)) (q (w 0x1eda3fac86f0fe9 0x21843c547b790de 0x1fae43087ea8f17 0x1a3fbc8610fed) (w 0x2184143400790c2 0x1ebe43087ae850f 0x1fb23b4c83d0ed1 0x20f43fc47ed907a))))) (q (q (q (q (w 0x1d0e41e87428ff3 0x1f623dac83d0f69 0x1f6c3c747d98fb6 0x1dde3ed87768f1f) (w 0x1f523ccc7db0f31 0x126400a47d58fb6 0x102620480148933 0x52202c4050029)) (q (w 0x26bc00a47db924e 0xff61fe8014900f 0x52203c4070029 0x124c00a440b8816) (w 0x127e24f80148927 0x5241ec9410029 0x268c00a4841933e 0x211e4c48014908b))) (q (q (w 0x52424c9b70029 0x269c00a484b9376 0x21964b9801490c3 0x52434c9ab0029) (w 0x256c00a486b9196 0x21be454801490db 0x128a00ac8ed0029 0x3425140138026)) (q (w 0x4600884a2801b 0x2022251c2090f95 0x8242fa47cb8412 0x1fc610487f08beb) (w 0xd223dbc2090f6d 0x3c165480995da 0x21f603b8c4c8597 0x83c187830d1125)))) (q (q (q (w 0x2d3a43fc32f0652 0x220e28188818cb6 0x3400880131365 0x108c241488593e2) (w 0x1012444c65b0a06 0x26ca448c1450276 0xd02454c1450276 0x1b6c31b48cb877e)) (q (w 0xd02493c24511db 0xbe41da49418f92 0x1c7c38b86b30dfe 0x289a4adc65d0d02) (w 0x2a041944973879a 0x86c18d83369313 0x268e54f86e0933f 0x269e28186690901))) (q (q (w 0x26ae4ae843512c5 0x26be2e685c90f69 0xc5c4dbc219066d 0x1cd439989fe9377) (w 0x2b8627a85e6953f 0x28e4576c50f0809 0x2dbc5134b4f8a62 0x31361df8b6f8616)) (q (w 0x320e0a2813b10d9 0xfd417782fb17d5 0xf541fc4beb87f6 0x321e1848340990b) (w 0x322616482d501a1 0x148a645c0350665 0x29242904c8d9656 0x1c6c1558a88991f)))))))) (q (q (q (q (q (q (q (w 0x155437342ab8e3e 0x8cc4494a898daa 0xbbc1494233845a 0x16406c42fb85f6) (w 0x324611886209127 0x152a649c1151089 0x80c1314c958d8e 0x321c19c4c97840a)) (q (w 0xc4c1a04c8781e2 0x5541eb834c9933 0x260448c86dd062e 0x32763cf88769937) (w 0x247264fc0250a45 0x59a650c98507ae 0x292428f4ca381ea 0x82c02c8268994b))) (q (q (w 0x32a637f871a994f 0x2a23b3c0070ecd 0x8c43114cab897e 0x46409683fc995b) (w 0x440098846995f 0x8bc1a14cb1801a 0x34008884a9967 0x165c28f4cb593f2)) (q (w 0x29760a98a5c996f 0xd5c1e782870fad 0x84c3a1878c8faf 0x5340a989b29973) (w 0x2e860ab8ba09977 0xfda65ec3ff0a39 0x113c0084cbf9466 0x33061058264889f)))) (q (q (q (w 0x1ec6174875f0f61 0xcfa661c7a51025 0xcd2662c311078e 0x82c5934cc7862e) (w 0xba615d82e8964f 0x332633b82d315a9 0x2122665c6b90c45 0xd12666c157029e)) (q (w 0x992667c2bf057a 0x43a668c2050406 0xe8c47e410f8ece 0xe946634767874a) (w 0x33563b9887a99a7 0x247266bc6e102d6 0xf3a66cc9f9197e 0xe945814cdb86be))) (q (q (w 0xce4364871a99bb 0xde40da4cdf874a 0x3386036846c86f3 0x5b2671c0390809) (w 0x841324ce580da 0x33a6096884899cf 0xd4a675c80310f1 0x26546584ced82aa)) (q (w 0x33be18388b89963 0x33c6370885110ed 0x1eaa679c013080d 0x18ca67ac2df05c6) (w 0x218267bc69d0496 0x2774009800d0022 0x1b745d0854899f3 0x33f608c8ac699f7))))) (q (q (q (q (w 0x33fe1d1812b198d 0x2212680c23104c9 0xc1c1fb4d038dfa 0x5ac5088b2c9a0b) (w 0x18c416982929a0f 0x1a2436286ff0c6e 0xfca684c71f0e36 0x13ec4424d0b8776)) (q (w 0x2212687c4f31a1b 0x1bfc38c4d11952a 0x345634e86389a27 0xa4c56a86890e31) (w 0x34660088ce29a2f 0x346e0b58a110689 0x32d64fc80131969 0x155628585550a55))) (q (q (w 0x2f7c5c382d71621 0xbc41494bdf97c2 0xc1c1fd4be185fa 0x11042248cf29a3b) (w 0x347e17980d499e7 0x942690c119080d 0x348e31b863105a6 0x3496240802d08f1)) (q (w 0xcd2693c1190a59 0x55c2a34c8b9916 0x144c2044d298892 0x34b63b988549a57) (w 0x34be17980b301a9 0x34c60958b130669 0x2172699ccbd1341 0x8dc1a1485d8fda)))) (q (q (q (w 0x211a69ac7ab0e86 0x35c06c80b10126 0x34e610583369a6f 0x34ee06b802701a9) (w 0x18ae318862b0c65 0x189e31384e108a9 0x1c0a69ec0e5034d 0x158c373470386da)) (q (w 0x15ac33245638daa 0x35c01380a88ad7 0x13c42f74d3f81aa 0x30a6a1c5db1a83) (w 0x137c22c4d45809a 0x204090817e9a8f 0x352e2d985309a93 0x5f409a800f0119))) (q (q (w 0x2f8a6a6cbdb02f2 0x165c2f54c5998b2 0x35462ba86ea9a9f 0x25426a9c14902f1) (w 0x12c22a4d558e5e 0x355e2a4854b0bae 0x13f4008800d0119 0x1246044d598a12)) (q (w 0x356e34186b29813 0xcb26aec00d1079 0x15226afc20b0e9e 0x9241a44d618292) (w 0xb4c31782528493 0x1ec0bf4d6380ae 0x194632886e89acb 0x2aa60a48aa90a95)))))) (q (q (q (q (q (w 0xeac1fa8aa30e31 0x1dc2044aa395fe 0x35a626f84549acf 0x35726b5c54b0a92) (w 0x25226aec0130022 0x5fa6b6c9430c7e 0x181a6b7c179008e 0x1b6c1294d719822)) (q (w 0x1afc3034d7385a2 0x35de286852e9aeb 0x18126bcc0c103cd 0x14ba6bdc6850442) (w 0x1b24367871d0c02 0x2d8a38ec33b066a 0x35f6290846f01e2 0x30da6bfc5f70c09))) (q (q (w 0x89441e4c3785ae 0x360e0968b6c9b03 0x31f26c2c41f0a61 0x314e18b86d718a6) (w 0xd226c3c05304a5 0x17dc3154d898452 0x2e026c5c6d30c96 0x188a6c6c6811462)) (q (w 0x142c294486790ce 0x197c2af86e89b1f 0x36460938b6c8abf 0x36125a8c56516a1) (w 0x15445414d938aca 0x365650685389507 0x1c7a6cbc5671781 0x140c3594d998b66)))) (q (q (q (w 0x36761d68b0a9b37 0x179a6cfc1d90385 0x17ba6d0c5d709e2 0x36962ac8da38a06) (w 0x229a6d3c57d0a3d 0x13b4284846700d2 0x2a3a6d4c3ff0802 0x36ae1fd83f506d6)) (q (w 0x14aa6d6c74d10e1 0x59a6d7c529006e 0x163c2f54c8d991a 0x36ce2ad8db18b16) (w 0x338a566c07f1599 0x36d619d83350636 0x14aa6dbc0fb02cd 0x119a6dcc567195e))) (q (q (w 0xffc20085ed09da 0x36f633082789b77 0xffc6dd81610a41 0x20a440088251492) (w 0x261a0b0c4010a72 0xcdc1d183091196 0x24241fe82191402 0x3f447581910326)) (q (w 0x2684036893f02ce 0x28062c8858b1b72 0x11ac6ddc63d0dc9 0x2cc26dfc3ff0802) (w 0x5846df8a0101e2 0x163c2c88db91342 0x20b43b987c90b16 0x100429c88291002))))) (q (q (q (q (w 0x28062b3852a82c3 0x36e607881031342 0x17ac2b385211341 0x29240b089591b72) (w 0x10044ce8539104a 0x162c2c7859107fe 0x15c451f4161934a 0x5842c7858b1b73)) (q (w 0x5842ba88c882c3 0x5866d889711b66 0x17aa6d8c4010a71 0x37064648dbf8aea) (w 0x23240fc80fd02cd 0x36c441687731b7e 0x162c2c7819111d6 0x73c0f98dc09b87))) (q (q (w 0x173c29e882d0efe 0x6042008dc31212 0x370e1e0858b0b1e 0x14bc19b899f19c5) (w 0x8c44ac893f195e 0x32be1a083450616 0x268429c882d0f92 0x164420083c11b86)) (q (w 0x159c6d74dc38b16 0xf34484819907fa 0x14e441687c9195e 0x26a42c585910802) (w 0x32be36189b90da6 0x37161ff80fd0a41 0x289c4ac81271415 0x64c48483fd079a)))) (q (q (q (w 0x29246e288eb0322 0x36c441688250f92 0x32bc4d08dc1130e 0x1b4c4dc89a91b86) (w 0x36cc4d281610d86 0x5862c5858f12e2 0x26e2505ca970651 0x28343a885350e42)) (q (w 0x5d2657c4030802 0x23ac0c8819302ba 0x148402c80f10212 0x32bc3fe881708ce) (w 0x26844ce85ed09da 0x15742b48573134a 0xffc200830b0bd6 0x64e4b8858f0b16))) (q (q (w 0x191402c8a9d127d 0x100423284670c7a 0x36543fe4a9d87fe 0x26944ce8a9d195f) (w 0x17ac276855d0ae6 0x162c2c784010bda 0x28e62b48a38953b 0x26c40c98a9d12b1)) (q (w 0x1cbc4dc419382c2 0x2cda6d9c9b5153b 0x29fc4da4dc183d6 0x370e2c58593153a) (w 0x28346e2c8710dc1 0x58454e89b09b8f 0x28241ba871a953b 0x14844108dc98e9e))))))) (q (q (q (q (q (q (w 0x4ba6e5c3ff0206 0x14ac29480e1006e 0x26926e6c58b0b22 0x37342a88dcf8a72) (w 0x3ec19487b9141a 0x1c6c1ba83ab11d6 0x2a744da8dcb1342 0xc2c2c585930802)) (q (w 0x64c4648dc312b2 0x64e0b089b112e2 0x2a762c585931439 0x14242f64dc3936a) (w 0x3736281899c9b97 0x64c4c387351b85 0x18c20b0c1611362 0x2f40f341938886))) (q (q (w 0x374610d833a9b87 0x261c6e9c7331371 0x4c00683fc9bab 0x12d46ecc4f51baf) (w 0x2fec4da4ddb935a 0x36ae6d5833a9bbb 0x6926efc1090651 0x11aa6f0c3670746)) (q (w 0x378e1ff84010c8a 0x89a6f2c6d90a95 0xeac38f4de78562 0x373a6f5c6811bd3) (w 0x37b64388a0d0802 0x37b26f7c3031589 0x1b6452a4ded8aba 0x100c2008cac94ab)))) (q (q (q (w 0x376627e8dd89be3 0x2c440d182eb189d 0x36ac1b383a30742 0x2ac40d24df3935a) (w 0xce436483190636 0x370a6fac3a502c2 0x4c1498a330bb6 0x16ec2db86ff0346)) (q (w 0x3944d6871f0e32 0x89411083fd0d02 0x36cc0b083a51bea 0x6941b78c8a9b87) (w 0x3841fe8de1024e 0xd026e1c1611b86 0x205c65e4de18776 0x165c37689a10ea2))) (q (q (w 0x100c53787191b32 0x313c0d14cbd8d02 0xd9c1d583a917c2 0x26e439789b5197a) (w 0x25644b8830b135a 0xff265ec1611b86 0x37326e1c0e10252 0x25044164da99b52)) (q (w 0x32f665e8dd49283 0x352a6e6c4fd0be1 0xd9c0d28dc30856 0x16cc6d786c70e36) (w 0x1b8a6a5c3fd0ace 0x1bb43a84dc38cb2 0x9c0bb4df58806 0x32013c11b0392))))) (q (q (q (q (w 0x37de2f885db096e 0x14826fcc5751b7e 0x40c50487bd103e 0xac63c4dfb87fe) (w 0x76400681770966 0x36fc6fc85f10bb6 0x25646fd88c90aea 0x6942dd83b10376)) (q (w 0x26b41ba8367034e 0x7666fb85ea8377 0x25640788c470671 0x29241a0830b0a42) (w 0x36c441688250f92 0x69c0ec855b134a 0x1c6c4dc86ff0782 0xffc4d685bb0e3e))) (q (q (w 0x3f464641d98376 0xffc2ba88c903f2 0x176c6ed85ee988f 0x16dc0068597188e) (w 0x6940d083710e36 0x26840dd81d911d6 0x5844b889ad1a96 0x261c1fe8cbd1362)) (q (w 0x7663648ab08377 0x6ec190836f034a 0x1af45c041bb82c2 0xfd41b581a71546) (w 0x1482190c3ab135a 0xffc0818df5102e 0x584190436f8616 0x6ee65e89b10376)))) (q (q (q (w 0x1baa190c4f70bdd 0xdc45fd4aa38cc2 0x5840dd81a506ce 0x152426f854a8377) (w 0x311e2ba817886e3 0x159c4648b731341 0x2a4a646c4010aea 0xdbc4d04a938b6e)) (q (w 0xdba6a5c56706df 0x311c4648d4b18ae 0x295a1b7c33512b2 0x16f42aa4a578ab6) (w 0x394076836e8aab 0x3ae5fd80e101d6 0xdbe07280e1188d 0x352e36a8a570345))) (q (q (w 0x28240e7877d0f79 0x24244ac83bf03e6 0x26846a5818d0762 0x171426f80130aaa) (w 0x6044d685490a96 0xdd407280ed01c2 0x6062ad86d506ce 0x25641d88b7311d5)) (q (w 0x36c4416874f1412 0x315a2aac3750802 0x15544d088eb191a 0x2dcc0de8a0096e7) (w 0x6044d285551342 0x315a0c0c0ed01c2 0x29046d841bd8ace 0xffc0de89a10aab)))))) (q (q (q (q (q (w 0x1b5452b41bd81f6 0x25640de89a51403 0xeac1d288eb0346 0xdbc4648181130e) (w 0x3b407280eb06ce 0x5844b881bb01c2 0x14b2070ccbd1362 0x1b9a075c52b0976)) (q (w 0x190c6f841818ade 0x6f64d68dd88377 0xfe21b7c80108d5 0x2f0c4d84a578776) (w 0x37cc4c34b73997a 0x1cc44ac80f1127e 0x214418585211be2 0x2094414880d1492))) (q (q (w 0x159c4d289a10a6a 0x100432c86eb0ab6 0x1714377840307fe 0x32345ca89a8991b) (w 0x34cc2cb85ec991b 0x14e44128a491a97 0x10042ad8567134a 0x214c401846a9b7f)) (q (w 0x26a449f8df100da 0x36fc3758bd90cce 0xffc2008b7f133a 0x2dcc46481bd191a) (w 0x26c407089b502c2 0x373a429c971197a 0x14f25b9c4010ab6 0x25cc4844c8d8802)))) (q (q (q (w 0x1f2464689a50bb2 0xc2c35d880f15ca 0x203e2e286ef0806 0x323437186d51349) (w 0x3c46f9490996e6 0x190c4d0893f0a42 0x1bac4ce89a90ace 0x1cc44c38b7f172a)) (q (w 0x256448488251492 0x18f41ff85c5101e 0x159c0de8d4a901f 0x2094524863d0dd6) (w 0x16c4298480f901e 0x203c5b986ea9213 0x5844b888530c7a 0x3844da8cbd1362))) (q (q (w 0x1542a440e19372 0x1b5437241618a8a 0x214e029854a901f 0x2dce1ff81030a41) (w 0x1b94361821b066d 0xffc29080f10cce 0x20a442881bb127e 0x20945248b7312b2)) (q (w 0x23242b389a11b62 0x2f042b8899d0aea 0x3236376880c8377 0x5aa0ddc1bb1351) (w 0x6ec4d24cbd80d2 0x6ee4b88a75172a 0x9ea6a5c30b0651 0x302c1494db180ea))))) (q (q (q (q (w 0x692605c9ad1466 0xca26dfc6ff0b26 0x13cc2414dcf8716 0x376e32286e09bb3) (w 0x6926f9c07502e9 0x36fc38d8367153a 0x2a76070800f0b66 0x37de1ff80fd0aa9)) (q (w 0x36aa2aac3ff0aa9 0x3c40848959074a 0x375447589ad0aaa 0x6ec4d88a9d1342) (w 0x6ec6e989b08aab 0x2a746f58986953b 0x37aa2aac5550b76 0x1b1c38d4a9d8b76))) (q (q (w 0x153c25b844e9bf3 0x69c2ec81530bda 0x1af436386ff0b26 0xeac38f871b001e) (w 0x6820d3c9ad0b76 0x1c6a227c58f0bb2 0x36fc0d2859386ce 0x302c1d4871a9bf7)) (q (w 0x67a605c1530336 0x36fc6fd8c0b0b26 0x79a0cfc00f089e 0x440a9836b0176) (w 0x162c2db81a1034a 0x26b40d3844f033e 0x15544d28dd5001e 0x38607081bb1362)))) (q (q (q (w 0x67e35e86c702c1 0x1c7a0d0c5bb0bd5 0xc2c40641a7982e 0x15562ec8a5c889f) (w 0x19143708ceb1bc5 0x29761858dce8b27 0x302e27c841b08f5 0x305e2cb85b51a65)) (q (w 0x6ec4d880e11b65 0x33ae28185ec81c3 0x37546dfc3a30389 0x14845b980f112b2) (w 0x20944758a49182e 0x26944d085391bee 0xffc20085590aca 0x36fc4754c1781c2))) (q (q (w 0x165c07880fd12b2 0xffc699852116e6 0xc0c3594b739342 0x18f4322893f0d02) (w 0x21cc699cda90dc2 0x267440e8a491002 0x20044388d329b53 0x269429c8829141a)) (q (w 0x10046d48b730aa2 0x261c60b899d01c2 0x29ba4d2cdb31ba6 0xe945324b73874a) (w 0xfe416b8c60982f 0x1a0418186ab07f6 0x1b8431e8645127e 0x37b42b9899d135a))))))))) (q (q (q (q (q (q (q (q (w 0x26944648dd51b66 0x164e03585929193 0x13f427a80110379 0x1a0438b85f10dfa) (w 0x142c51c41bd935a 0x34ce0928d84934b 0x6f646481bd1b65 0x44418d851301dd)) (q (w 0x2a840084d85827a 0x33c46f84aa18a9a 0x36a6287852a99e3 0x1bfc6e7c72f1369) (w 0x374c5fd8dce9ba7 0x26b45f082f11622 0x446eb4dcf9372 0x1acc35884c109ca))) (q (q (w 0x24fa6e9c585135a 0x192432e89a919e2 0x373c6e949a98c7a 0x25c40de89a90bc6) (w 0x9d416783f899e3 0x29945888dcf85da 0x229c2c9893f0436 0x17bc2818509133a)) (q (w 0x26a446489ad19e2 0x1a04689459392e2 0x164e2c98dd4914f 0x2a82444c0811111) (w 0x1dc0a384491816 0x26a62878ac69193 0x17a2550c5f70c0d 0x1c246ee4c0b8bb6)))) (q (q (q (w 0x1d4419486ed06ea 0x148441088170e9e 0xc2c20183ff01e2 0x712678c9a112b2) (w 0x4244758d138b76 0x205c6fa8bfa9ba7 0x3841ff8dd30a42 0x33c44d089590616)) (q (w 0x1482070c9710b26 0x374e1ff8cf19416 0x42447583ab1ba9 0xc2c07083751ba6) (w 0x26842c9895912e2 0x16cc6d940e19b66 0x11e2070c0e1037a 0x107c23c41bd8886))) (q (q (w 0x14a436387168b27 0x25c625984b711d7 0xd024d0c6610dc5 0x1bbc3a84dd38782) (w 0x3840dd89b09baf 0x6ee1538b2881c3 0x29522afc6d50abd 0x26c06c4ddd8a26)) (q (w 0x37b61d88a6e9bc7 0x164a6f8c37517f5 0x164e22084f30cb6 0x37426fac69f0d55) (w 0x37ee1d18df7823a 0x34ca6fec11d0389 0x107c6c74d338ada 0x37fe28885489b1f))))) (q (q (q (q (w 0x180a700c5b10a51 0x380e36586071bce 0x3844d68c591b65 0x44c4d449ad9baa) (w 0x51403b817c9b67 0x38166e385389bab 0x2924703c8730dc1 0x382e2008e049c13)) (q (w 0x382706c6dd06a5 0x26b64d689b11706 0x14a2707c6cf0699 0x9141a74e118b66) (w 0x385609283369c27 0x1b74024804b1551 0x2d7e36e8b5e9553 0xcda70bc317066d))) (q (q (w 0x5f270cc21b0222 0x38762b98e1b810e 0x387e34282f91b35 0x385a710c2af044d) (w 0x40c0b34e238436 0x2fec63686aa9c4b 0x4c4224c6d8d02 0x389e4e88011001a)) (q (w 0x38a608881211089 0x151c2a484511a55 0xc641994d2b8db2 0xbac5314e2b8436) (w 0x1a7417686aa94c7 0x9ea716c71f15be 0xd2a717c24105da 0x1b642294e318db6)))) (q (q (q (w 0x2b8a719c6330c6a 0xf2c5394ae38db6 0xe41134e35878e 0x38e630182ad1c6f) (w 0xec44744e3b8c0a 0x9f416382789c7b 0x249a71fcad50662 0x42c3a24e418bee)) (q (w 0x4c4354e4381f2 0x391646b800d0022 0x420d2c36b0349 0x14da723c4f109f2) (w 0xd941494e49941a 0x1c6c38b82b51c97 0x393e0f58db69c9b 0xd240268141017d))) (q (q (w 0xa413940bf96ca 0x6940f04e51806a 0x39063278e40834b 0x84220cc5b10831) (w 0x1e9c3a187891966 0x10c29c4e538f56 0x21c43e48a0d0686 0x10d45734e5590f6)) (q (w 0x1b4c49b892f1592 0x14da72bc207040a 0x289c72cc7c715ca 0x3976330891e9cb7) (w 0x59c72fccd50dc1 0x398e33086e49cc3 0x188a732c65f1251 0x399e1048205086a)))))) (q (q (q (q (q (w 0x3032734c1490a95 0x26da735ce150bfe 0x55c53b4e6d825a 0x39be397893294ef) (w 0x3162738c931178d 0x1ccc49b4e739262 0x2e0c73bc9331ceb 0x26ea738ce71124a)) (q (w 0x4843ed4e798242 0x33540b64e7b8222 0x39fe1ea8a9a9cfb 0x35a5dcc24b1771) (w 0x382428f4e818a12 0x2aa6554817c9d07 0xb24149836d17f5 0xe941fd83f5171e))) (q (q (w 0x158c4994e859262 0x86c3408d7e9d0f 0x3a2631e863f125e 0x3a167428e751249) (w 0x81c1028ac9126d 0x3a363a68dc49d17 0x3a147434e8b9d16 0x18f47338e649d0f)) (q (w 0xe9456489249ccb 0x399442a87c90bfa 0x1bac3698937125e 0x24b410382050dce) (w 0x17f673889231d0e 0x21563708dad0685 0x18f4732c207040a 0x17f44998e711246)))) (q (q (q (w 0x39c473289229d0f 0x298a747c5fd1266 0x24941d283fb1c56 0x303c0438e3e9d23) (w 0x3a2430289291822 0x24cc10d89310d02 0x38fe7478e870bfa 0x180c34e8ad51b69)) (q (w 0x21f434086a91cf6 0x24a449785030bee 0x38fc48f86450c82 0x24cc4988e871d1e) (w 0x4c3ed45fd8bfa 0x39ee0068e3f8022 0x39c449186451cc9 0x3a247458e909ccb))) (q (q (w 0x248c4988e65123e 0x24a42ba89331ce2 0x36622fec5fd0ae6 0x10d45b44e658d02) (w 0x15c41fa89290776 0x1b4c375892d125e 0x8141d286e50daa 0x24cc7388923040e)) (q (w 0x395c4944e879d0a 0x1bac372892d0ae2 0x1af45fd4e5794ea 0x3a1c72b89249d13) (w 0x39c4491863d1caf 0x248a743ce851266 0x3a144998e711cae 0x3a1432f89329caf))))) (q (q (q (q (w 0x1d341a1465f9cae 0x24a403682650f36 0x80c10382050cbe 0x17f445f8e711246) (w 0x24cc72b8e5d1d0e 0x86c58b45fd9d0a 0x197e33086e50d7e 0x2b1a72bc2211651)) (q (w 0x2fea72ec50b0aa6 0x12f42164e71874a 0x3a1e41285389d0b 0x81c49b86ef101a) (w 0x10d42fe89350412 0x2e544978b7f1252 0x24da745ca75125a 0x17f449a8e8f8e5e))) (q (q (w 0x422fece8b1266 0x90468a4e8b89ca 0x3a4674789329a2b 0x38ca67ec50f19f9) (w 0x38aa719c63509ae 0x7dc0b64e93872a 0x23262b088c89d2b 0x3a5e31984e108a5)) (q (w 0x2e4a6f9c1451be5 0x15945634e998dae 0x3a5e74b89269d37 0x17c274ec5670dd5) (w 0x3a7e28185650b6a 0x3a8610482071019 0x80c1038709064d 0x2a4475085fd1242)))) (q (q (q (w 0x399c5ca892e9d43 0x3a84427856b1252 0x15ae4958e8f1266 0x399e10382050685) (w 0x1f0c7338c7f1245 0x18f474789331d42 0x2f0c748456b8ad6 0x3a4618e834a9d1f)) (q (w 0x1ba2750c6611aa1 0x291473346e98dae 0x17f449082031612 0x207c383851e9d47) (w 0x2cec3dc87bd0ea2 0x15ac74788bf0206 0x17f44908209040e 0x1bb450e89348ad7))) (q (q (w 0x40c747c51f0b2e 0x82410387510ad6 0x2cf2752c5fd1242 0x17dc38b86030b2e) (w 0x18f4320892f0d02 0x249456288e0967b 0xcac16e83e90212 0x1e8c3a78c97064e)) (q (w 0x80c59e86e110f6 0x1d44376856b126a 0x17f44908209040e 0x37c66f88326967b) (w 0x81c370887b0e9e 0x24842b589350406 0x15cc5334ea78bfa 0x38b2755c9291d53))))))) (q (q (q (q (q (q (w 0x24a431f892f0d02 0x42447085bb1d52 0x247c753863d1d1e 0x15ac49a8931167a) (w 0x82410387510dda 0x3a9445f85fd1242 0x147c08488e0967b 0x17f449085970b76)) (q (w 0x2d9e2b98b669d1f 0x3aaa59ecb3d1265 0xdac5314ea58c8a 0x3a9448f8ac507ea) (w 0x24944988e8f038a 0xdd44708e7501e2 0xc9c37088bf0212 0x1ee44388b3b0656))) (q (q (w 0x24d41018207167a 0x24cc2fe89210ad6 0x80c1038df0967b 0x1d4437685fd1242) (w 0x2cf441088170e9e 0x15ac49a8209040e 0x37c636b8e62967b 0x238473ac5bb0e35)) (q (w 0xcac193810906ea 0x17f44908203040e 0x22fc5e18b3c9d1f 0x2e0c4914ea39d46) (w 0x24aa59ecb3d1d46 0x14ba751cb3d1d3a 0x19647514ea58d8e 0x294e529879c9d47)))) (q (q (q (w 0xb741938acb192d 0x81c1fa83f906ea 0x2b2e2fe89210406 0x315a64bc08702ed) (w 0x37e62b485b31bf2 0x13662f584d90be1 0x1f6c70884bd0022 0x48c08986c70dfa)) (q (w 0xdd46fc8d990e36 0x37e62d985691262 0x3a8e75187331265 0x3a9e28185650be1) (w 0x1d347338c591245 0x15ac49a89310f72 0x3aae1ba8a6e9ccf 0x80c1038e67064e))) (q (q (w 0x24ac2d985fd1242 0x24942b58935167a 0x1b6c5dc456b9d46 0x15ae2b58936967b) (w 0x24b25dcca970a3d 0x399e32c856b101e 0x16ec2e980271c7d 0x9e2b5892d1262)) (q (w 0x39ea71fc07f02fd 0x20423f4e7b9262 0x4f46ee4ea38846 0x2a342888e8a9bbb) (w 0x51c6048a550a8e 0x18c47518ddd0fb6 0x24c436c85f7088e 0x248a52ac56b125a))))) (q (q (q (q (w 0x81c10281490686 0x9a546c56b125a 0x15242dd85d7034e 0x42435e86c711c2) (w 0x24b46fc892b1d1e 0xc9c1ba832b0ad6 0x81c2fe89210406 0x1acc26d86a0804f)) (q (w 0x29544944e8b8d56 0x295673389330c8a 0x992565c3bb1595 0x1f140bd879f00b2) (w 0x2b2c5238adb01e2 0x17f44908203040a 0x2956739892314aa 0x34ac2a584df0025))) (q (q (w 0x14ac07585ab0fb6 0x24ac03a807f0a16 0x291c078810902f6 0xc0c56288e114ae) (w 0x81436c8a55123e 0x17f449082031262 0x39cc491856b125a 0x2d6452b8a4682f7)) (q (w 0x248410182050606 0x1f6e73989230bfa 0x21343108725126d 0x8141958a470f72) (w 0x24841048203040e 0x1c943104a478bfa 0x164668879b109a 0x1904104820502ee)))) (q (q (q (w 0x3c449b8e671266 0x399c4998641148e 0x1f0c54880268413 0x1f6c48f820915b6) (w 0x39cc491817b125e 0x9e2fe8921040a 0x9c4928e671ced 0x238469e8d12804f)) (q (w 0x3a3c08486ff0dfa 0x3c41ba8df91256 0x1f0c548832b064e 0x81c0138143151a) (w 0x24842b5892d0406 0x15ac496855d0bfa 0x5ee01c842c804f 0x1acc34f84b31cf5))) (q (q (w 0xe411382ed0d56 0xecc56f86050c06 0x287453786c50dfa 0x16ec2fe89310d02) (w 0x1a1c27e86b2840b 0x1a2434f82928413 0x39ec27a86b30d62 0x1ccc4928be10412)) (q (w 0x1bfc73389331262 0x247e50e87db8dfa 0x248e2b58bd11259 0x18fc497869b18d9) (w 0x39ec49185591252 0x249448f85b70b4e 0x24c43ed86e10e66 0x2a44439856b125a)))))) (q (q (q (q (q (w 0x81447080fb0656 0x399c4998027117e 0x80c2fe8921040e 0x16dc0d34027926e) (w 0x81628485ee834f 0x2f442db85a71cf5 0x15ac496855d0bd6 0x142c2a88c568fb7)) (q (w 0xcac59d80f11256 0x15ac4968203040e 0x81e2fe89210407 0x24843ed8203117d) (w 0x2a4470342038bfa 0x399c49982030bfb 0x81a101c0270c7a 0x18f473389330bfa))) (q (q (w 0xeac54a4027804e 0x1f6e2db8dcc840f 0x15742eb85d31cf6 0x24d41018027117e) (w 0x39ba013c56b125a 0x9e49b80271cce 0x1eda101c4030f95 0x100c251456b8806)) (q (w 0x17d620185f48947 0x1552201c4030fe1 0x49471445558ab2 0x1f2e2a98d8e8f6f) (w 0x37723f8c56d1b65 0x159444148bf8ac2 0x21f62b9887c9107 0x25c2315c6d30c55)))) (q (q (q (w 0x15cc44448e1896a 0x247e36e8a769113 0x37f2490c6551c5d 0x154c2c949238746) (w 0x249632a8d148b27 0x3682494c5ab143d 0x126c165492b8ab2 0x24b60928b4e8597)) (q (w 0x38b2497c4f51ab1 0x2c09b49318caa 0x1afc31c41338266 0xc6c70c41378c6a) (w 0x18e6281892e8c6b 0x24be4a780791365 0x71a499c0df173d 0x37b249ac4bb097e))) (q (q (w 0x16fc38e49378b76 0x34622dfc12b0762 0x2fe46b6471d8026 0x2e9c43a88cc92e3) (w 0x26264c486e090eb 0x1472523c4a30ea1 0x9c39b47ff8ffe 0x295654b832e8e6f)) (q (w 0x1c642cb83750a3e 0x16ec4744a778e2e 0x1bf42d78a86951b 0x2a5e25e871e950f) (w 0x39aa565c4ed08d9 0x15bc37386c10d86 0x267e08c899e9677 0x10d4574cae902d1))))) (q (q (q (q (w 0x17c25acc06d169f 0x147c45285970a0a 0x1dcc524816703ee 0x23a407e882d104a) (w 0x14dc2e28da2973f 0x2d644c58571173e 0x24f449b88e901fa 0x231c6cb898d0cbe)) (q (w 0x2e7e5ca89908cbf 0x203c4c7465f8cbe 0x5ea32fc6590cbe 0x180c3028c6d8976) (w 0x15dc668c6811b1a 0x1b9437586bf0ade 0x14e232fc6590cbe 0x140c2bc4d13886a))) (q (q (w 0x14da68ac5eb0bda 0x34f60b38d199446 0xafc586cb0d0c41 0x10d430f42c18582) (w 0x1a241d7871e9ab3 0x51c09e884a9adb 0x3c00481349b1f 0x1ea441b85d09b43)) (q (w 0x37764dc89f71b67 0x1472690c12d1a41 0x1d1439b848f0b32 0xc4c1a14ded804e) (w 0x1ce43b1810c9bf3 0xa5c1094dfd804e 0x386617284ee9c0f 0x40408180f51971)))) (q (q (q (w 0x99c1328169052e 0x359265cc02700da 0x4440bc4d658242 0x371c29b4e29827a) (w 0x38b62b4817e9b8f 0x21ba717c23f04e5 0x22cc008800d0026 0x13f42dc85ec9ccf)) (q (w 0x39be2a88e109cd7 0x71416a82b31c95 0x392e0f181e10386 0x39ce023804b0a8d) (w 0x39de36c84471739 0x10f273dc5c90a6d 0x4043a287fb8ff6 0x328c0b581670082))) (q (q (w 0x104c2904e8f804e 0x1fcc3d4873b0202 0xd1464c8043087a 0x283429c8e8f039a) (w 0x17243e487731492 0x371c43d887310e2 0x29ca209c0270dc2 0x3a3e01385c70b96)) (q (w 0x3a8e27f84f70019 0x5aa756c6cb0a5d 0x9c0554eaf83e6 0x61e01381868157) (w 0x21fa5d9c0271765 0x9c119487f804e 0x1ce601387388467 0x1cea003c027000d)))))))) (q (q (q (q (q (q (q (w 0x9c3a2473b804e 0x1cf6013873c8e8b 0x1eaa3a1c0270e85 0x9c3d647ab804e) (w 0x1e9e01387a68f5b 0xa1a3afc0270ebd 0x9c5394287804e 0x33d60138cf494e7)) (q (w 0x43a3d8c0270f61 0x9c3eb410f804e 0x34d60138d348faf 0x390a71ac0271c69) (w 0x9c7294e43804e 0x394e27686b2804f 0x8e2374c6610dd1 0x217a758c7430f2e))) (q (q (w 0x193c319485f8e7a 0x3ad62fb82451d67 0xa4a75bc6a10d59 0x1b2437f834f047a) (w 0xa9c3564eb98d7a 0x1ce43a94ebb8562 0x3af663f89848ea7 0x1aa275fc6d313d9)) (q (w 0x123a760c68709f6 0xe5c1fd4ec38e8a 0x3b1e35c86209d8b 0x21c43e4884d0686) (w 0x19743554ec990f6 0x1b740a785489d97 0x1a043594ecd8a26 0x236c768c5031d9f)))) (q (q (q (w 0x12ec54b4ed38e5e 0x3b563648716952f 0x3b5e08180fb11e1 0x72276cc55d0be1) (w 0x4da76dc2b7056a 0x5241a64edd960e 0x2d7a76fc6cf0d82 0x11542a34b5f8292)) (q (w 0x10c429a4ee19a56 0x390c2514ee38b96 0x34f2772c435086e 0x114431b4ee783e6) (w 0x29a774c6d9048e 0xe0c6ef40a7856e 0x3bb62078ec29dd7 0xdca709c6db1c25))) (q (q (w 0x14da777c6c50d9a 0x19dc6c54ef18b9e 0x3bce65288729b17 0x1aa277ac3031299) (w 0x3bde33a86770a06 0x3be633a867b0e31 0x3bee301817b0c09 0x3bf633c8675092e)) (q (w 0x3ad277fc6451de9 0x12c2294eb58db6 0xfbe1f78ef89e03 0xcd46da86cf1819) (w 0x18c2606c1251ade 0x10f2781c63300ae 0x202a782c80b0fea 0x5241a74f078ad6))))) (q (q (q (q (w 0x1b8464e82669e13 0x8c4746833e993b 0x37c0bf4f0b8616 0x8c456d4f0d82fa) (w 0x3bd63208ef49e1f 0x30a2788c2310689 0x8c468d43ef87de 0x11cc2b38efc9853)) (q (w 0x196435486eb0c06 0x19dc1f789f108e7 0x11ca1f7c6790cea 0x11ce33c86750cee) (w 0x9a43d0880308dd 0x399c16e89c500d6 0x125c250849d060e 0x18141058603081a))) (q (q (w 0x19d435484ed0cf2 0x1e864a68ef70cee 0x3914789c1f102d5 0x33e40aa8149122e) (w 0x10341a4846b086a 0x8a4118860912fe 0x200c13482670416 0x21ec43c87730f46)) (q (w 0x128424e84970dc2 0x271403586790cea 0xfbc16e87a10cb6 0x12741838e67129a) (w 0x27c477a84970942 0x40c0b443ef88e6 0x3bd63b981688f43 0xd3278ac23104cd)))) (q (q (q (w 0x38b26c3c34b1b0e 0x1dc47274f178246 0xc0c1f74f198f7a 0x27d45d48ef887df) (w 0x48c0bf42918522 0x8a4217813693eb 0x1fee3a287fa9df3 0x271278dc0370859)) (q (w 0x1b8431e8eff1dee 0x3c7e2ba86e69e3b 0x3c744f8864b0c55 0xfbc4f386790cee) (w 0x99c77c846c8c57 0x13b44e28eff00d6 0x253432486a91dee 0x27c418383031cce))) (q (q (w 0x125c33b82dd1b16 0x279c33a84a1093a 0x200c43d87a307de 0x180a1f7c62b10f2) (w 0x5d224bc6051c6e 0x44c0bc411b8236 0x12862e185ea893b 0x17b2315c0531779)) (q (w 0x19ec38b494d8b6a 0x36544384bbd8cea 0x265439989f89b17 0x142c7374d9587de) (w 0x16cc2858dae9cdf 0x3be639989f09def 0x3bf277fc1410691 0x36544f885670ae2)))))) (q (q (q (q (q (w 0x36566ca89f10dd6 0x14e2037c75300dd 0x19646ca47538876 0x332e665833e9b2b) (w 0x21c477ec7c9109a 0x3c7611886e110f6 0xcca790c1f3140d 0x365477c4f238d86)) (q (w 0xfbe4fc83ef132a 0x26526cac06d04d1 0x15c4294f258e66 0x1a643d6886290a7) (w 0x19d433b86aa9e4f 0x28346894f2987de 0x3cb6105832e9e57 0x34aa797c103191d))) (q (q (w 0x1152798c14317b6 0x19dc6004f3380a2 0x3b2a600c3ef0cea 0x3b2e1f786750cee) (w 0x27c44fc872f0521 0xd41134f3588e6 0x142c304852d1e6f 0x19e433a828d0aa2)) (q (w 0x3ce61ba8328851b 0x3b2c14687a113a1 0x11bc21a840d13ba 0x21e43b9880308da) (w 0x3cd44b386e110f6 0x14244e288b300d2 0x13b460089e70a06 0x19dc35586af0c7a)))) (q (q (q (w 0x235c4ca83ef0cea 0x188a146c47313e2 0x330c27746778466 0xc7c0a58b549167) (w 0x11cc77c48d78a1e 0x268a146c28d13f2 0x1b423749958206 0x1e9c117873c938b)) (q (w 0x2d562d98bbc93cf 0xca42cb83750e3d 0x1542294bbd8a3e 0x330e02085389803) (w 0x17b42f585050af1 0x3be602187449d97 0xfe21aec35d0315 0xa447924f3587ae))) (q (q (w 0x2db2148c47313e2 0x1cbc1484f3b8612 0x14c2148c47313e2 0x3c944f84f3d805a) (w 0x173c6e34f2588e6 0x3d0623989f11e7f 0x4d4289831f0da1 0x1b740a48bdb02f2)) (q (w 0x245c7a089dd0aba 0x19ec1fc8ac507ae 0xa3414883ef0cf2 0x16ec6f4428d96aa) (w 0x1d3c5248bbc87df 0x19d4370887b10e6 0x424185847313e2 0xa344bf83ef11f2))))) (q (q (q (q (w 0x259c33a8b5513a2 0x4a45a6428d8522 0x3c941468c268523 0x1ffa146c47313e2) (w 0x21c4d3447389da 0x19e628486ae8ceb 0x3ca2146c28d13f1 0x11b2146c28d0c7a)) (q (w 0x1fc08d467b80d6 0x1ffe016842c8237 0x5a247cc31f16a5 0x10c133491780b6) (w 0x25fe21e804112cf 0x14e24d3c1f31cc1 0x1cdc28e49d1899e 0x27c63a9874493bb))) (q (q (w 0x123c20a857d0a39 0x1d843a849f98fde 0x18823b0c673050a 0x15fc3a84b4d8d32) (w 0x2a542ed8d5c96a7 0xa341d88a871a2a 0x1ebc41985a296ab 0x309e24485a2977b)) (q (w 0x1d1429c805b12cd 0x1d86338876092cf 0x8ea6aec3a51c79 0xaf61328269057a) (w 0x37a62d485b91961 0x261271ec5050bd9 0x10c1324f25998e 0x3d0602d85391e53)))) (q (q (q (w 0xce27a1cd5d0675 0x334c6ae88e703b2 0x211c0398d3683b3 0x84c140831499a7) (w 0x3b3e32d8ece9a6f 0x266a7a2c93711fd 0x9fc11d4f478e5e 0xaf4703821304ce)) (q (w 0x3d1e7a389988477 0x3d267a2873513fd 0x246a7a5c3a507f5 0xaf27a6c98318ea) (w 0x38f44584f4f8f32 0x1840338aeb1386 0x14e40b484cf00da 0x369c2cb83ff0956))) (q (q (w 0x21ec3b9851f0a42 0x21c450688731492 0x22c66e385c50dc2 0x3d0271ec7351335) (w 0x1e3c4b387451c0e 0x1c1098f4092cf 0x283414187610f16 0x14141658cd28ec3)) (q (w 0x29442382931962 0x88418c831b0322 0xcd40e281c9044a 0x26644c583b11e86) (w 0xb2e146890711d2 0x1e2e53783b111fd 0x1d42669c6df1a29 0x146466946fb8df6))))))) (q (q (q (q (q (q (w 0x165c0af8cd38a66 0x8ea7a1cdc70b8a 0x1cec3a187930f1a 0x1b421a84371ea3) (w 0x3d4e2e8848713f2 0x1cbc4cc85bb0595 0x171c24784a5081e 0x3c44cd88e91326)) (q (w 0x371c29c84cf01fa 0x40407a8e0b12ce 0x1e8c4388a0d1162 0x3d0c28e832310f6) (w 0xb2e37088731492 0x29243b087331ea5 0x20fc29c84cf10e6 0x40407a8e0b12ce))) (q (q (w 0x21ec3d18871141a 0x34e41344f438dc2 0x1d44184831119ea 0x10d421b84a30e86) (w 0x121c2c189f900da 0x3d0c39985d1091a 0x14e426780f10596 0x382c4b3883f1b8e)) (q (w 0x2834458810101ea 0xc8c43d87a310e2 0xb2e37088731492 0x8c478a8e0704c9) (w 0x3d0e7a289fe9a73 0x173c4cd80fd1e91 0xb2e6e388b10596 0x6342f68e4710c9)))) (q (q (q (w 0x3d16112828d038a 0x25d44c181d9150e 0x1d9c663890511ce 0x17143b0848f0b3a) (w 0xf8c1918a0d12ce 0x168a7a4c57d0b2e 0x3d027a9c8350e5e 0x21ec3d18e55164e)) (q (w 0x3b1a593c871141a 0x8c41a283430e56 0x1d9c763cb270ff6 0x1f247a48f530b3a) (w 0x133c2be85d1109a 0x382c4b3883f0a72 0x21ec3d18871141a 0x3d4a7a0c3230dc2))) (q (q (w 0x17447a089c50952 0x21e4401851b0afa 0x14e426780fd01e2 0x3d47058967107e) (w 0x1e8c4388a0d0202 0x3d0619186e110f6 0x76454385bb1e89 0x260c48288e712ea)) (q (w 0x1d9c66383e30b8a 0x174439787671d8e 0x21343e48415090e 0x20fc3f78539099e) (w 0x21c45068e0b12ce 0x1474191887b0f46 0x76637088731492 0x23dc397893713e5))))) (q (q (q (q (w 0x32a543c5c7091e 0x1eac1728269053e 0x12342c187510622 0x8ac0578a870ba2) (w 0x1e4c3c682010476 0x1d0c65c87570f06 0x10dc0b584a30e76 0x1b421a840f08ba)) (q (w 0x1dcc7a0851d03b2 0x3c44398a490eb6 0x20fc29c84cf01fa 0x40407a8e0b12ce) (w 0x21ec3d18871141a 0x32e1f183230dc2 0xe8c5938c910ff5 0x19bc33888f70ec2))) (q (q (w 0x213443d87a30646 0x1ae45a641d990e2 0x8c478883430792 0x331c4c282018826) (w 0x764247859d0ece 0x218c29c884d0f92 0x21ec3d18e0b12ce 0x21c45068e7b0646)) (q (w 0x13b42f4429f8dc2 0xa7c22d89c50af2 0x146436f85970a36 0x21e4401815f0a66) (w 0x3d408080fd01e2 0x381c133429f8dc2 0xe8c792445d84ca 0x764100876191fe)))) (q (q (q (w 0x218c29c884d0f92 0x21c45068e0b12ce 0x1b84191887b0f46 0x17ac2dd89f283b3) (w 0x23dc3e9838f0e1e 0x19b433982850506 0x10dc2bc848f0e86 0x14740ec845b081e)) (q (w 0x32c2e78e7b053e 0x57c29985190dbe 0x171443988871492 0x14e426780fd01e2) (w 0x40407a8e0b12ce 0x21ec3d18871141a 0xb2c1f183230dc2 0x254a065cdc71162))) (q (q (w 0x117c39b41d98e66 0x117c5754201803a 0x14e40b484cf003a 0x12ac29b8da70507) (w 0x24fc14fc51f0a42 0x292443d87731296 0x1b844388a0d10e6 0x76449e42cb8196)) (q (w 0x2bac2e3895283b3 0xe3e267894b127e 0x254a0ecc0cb03b1 0xe3c21b8745150e) (w 0x133c07a8101127e 0x21c450685370a72 0x32c16580fd0dc2 0xce40c68d80871f)))))) (q (q (q (q (q (w 0x395420983091202 0x1d144f8803d086e 0x165c2be8dbf091e 0x252c49f838f0a3a) (w 0x3d408088731492 0x283429b8539099e 0x331c49d86e110e2 0x3c407e88e30746)) (q (w 0xe3e06581d90596 0x1cbc4a885bb16a9 0x1b7c39d88370ba2 0x2404267893f0a32) (w 0x2ac46aa89528827 0x17dc3268d230d7a 0x10bc01e843b1292 0x104c2e789528f07))) (q (q (w 0x14cc20789430f06 0x14e407a810102be 0x1b844388a0d0a6e 0x76407883a3198e) (w 0x32c16580fd11c6 0x292209c38f090e 0x17b411285790a0a 0xfbc66f8edb0bd6)) (q (w 0x165c2ce81c912a2 0xe3c25284130a3a 0x57c29985190dbe 0x171407888731492) (w 0x1b844388a0d0a6e 0x3f447181d90746 0x23fa065c0cb0596 0xa1c3e841d98e66)))) (q (q (q (w 0x1ccc4b642cb8726 0x104e0818957071f 0xa0a3c1ca2f07dd 0xa0e1ff8a0d12ca) (w 0x19cc338830f0ea1 0x14e40b4829f0402 0x369c48b8a0d0506 0x147c29084ab07fe)) (q (w 0x21cc524887b0ee6 0x371c06586e110e2 0x1f463a183148507 0x104a3e9ca2f0e2d) (w 0x292209c2830196 0x15e42788505001a 0x17ac15b868d0dfa 0xeac38d85ed0392))) (q (q (w 0x22c614685bb07de 0x22c44b3cc5f12d5 0x14cc2e280f11602 0x1b7c0af8dc70a32) (w 0x32c14181030826 0x40403081688507 0x371c2e28d148827 0x147c2cb85330a32)) (q (w 0x292414189390206 0x57c06586e110e6 0x140c23c40cb8dbe 0x2372543c65313e3) (w 0x47454c4b278e66 0x1e143cc823a969b 0x28725aac5f50946 0x3d3c2514c5f8d7a))))) (q (q (q (q (w 0x99230dc2650c36 0x10d41188737004a 0x10c47614c918402 0x31ac4c14cb98822) (w 0x348e1fd83a51752 0xd3c4ff86bd14fd 0x36064b68985062e 0x47449183a31b55)) (q (w 0x36ae4b6828d11fe 0x2a3a705c73313ed 0x3d2c19983f50dfe 0x25ba73dc3a514fe) (w 0x3b1e4cc88e9169a 0x231a76dc35b0ea1 0xa3461d4ec79d8e 0x3c9612786369877))) (q (q (w 0xd341e883d50525 0x30ec5fd4f41851a 0x3b0a7a2cb030442 0x3d26083859b0b3e) (w 0x9a2673c01919cd 0x1d427a7c0190042 0x123a7a9c6730ce2 0x1ccc61f4f55881e)) (q (w 0xb8617087a6987f 0xcba7abc72f13e5 0x9a27acc20d0702 0x1a04357429b8536) (w 0x3b9437a87509eb7 0x1bd607c840f1972 0x11e27a8c0231ea1 0x15cc2818f5d8cb6)))) (q (q (q (w 0x3b5435e8f409ebf 0xea44738681143a 0xaf27b0ca6f0756 0x1ba7b1c45f086a) (w 0xa8c13480cd819a 0xc9c151c9ad0532 0xf1c3d380af041a 0x129c3fd8f0f0796)) (q (w 0x1fbc37a8415090a 0x42c39e87591c86 0xc2c7a989ad01f2 0xc2c1068a188deb) (w 0x3d9634786088eb3 0x255a7b3c7450945 0x10c420a4ec79d8e 0x20bc41987a50fd6))) (q (q (w 0x3c1a3f5c4ab0b46 0x17d2417c431086a 0x105457587e70872 0x1fac3858751105e) (w 0x1ed437d4f078956 0x25ba37dc431105e 0x5e27b4c8e70756 0x202a7b5c8dd14b6)) (q (w 0xb827b6c59d0b32 0x16ec47742e185ca 0x1a0432d860a85cb 0x3dc62dd88e69edf) (w 0x3dce4638f5f1315 0x3d4621a845f1ea1 0x36ae2cb8dab11b9 0xdfe379837f0e1d)))))))))) (q (q (q (q (q (w 0x262c4c88a59150d 0x12146134f75918e 0x26b40668266984f 0x32e41018b52819b) (w 0x3d4c28f85210956 0x11ba5a9c4350616 0x1e9a7bbcadb04b2 0x1cda7bcc2630456)) (q (w 0x3dee28f85210956 0x27727bec2310685 0x210a4eec485184e 0x3e062bf8f7f86b6) (w 0x3e0e085820f14d1 0xe041bb8cf51ef1 0x2b6a1bbc30b064e 0xd7c7bb438184b2))) (q (q (w 0x15fc2d188430952 0x15fe08488350a36 0x8ac56d82bf04cd 0x103c24786f9004e) (w 0x8342bf851d08be 0x9a22bfc4310616 0xe4c28e829908be 0x15fc193835b1f02)) (q (w 0x147214cc1090616 0x3db4378857f9eaa 0x3d4c77287510532 0xa6621887cf0616) (w 0x10c63a2883513b9 0xca20d6c1ad07d9 0x32e418786fb1db6 0x3dbc4c546f1905e)))) (q (q (q (w 0x23fc57989848df3 0x13b433d46fb851a 0x3aa42f688b71392 0x10dc378467b9b96) (w 0x3cb463c46f19392 0x1f3e3408a6f06ea 0x14842cb840d13fe 0x292443d874f0a3e)) (q (w 0x23da4eec6e110e6 0x10dc65c4f2d8b76 0x3d5629c8cb9881e 0x15cc6d14f6f81f2) (w 0x3dbe2e48f6e9eef 0x1c5c27a86fd1969 0x1a042dd8e6b0bda 0x4244ff8f7991fe))) (q (q (w 0x27766e385c513ba 0x3ca27c0c5bb1d51 0x89a794c5390082 0xecc37e84f5001a) (w 0x29bc63c8a1d0bda 0x3ddc17288ef0d02 0x16ec67542e5851a 0x103c17288bb119a)) (q (w 0x2772172c40d094a 0x1bc433d49dd8e66 0x1f3c4f988db1eee 0x165c255840d135a) (w 0x171428f85211b4e 0x33ae37d899a8de3 0x79a378c6f10212 0x50428484f5017e))))) (q (q (q (w 0x260c48d85ed07ae 0x10343e7899911b6 0x2fe28f85210b2e 0x37ae4838deb11bd) (w 0x3da465881411ec1 0x29bc27e84f50dfa 0x22ea7b0c5ed143a 0x37ac7b088c71162)) (q (w 0x3cb47aa8aea9bd7 0x26b429985191bd6 0x3e4085810901e2 0x37ac2cb851d05ca) (w 0x3c419185330a32 0x2bcc47e410b8212 0x42408589991306 0x173c2e385cb017e))) (q (w 0xa3450685c50de2 0x371c06586df13ba 0x21cc524887b0e9e 0x1b8443c880310e2) (w 0x17f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(19,421967748591690496340042742049644885458948),(55,178283313818643190094904737796),(83,1067465272343003277),(85,47522051017481406482645614444041871364),(86,8597155632980245651604),(95,3407751859117066763501077770182697),(101,6198651001501764984857),(102,1814678264449886429628391664237996152915349817181549412356),(110,1950086128187113491),(112,1491011),(117,972894631594926228),(135,207993875794555023565875363844),(141,761194658957279365),(153,954862087519273109),(155,1071984270166769830),(173,963857191877664901),(176,9076798002144061571207),(189,954875284611965093),(192,136905708183705),(194,136904633532440),(195,2150128559605231334346751075393563),(201,74357719601440902302261449),(207,1130525566757953671),(208,139103120851101),(210,549711270947250233615007760526),(211,139102718107836),(214,792301272474824569175759085589),(221,1139538264241610925),(222,70126220906302428560302276),(233,14765719633),(236,85770027671580),(256,22972210321121080456060934),(257,27112816739),(258,14899937425),(259,139101979811997),(260,139103791849648),(264,1315075283132653572),(265,1315079681447600132),(271,99517413433477),(281,2150190453584585897409895756611588),(284,10847144907794660253702),(285,402943177485957363023024755741180993519620),(292,855784546259615879),(321,50779349004302458756079641),(323,1806001728584532012),(326,235),(328,990910679572783237),(332,6268898577897951655516036869756361979181208959086577051111385369183301956684914769924),(333,89464532510089730620424200),(335,6937425968304303818204461253468180),(337,1814678264449886429630551740868213905272207024698354089988),(338,128452353101016640017170444),(341,9335106464568734785710),(350,6004321182859828938078344638955526),(352,886458763716739078921877053478),(357,307041168638452088749129302044),(368,14610298719827592028177),(372,11216408561937858002960),(381,1053948428160475281),(383,936843839980814476),(394,14905230450026009223186),(400,122060287893649),(420,104465886920854),(424,1107989974220185750),(430,10404369016175280226331),(433,124826092160020613624643610),(439,15680200877151237996552),(440,9076770979996205965462),(443,549962107977742960760864975076935606804516),(444,703169589535524665697258078220),(447,14020088505352482938909),(448,93694038664126020339408905),(455,98964167204916),(459,1053948428361777309),(495,74357571847317936231596180),(503,139104060186781),(510,80273342496835),(513,26374619235),(514,108311694327940),(515,109411205955716),(516,116008275722372),(517,124804368744580),(521,1261054627659587589),(522,1459208065542299652),(523,1459212463857246212),(524,972894631594926281),(534,954875284611965060),(536,56494705050123463025624804764078358532),(542,12027736546106405347334),(543,12027736550504854511622),(551,1878068121399910453),(553,963883583378350214),(554,1035941177416278150),(555,1035945575462789254),(556,1035945575865442438),(558,732948758678933967724783665156),(569,63170211412009605826904072),(583,15053020595190753755202),(585,112709740839044),(587,8707908162161353261224),(588,113809252466820),(590,972894627769270419),(591,120406322233476),(592,76170517971993845298725020),(593,27381252195),(620,14765719759),(650,9224480046622621188243),(651,981902380739747986),(675,999917878962077846),(678,118211393167510),(682,118210990170247),(687,16711868617),(689,16711868569),(693,26643054691),(703,8276064949556524417625346558992450),(713,118211795869897),(735,139102516584605),(762,26106183779),(766,20737630312),(781,6003850764132599520923026511167494),(787,1076488417469587590),(788,1062976519612530855),(789,118758464233607),(794,99517144965267),(796,1053962173599252617),(808,136905708331224),(815,1139547607808778304),(818,16711876809),(821,136903694819497),(826,972888033719558297),(827,3991977687542609296293890848450006720660520964),(828,130857722839185),(829,6653254338881047975836518667829289),(831,200118431744044),(844,1648386740299874350),(848,131407076245678),(858,7748766872050519959116362566647870),(861,235303676428338),(884,136903694672041),(890,11402729789550080222226711582581381564450923675943777818674313500219842566),(892,9334935312388120444992),(893,106111328239644),(897,138555311210687),(910,8634058124478226407589),(923,22972247214609227875139588),(924,1751936540138848260),(925,1769950938648330244),(926,1787965337157812228),(927,106115489980583),(928,1878028534149185555),(929,1823994134176776196),(930,1842008532686258180),(931,7748447747163028619411),(932,279253417023799316),(933,3800452665382795665449),(934,3383607),(935,3547445),(936,227057339220018),(937,188023401275399),(940,3456788386828252150479121295447848218536230916),(941,3547409),(942,1932071729677631507),(943,1751958533056086060),(944,7121258445356757598236),(946,3252501),(947,869298644079050780),(948,3318037),(952,3514649),(953,3547417),(955,3350811),(956,3416349),(957,3547421),(958,3514655),(959,3547423),(961,9334921794991699230772),(963,3219749),(964,3252517),(965,1139531664151527452),(967,3350821),(968,3186983),(970,3252519),(972,3350823),(975,3481897),(976,1261054628464893960),(977,3547433),(978,14352044320389790793794),(979,1783483730447679532),(980,14499618272979467206722),(981,1819512527466643500),(982,1842030525603495980),(983,14794766178158820032578),(984,32038895664264827462058000),(986,14942340130748496445506),(987,815235655193903188),(989,2531609),(991,869299194304995473),(992,2548009),(996,3547447),(997,120960709206217),(999,11364333881070241357844),(1000,163425616602537183589726994436),(1001,9335178522162235408436),(1002,3350845),(1003,311992928795602618697247981598),(1004,3350847),(1005,16980312269),(1007,11400380605617169367072),(1009,3547457),(1010,3187015),(1012,3252549),(1013,20605184100368234455149270467235512324),(1014,3318085),(1016,117111478493331),(1018,3252551),(1019,3285319),(1020,3318087),(1021,252563344724350999821138575364),(1023,954875284611965065),(1024,3481929),(1025,3514697),(1027,80273342496875),(1028,8634116662475879710870),(1029,14610298737421724516418),(1030,229256362475570),(1031,16712007895),(1032,14757962780698666025018),(1036,1139538264241840324),(1037,12581242475300793319484),(1039,3514709),(1041,3800443658184346378260),(1043,4686022494356213784638),(1045,31435871731111197359398950),(1047,262473212563341868572330221634),(1054,756685010740740136),(1056,900800198816596040),(1057,15053110685878018850874),(1058,954843394345042004),(1059,864771401797632064),(1060,1134987379439861884),(1061,80273342496894),(1062,3383655),(1064,3481959),(1065,9076770979996205637767),(1066,544992733207871526),(1070,2990405),(1071,1652857348336697348),(1072,963850593599782998),(1074,819735405523927094),(1075,12654934865557425012774),(1076,1035908187637710950),(1077,684627416702812184),(1078,810728206269186100),(1079,657604719426961424),(1082,900803498021822473),(1086,127007083143303),(1087,51177427936563469212387987541813526534),(1088,972894631460675720),(1089,14295834760),(1090,1117012568181407864),(1091,3416445),(1092,13490135173),(1093,8191210155471250104470),(1095,3383679),(1096,887309742174822532),(1097,936845489248239625),(1103,756683907134595081),(1107,16980082875),(1108,9150409303414520447096),(1112,5132063715086637315819705837224084),(1113,32039854998555396720312336),(1119,1040449724912705683),(1124,1053960523794817159),(1125,1396151622304153631),(1131,959367336615452819),(1136,1139529467276435661),(1141,9335115471769868869828),(1142,8560329705973257527462),(1148,63475357754257671850197139),(1156,972894631259308180),(1157,711649014467035166),(1163,1261030437329993735),(1167,968374537145360519),(1168,127005338443912),(1169,8117436686676624883865),(1170,1108012515215138985),(1171,8560329705973257527465),(1172,16980336853),(1173,120960709157065),(1174,66498890031610683836121220),(1175,74960817064825511073480744),(1176,76473266007797407371567261),(1177,9076770979995400183955),(1178,923346238124040346),(1179,16980025501),(1184,188570405363762),(1190,122060086575261),(1197,76472675594872015193186460),(1203,138550545686580),(1208,1035937876733272169),(1209,1396185707164639263),(1215,6612798422729536300421297610293289),(1220,4464580473187864035348),(1226,4464580486932766040089),(1231,117110136447123),(1232,136905708208297),(1233,544992735221284884),(1234,990910129817165977),(1235,4464580475935166504980),(1236,972894630990479507),(1237,8486403092793753395252),(1238,67),(1239,122407650373614628820762655),(1241,1116972980930379896),(1243,815249400431542405),(1245,824258248953725061),(1250,99135754491495030840434713),(1256,188022864404559),(1267,17613609726801645310645872814238875652),(1272,1044953874296258756),(1274,972894627769155717),(1276,67797524066767954539052582949081333764),(1280,1121514518809403542),(1281,779213455781740692),(1282,74357571806784438597238932),(1283,3468379737510031597576),(1284,11363577188362450542617),(1285,1535760461839351828),(1286,3383639),(1287,12654934849062871531528),(1288,2547993),(1289,154485544902706),(1290,2287643992258695602196),(1291,3136225745947647541273),(1292,3456788386828252150479121184780894575161032708),(1293,1071984270166614182),(1294,16980590812),(1295,16980345051),(1296,66498963570875804693971084),(1297,2810137),(1298,1004414879169675294),(1299,170428463505461),(1300,6936791010669057171596),(1301,7969952822025367494789),(1302,11363464594523139842073),(1303,130304208502836),(1304,139104798736604),(1305,1053948428495978655),(1306,119307280253000),(1307,119305065267224),(1308,990909030104211609),(1309,136904835055688),(1310,136903694205000),(1311,122060556402889),(1312,188571948974100),(1313,3468379745758919294996),(1314,2548021),(1315,1860210954664198194),(1316,3416405),(1317,1049444274347180072),(1318,1049422284114690072),(1319,1062973770363863209),(1320,74357498236005668642955430),(1321,1337598229742911508),(1322,1535760461839237140),(1323,12953452607),(1324,977386682523910208),(1325,119307280302152),(1326,11363757329598631878676),(1327,2629943),(1328,135802303979668),(1329,1053948428160475305),(1330,12953551017),(1331,14765719753),(1332,1387138925356941332),(1333,136905774579798),(1334,9150274193224595308596),(1335,16980345020),(1336,689132665060360244),(1337,262470492037476332793191841836),(1338,2040023),(1339,76473782525558394936655892),(1340,16711876791),(1341,103366241001619),(1342,117110606307475),(1343,1139548159443738805),(1344,3088693),(1345,120960709206164),(1346,869295344739147911),(1347,1040450274668888260),(1348,16711868629),(1349,9335025395928627650708),(1350,1139532214645030940),(1351,1053947328648847525),(1352,3416373),(1353,16980222140),(1354,139101979771037),(1355,139101979844796),(1356,1139511323186667668),(1357,855784546259771542),(1358,16980123805),(1359,16912425025),(1360,127558852575396),(1361,16711876777),(1362,972895730300870806),(1363,139104194724048),(1364,7969961814377993781383),(1365,1139532766012637389),(1366,139104194724016),(1367,860291444891771038),(1368,139104999612573),(1369,131407076188334),(1370,1053961074020769989),(1371,12953567401),(1372,1139538263033618601),(1373,139104798605500),(1374,968358042658701342),(1375,968374537145335958),(1376,689133764974985270),(1377,905329639316308104),(1378,139101174366365),(1379,972894631594893460),(1380,11437553318590417354790),(1381,12102005421855090458632),(1382,972870438781919365),(1383,1044959372659728548),(1384,9076816018191838306482),(1385,12544848947193070714965),(1386,1139539361270243502),(1387,1387141674270367780),(1388,99517748903997),(1389,1396149973036736550),(1390,103366241173677),(1391,1139539361270186141),(1392,122060556402895),(1393,9224412492627606724791),(1394,3514711),(1395,20871569478),(1396,391851652166090760),(1397,262470492037476336092465086468),(1398,959382732328190084),(1399,127558517030949),(1400,16712007911),(1401,128655813959837),(1402,127558517104836),(1403,106115624206397),(1404,170980367065158),(1405,188569935560742),(1406,130857454403693),(1407,1053948427489239197),(1408,810733700538114069),(1409,103366375415972),(1410,15975348768584749072392),(1411,8634116660276118233255),(1412,11363577185613537116185),(1413,103366375415981),(1414,886458763938104537795170590758),(1415,99135754459968184181399577),(1416,1053948428361834670),(1417,1053946228801650845),(1418,75566055071195379098968221),(1419,139103792021668),(1420,7379400237759766667285),(1421,103366375415941),(1422,99517749108884),(1423,11363577184513824161817),(1424,38386530966984125631946777),(1425,180871810457608),(1426,31435207585274149434720264),(1427,83571004416024),(1428,1139538264241578148),(1429,2793753),(1430,1396185707164516383),(1431,2810165),(1432,391851652635893780),(1433,391851654179602470),(1434,187468880224276),(1435,414377897109954580),(1436,154487558414356),(1437,1121524414615560345),(1438,1071984270166646959),(1439,9224227824150620070042),(1440,1396151622304055327),(1441,1265540635704983572),(1442,170427993727014),(1443,1044959372659425413),(1444,7674638263315883761806),(1445,1107989974219931699),(1446,1139511323186667673),(1447,3800421132485601165320),(1448,120960574963913),(1449,37729516226932510853123253246883593083045332271110),(1450,49183545467210357991900559577781944324),(1451,8117553784115361456276),(1452,3800421132486674948116),(1453,1950092727203282982),(1454,12101681162682389569606),(1455,8191327264458348617881),(1456,1108009767241474203),(1457,84122707066889),(1458,113260906021007),(1459,110512261243028),(1460,3210048754887929774118),(1461,76169411045732989051043988),(1462,99517748904069),(1463,279256165937225748),(1464,16712007881),(1465,139102986444981),(1466,8191196642473344655502),(1467,38386604821515515600355359),(1468,130857454641328),(1469,113260906135695),(1470,89464347903039054343880729),(1471,2040009),(1472,2040054),(1473,2039991),(1474,12618144960200697258015),(1475,1053948428428943505),(1476,6715317451105014849557),(1477,1531292598487195668),(1478,1531292598487195673),(1479,139100369068205),(1480,12953567407),(1481,16712122581),(1482,2040039),(1483,105565935476894),(1484,136904701427878),(1485,9076770979996205965510),(1486,1108005919353659590),(1487,136902083395648),(1488,9150553435095270719608),(1489,1116958684661604383),(1490,423388948346871828),(1491,900799093062967305),(1492,869298644079460476),(1493,465521675651793341274494484620),(1494,12953493677),(1495,3394583733124747919368),(1496,1107994922022486151),(1497,314470321470415540720478142508),(1498,1044953874296242312),(1499,16712122569),(1500,169880721203220),(1501,8486452634044358377606),(1502,307041169708493860410606764060),(1503,972877037260972165),(1504,2040024),(1505,2039961),(1506,1053948427959140509),(1507,128655813959861),(1508,139102718107849),(1509,128655814000799),(1510,14899937487),(1511,118761685909663),(1512,14497276111),(1513,122060489293981),(1514,120411020517533),(1515,1135024764445753439),(1516,16711999704),(1517,118757524684933),(1518,106115624198311),(1519,1053948427824783505),(1520,128655813984433),(1521,128655814000823),(1522,83571273310232),(1523,15973556400),(1524,1134990677504892952),(1525,1053948428294742161),(1526,75564874335441879278280861),(1527,1108007568553975958),(1528,103366240837765),(1529,8117414171977157157012),(1530,8523251546600475107475),(1531,138548666638360),(1532,1035937873579024425),(1533,16980590780),(1534,118207768871048),(1535,1135023662853726292),(1536,963883583378350231),(1537,138550679904310),(1538,139101174407316),(1539,841874186793285181288087486549),(1540,9076843046387410083975),(1541,990910679237648543),(1542,972894630118334617),(1543,124807187701924),(1544,124806717800596),(1545,131404593086639),(1546,968391031027835033),(1547,139101174407337),(1548,986407080079966358),(1549,129756332302511),(1550,127008023036070),(1551,99135754491495030840434705),(1552,12952526909),(1553,9076622340863510519943),(1554,138004548583588),(1555,1567320846287626268),(1556,31132127499062362874519560),(1557,31435871731112846626840614),(1558,8191210148874180280465),(1559,1116998269227999352),(1560,15839338672),(1561,9298023808193663434908),(1562,136347831435329),(1563,1108016912255041711),(1564,1107986125795221654),(1565,9335183005420965167254),(1566,1040435979809628310),(1567,138551351042169),(1568,99517748945029),(1569,999899734335545494),(1570,855784546394038422),(1571,136899466543252),(1572,136352327770232),(1573,99135754595085519187116040),(1574,2398346975800010727444),(1575,1053948427489345695),(1576,954848893111279751),(1577,1121500773102297223),(1578,16711606425),(1579,1139529467276443796),(1580,139103925969079),(1581,14496292957),(1582,977380085454143540),(1583,16980566236),(1584,1139539361538744494),(1585,1135006070667681844),(1586,1531292598487392285),(1587,1135011022027219100),(1588,1108016365787996358),(1589,106115154436246),(1590,995412079304810661),(1591,7969952822021810364549),(1592,1112507869511753861),(1593,1540287703718486089),(1594,869295344537821334),(1595,13873086560494963662889),(1596,1139540462862368932),(1597,7896021713497137275014),(1598,1121500773102297238),(1599,16712007863),(1600,869294245831483545),(1601,6752319063033396625460),(1602,106115154444463),(1603,93698687811147172499873813),(1604,860283745827127432),(1605,103366241173637),(1606,229265019519026),(1607,229253879201812),(1608,3300651863962746538902743577775959869596254214),(1609,64079746868077093224218708),(1610,9261373529272213880982),(1611,7969898756286629200020),(1612,170428463505427),(1613,74961333785352945877303326),(1614,4464580466589988864008),(1615,12544200348019940556805),(1616,869299739899117598),(1617,1261054627055607827),(1618,229254349103124),(1619,10921215660898096906281),(1620,139102986404027),(1621,887303695062114436),(1622,108202698242201285109932073),(1623,22079529030),(1624,981897982156210240),(1625,1396146124410396679),(1626,119860593524862),(1627,186931808477204),(1628,2150158273491421285300415744196626),(1629,9150553421901131186296),(1630,1261048029985841169),(1631,8633945524590058242207),(1632,10921215642751927107592),(1633,188022326894599),(1634,1396185707433091110),(1635,103366375415956),(1636,1139542110049312935),(1637,886458763716739087169086742566),(1638,9298127387684947132540),(1639,170427993694255),(1640,9335174025162765533384),(1641,8191345244216067022933),(1642,3088665),(1643,544992731664162824),(1644,7121289985950399578142),(1645,96114251792847536963043358),(1646,1139516820879220900),(1647,9335043399330074755220),(1648,99135754491495030974652441),(1649,108312969494662),(1650,10330505466592283009044),(1651,10920940888539839766533),(1652,76170185763930494244798588),(1653,69273527959580),(1654,74356870862035935812698271),(1655,106114751381520),(1656,3136252770294190981140),(1657,70730204196258027646017668),(1658,14905446628855839596585),(1659,9076843046387410460847),(1660,981902380337037398),(1661,614085362838499057492575682680),(1662,972894630990749843),(1663,959372835784401053),(1664,89464348038150891455676424),(1665,9335183041156771053688),(1666,106115624304785),(1667,38385424085766964454301704),(1668,626472017450429907411179978940),(1669,106115489988671),(1670,9150566960191495544952),(1671,1117012568382709880),(1672,76473708657583836319948920),(1673,188023401275465),(1674,9150584980637855940760),(1675,9335178529859219923118),(1676,18858360919),(1677,2287643984012358393864),(1678,12953550993),(1679,936844939492442252),(1680,959376134184804486),(1681,7121258460751531573302),(1682,8560262142083443769477),(1683,7969952822025031950483),(1684,8191327264457543311495),(1685,8523395679932774531204),(1686,2941209),(1687,936844940431990924),(1688,8634035592734449189021),(1689,990909029500231833),(1690,421967749342159459622661963987299036446724),(1691,1000343805319901705229530447876),(1692,6004316231099708694555039738429444),(1693,936845489248256133),(1694,423386195876323348),(1695,62871669684270893469147278),(1696,122060287893705),(1697,118761148981407),(1698,927837191354376335),(1699,1035950524204638342),(1700,972888032578576517),(1701,1387141674270367764),(1702,4381525421418350378097667254435984),(1703,14899937373),(1704,16712007833),(1705,972895729294188692),(1706,1134999473597915176),(1707,609136020532996765652469596297),(1708,108202919607636519910301769),(1709,127557309145264),(1710,1139514621720789020),(1711,15975623494759893843988),(1712,74357129233564152391721113),(1713,131404995559591),(1714,972877035583185029),(1715,7785431306752970793092),(1716,1035950523265114246),(1717,609136020532996765652469596294),(1718,139102986346669),(1719,118757524668551),(1720,1044942877837525140),(1721,9113515823514512384134),(1722,135805256892580),(1723,990912328840544404),(1724,549707644132965457223742521478),(1725,127558516908205),(1726,6896831400154286245505173920751684),(1727,129757943226532),(1728,544751954081358368506525433908),(1729,117110136520837),(1730,968373436022988947),(1731,74357424264358147099312296),(1732,104465886789671),(1733,25300754502),(1734,16980582620),(1735,968358042658701438),(1736,99517748977797),(1737,120960574890132),(1738,89464347903039054343864345),(1739,2040021),(1740,139104060350652),(1741,129757942980784),(1742,100617462063261),(1743,67405731727066671241920652),(1744,954862087519248519),(1745,14899937481),(1746,14899929289),(1747,1531276106215890964),(1748,990910679572709523),(1749,7121010717135716188184),(1750,3088695),(1751,990910679573217413),(1752,8560081976655523029127),(1753,311992929939422357805041467422),(1754,887312492832915590),(1755,1261037034869596185),(1756,136904097628361),(1757,16712122473),(1758,1121489227089215624),(1759,8117436686676624883860),(1760,3394583732575260581908),(1761,16712122584),(1762,27649843304),(1763,66527433572439),(1764,1072132547803592818863674662937),(1765,14899970193),(1766,14765719757),(1767,1044941228167471268),(1768,103366241099924),(1769,1396185707835744306),(1770,972888032712794247),(1771,1860056473481789490),(1772,8560262141533687939208),(1773,206716306792489),(1774,4649007398022665568286),(1775,11363577188362316300317),(1776,170437120548914),(1777,7674768869354344947848),(1778,8523368657784919343254),(1779,1067452079008948356),(1780,995408780232728640),(1781,2821381864612648941406658212781343248725803032),(1782,462804790350056340991316879557594156417028),(1783,139101174309021),(1784,16711606441),(1785,824251650810216583),(1786,1062977069301235887),(1787,846776247090651289),(1788,170427993604115),(1789,869294245227503769),(1790,163423802254450952530827460612),(1791,9076798003793396162710),(1792,972894631594926276),(1793,8560239617486827618436),(1794,66527433515078),(1795,1315079681783144452),(1796,22885113960),(1797,8121049153),(1798,7932955736241568268438),(1799,1108001519562055830),(1800,1139529467276443844),(1801,1040432131183288470),(1802,959366238378950809),(1803,100617461989524),(1804,101552757571491347288137769),(1805,972888031773270166),(1806,110512261243030),(1807,127556839121065),(1808,810740302977540228),(1809,100617462030484),(1810,1261054628464951321),(1811,981901280825409620),(1812,972895729159970963),(1813,103366643851433),(1814,117108257226888),(1815,6494042136800291520647),(1816,1040435979809603750),(1817,589329584920792349826102902918),(1818,2576128490155799620174094440783916),(1819,887308094182588581),(1820,71335183664430754255143077),(1821,8707908162161957306536),(1822,105561573007481),(1823,972870438513442949),(1824,127006882062505),(1825,15089819494550180372486),(1826,981897982155882520),(1827,1053962173599522951),(1828,27716730967),(1829,579423041885830131666939723924),(1830,9335178529861501706414),(1831,1261037034802487321),(1832,792726454291046533),(1833,129757942775889),(1834,1697904891965882375),(1835,1139538264241643693),(1836,20871626839),(1837,423386197889835061),(1838,118211795820692),(1839,18858582120),(1840,544992731664162836),(1841,16712122537),(1842,16980287676),(1843,981897982155816976),(1844,74356907868128918665355417),(1845,14899847325),(1846,959366238378991749),(1847,139102651064516),(1848,139104999710901),(1849,999917878961578119),(1850,139104999669917),(1851,1040451924943102153),(1852,824258248953766021),(1853,9335106464569070362802),(1854,1697874653382606856),(1855,869295345141883030),(1856,96766755192968),(1857,544992735691186196),(1858,1067469673342738564),(1859,27918000198),(1860,16980566204),(1861,1062977070844739758),(1862,20871848040),(1863,2576128491667288936085707345477676),(1864,1107989974488637606),(1865,106115422920873),(1866,10330307299411780313096),(1867,40878466961410820634091620507504132230),(1868,16711852215),(1869,117112082866324),(1870,16712007893),(1871,14295834781),(1872,16711491737),(1873,1053962173599064197),(1874,1130524467044843668),(1875,14765695177),(1876,14765596825),(1877,16980344893),(1878,1022438075987951764),(1879,1261043631872221192),(1880,252559716987521837668862312452),(1881,9076870067985174569126),(1882,130857387352233),(1883,71335183682455599869984942),(1884,76473819410093227157823638),(1885,1071984268623061157),(1886,136904767946806),(1887,136905774579814),(1888,1139541563179376841),(1889,262470492037476332790507159556),(1890,1053948427489362077),(1891,58033014422292546810249240),(1892,13909340484717529980966),(1893,74961592161385315866706065),(1894,999917878961954963),(1895,139102181204144),(1896,139103791816880),(1897,70125113921483229197443096),(1898,139104060407987),(1899,954848886466486293),(1900,120960709165209),(1901,1860040526267899954),(1902,589330189420618157237992784041),(1903,968389931113570457),(1904,549710667369995835210221011076),(1905,1540300897388191817),(1906,245138425051357206955090681877),(1907,3468379734761185419284),(1908,8560329705974398263431),(1909,11363577191111095369757),(1910,17614096571487847391846150224063021060),(1911,1022421581635739802),(1912,188025011888159),(1913,207264116547604),(1914,238045945298952),(1915,1139529467410686085),(1916,15089756444154457636868),(1917,8707908162163501007048),(1918,1072180899449401205105204060198),(1919,855784545655709849),(1920,963883583378350217),(1921,9076870068535266394247),(1922,2150187984958800258232302042628102),(1923,4605248178674249239922637781882630835164905476),(1924,9076766458802244731033),(1925,36573843430014714292641833),(1926,118757524660360),(1927,11437445230550093045801),(1928,1396172513494884393),(1929,1261024939771830280),(1930,89464348038150891925479432),(1931,117108257128581),(1932,1391641423996231705),(1933,954875284611965077),(1934,36573843430019112808931369),(1935,16712122521),(1936,28412966809700321191993352),(1937,135802303979684),(1938,74357498236005667501957255),(1939,38085258972469627871150124),(1940,103374078517964623246032903),(1941,227056064061513),(1943,1878047778421514265),(1944,8523395679932774604953),(1945,1035941177416278159),(1946,106115154444447),(1947,810742502202318997),(1948,1387212592636117012),(1949,99515735515187),(1950,8117540287059636330629),(1951,572023680109568031),(1952,9076667379610442629270),(1953,99514259046428),(1954,1139514072100151446),(1955,138551350992960),(1956,2150165700526935801809428260470790),(1957,139101174407344),(1958,76169447826614099730939934),(1959,10920940892388331790341),(1960,27038940047802421913341589439154512993368414502918),(1961,27716837426),(1962,6936846554941240843252325578981394),(1963,138546988916843),(1964,11363487112520941248532),(1965,139104194527408),(1966,972891882211819716),(1967,110514207752345),(1969,402943173672822258811090086770538495377414),(1970,1139534963693428900),(1971,3763581683684949934084),(1972,9334903781686459678748),(1973,675621316422336536),(1974,119688268305299409180672066),(1975,465523892145832307759323987083322233970709),(1976,1139532213973860380),(1977,7305793464273895686168),(1978,59849060059348246672703512),(1979,14899814553),(1980,139103120113692),(1981,841824919044353792987273150468),(1982,1396172513025081385),(1983,15053110685878018850877),(1984,139101711081625),(1985,11363577185613537157125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b2085c0311c41 0xe1c19742e580be 0xc3c3a246f1841a 0x38863f5853893bb) (w 0x1d4426986250405 0x20445a9848f0456 0x3dec3a28759004e 0x6c43ae80070e86)) (q (w 0x21343e4887906f6 0x39544388f531f06 0x12ac18583291b4e 0x21cc524851f0a42) (w 0x21ec3a78a69041a 0x14846d38e210dc2 0x28344398a490a3e 0x3d4c43d874f1f06))) (q (q (w 0xdee370830b10e2 0x10c41de838108d9 0x174442184cf099a 0x1d443998583107e) (w 0x232c1bb8f7d0946 0x21cc52487a30f92 0x21c47a988791006 0x1cf43a18e430212)) (q (w 0xc2c72a837b01f2 0x21ec3a78f83135a 0x8c43fd43778dc2 0x14e41dec3430703) (w 0x3e418585cd1ede 0x189416286989023 0x3b9410182311e1e 0x121c2c189f90ea2)))) (q (q (q (w 0xc2c7a9884d0912 0xd7c42142c590c6 0x2b6c31284a30ea2 0x1d421afc30b109a) (w 0x96425183271efe 0x10c4236835f0462 0x174426784cd09a6 0x424162883f0616)) (q (w 0x204407c87431c86 0xd7e506830b1ea6 0x28641e386f706c5 0xc96185820d064a) (w 0x8c4787872b0c49 0x9fc05782a286c7 0x128c3a8835b0726 0x129c192832706c6))) (q (q (w 0x172c0c4848f081e 0x7fc1af86f50b8e 0x3d4c4268a0d1022 0x1e0472181090616) (w 0x1c3ba87390f9a 0x26b407c873b0eae 0xd0c14c8380800f 0x390c1858a0d0a72)) (q (w 0x291a057c0f90e7a 0xd0c1a082310e52 0x147461380af0313 0x1e8c3e48377000e) (w 0x200c4398a490eb6 0x20d4084887110f2 0x3e0c6e3837b1c86 0xc2c72a887b0e9e))))) (q (q (q (q (w 0x32c4d680bf0dc2 0x1cbc39a8cea800f 0x1b844398a4918ca 0x274424740af800e) (w 0x11aa05fc9ad1c86 0x14e213fc43700be 0x14846d383291e0e 0x29246328a0d0a3e)) (q (w 0x21ec3a78f8310e6 0x1b8418588711ea6 0xa8e11886248533 0x8ac56d82bf0199) (w 0xc2c1068091004e 0x9e4d687390eaa 0x1bcc013870b064d 0x7fc15184a30ea2))) (q (q (w 0x134c2e684650e6a 0x3db426784cd09aa 0x1e8c3e4851b0b3a 0x21e4401884d0eb6) (w 0x3d4c4398a4918ca 0x1e0439e8e4310e2 0x395414c80f90e72 0x1d3c7c189ad0616)) (q (w 0xb12013c6e110f6 0x3e43a18a490f92 0x1cbc43d874f1f06 0xc2c72a82991c86) (w 0x246370887310e2 0x2444e8883f0ba1 0x1cbc013851d1022 0x32c4d682991c86)))) (q (q (q (w 0x1c50687c91b8e 0x1d3c7c188731492 0x39544388f5310f6 0x1e05786e10616) (w 0x14e4689845f0475 0x3602048c415004f 0x2be4cd88dd1582 0x10bc6918f5f1355)) (q (w 0x4ec7a58848819b 0x25520ffcc83028a 0x3340ff89831e96 0x1b7c2178f731a2a) (w 0x183413482dd0a66 0x26b43da8797057a 0x168c0da83eb0a72 0x20cc2cb8a0d0b8a))) (q (q (w 0xd644d682690f5e 0x7400f831506c2 0x5c00180250822 0x1e343cb87e70122) (w 0x26b428c87b50f4a 0x21ec3bd87a3141a 0x1484255840d1b4e 0x1b844398a490a3e)) (q (w 0x34da048ca0d13a2 0x133417240cd8f1a 0x1fb43da8415099e 0x140008f29019a) (w 0x14846d384ab0122 0x1e8c52488030a3e 0x1b8443d887310f2 0x371c0658a0d135a)))))) (q (q (q (q (q (w 0x50448a4091800e 0xebc38b85cf1876 0x6d6537868113ee 0x21cc524851f0b2e) (w 0x1b8446a89f312fa 0x1c6e380cb12ca 0x7fc0488dc483ff 0x7fe0c1875c8123)) (q (w 0xb8c67a818706f1 0xaf41328269045a 0x1d14012801d003e 0x20dc2e881ef03fe) (w 0x1ea42478bbd0f2e 0x261200fc4ab0f6a 0x8b66b68a1d1876 0x7e4d689d1003d))) (q (q (w 0x31e41058f630a71 0x7a11dc40d0d02 0x1dec3d188790e66 0x21c47a98a0d10f6) (w 0x14846e38da70122 0x1b844398a490a3e 0xa6621b8538803f 0xafe00089d115d6)) (q (w 0x741328229015d 0x7fc3a28017004a 0xd32057c9ad0ba2 0xf5c0a08ed50d7a) (w 0x28bc48189570e2e 0x2baa162c8c312aa 0xafc3da87970476 0x21c45068f530956)))) (q (q (q (w 0x369c28f8597135a 0x1e8c4398a490a42 0x29fa11dc6e110f6 0x3dcc16287510dda) (w 0x7429c842f0c36 0x103411d80250822 0x1ea441b80af0b9e 0x12ac15f848f177a)) (q (w 0x26b44388a0d1ea6 0x14846d3851f0b2e 0x21ec3d188731492 0x35ca11dc6e110f2) (w 0x3d341a882c5809e 0x26641eb814103ce 0x25ac46d89831236 0x20dc05785cf0476))) (q (q (w 0x17143d4848f177a 0x12ac15f801f0b2e 0x29242908da70a3e 0x2447a9887910e6) (w 0x21ec3d18871141a 0x26b46e380070dc2 0x21c450689d10196 0x25fa00fcdc70dc2)) (q (w 0x9fc70385390876 0x3dc0838f491e52 0x1ea45de878d0fe6 0x25f2048c51b0f6a) (w 0x167c04888d5036a 0x15f42cb89ad1e86 0x21c450687a30b9a 0x21ec4b688791006))))) (q (q (q (q (w 0x50411640918dc2 0x24446e8985123a 0x3b0a048c59712da 0x2be2e485cd057e) (w 0x6d64e58a5b147d 0x9e3c68797004d 0x8c4d782bf15d6 0x14e2116c5c90b9a)) (q (w 0x3ca411dc9ad1ea2 0x385c7bb820b1396 0x3dc07888dd130a 0x5d2172c96d1e86) (w 0x24740a08e17194e 0x147218ac8dd130a 0x1e8c2e2809105ca 0x28344398a4910f6))) (q (q (w 0x2464ff86e110e2 0x103c15f87b5004d 0x2bac013c9ad0046 0x3ca2172c023135a) (w 0x1f44192ce170416 0x26b41428f5301b6 0x180a142ca0d01e2 0x3dc7a4435b8d8a)) (q (w 0xd86399809086bf 0x9c0a08c5d02f1 0x230c4b289551206 0x29640bc437781e2) (w 0x264c48380270282 0xddc602896f118e 0x13745b2437781e2 0xd240f383f9019e)))) (q (q (q (w 0xf5c0a081750bda 0x230c4aa890312ae 0x264c192835e819f 0x33c6028ec712de) (w 0xd841bb851d0b2e 0x1e8c07885c5135a 0x28344398a4910f6 0x171c2e786e110e2)) (q (w 0x27aa067c0910b96 0x272436d80271896 0x5e402c8573140a 0x260c48d814102ea) (w 0x33c4f9896b11b6 0x2442e785c70b96 0x21e43d18a0d1006 0x3c4370887b10e2))) (q (q (w 0x1c6e380cb051a 0xc4c0ff401f803e 0x1ca43a84027815e 0x14e41a0882f0123) (w 0x172c24787450626 0x15cc4ae841112da 0x230c4b282bf0bd6 0x21ec3e485c5135a)) (q (w 0x165c6d38871141a 0x292428f85210956 0x10f2067c6e110e6 0x1fcc00184111922) (w 0xafc5de87a9004e 0x173c2e6853913ee 0x21c4506887b0f46 0x14842558da710f2))))))) (q (q (q (q (q (q (w 0x1b844398a490a3e 0x7fe3248602804f 0xc964f685f70d02 0xd8626784d30546) (w 0x213439983779bba 0x32621bcc40d10e2 0x14e2048c3130122 0x1d14208837b887a)) (q (w 0x172c50682030122 0x9400e82648703 0xe021c9cdf90e8a 0x123c3f983930462) (w 0xafc1c0c7b50f52 0xfae2e58a0d135a 0x3d4c4c983091cf5 0x33c1bc837707d6))) (q (q (w 0x213443d87a30f92 0x10342cb8da710e2 0x292428f85210956 0x26b401386e110e6) (w 0x133c33d40cf851a 0x21e440185c51b66 0x172c1c0437793e6 0x27cc46d82bf06ee)) (q (w 0x165c2558027019e 0x26b428f85211b4e 0x292443d87a30f92 0x1b844388a0d10e6) (w 0x8c65c87fa804f 0xdde00c846e819f 0x33c28e835f1e85 0x8bc118896d13ee)))) (q (q (q (w 0x26b41df8b411932 0x21cc524887b0f92 0x1b844388a0d0a72 0x25b4602899a86f3) (w 0x9c07883790703 0x2f5c2e485cd0b9e 0x11721bcc5330396 0x10c611783eb8082)) (q (w 0x1cec11783eb0a71 0x1c1c743eb8f0e 0x1f94118843c8913 0x1e3c3f384310726) (w 0x121c24689f9082a 0x134c689832489a7 0x21ec3d187c9135a 0x21c450688731492))) (q (q (w 0x14e4011840d0dc2 0x21c450680071b8e 0x103c21e43258dc2 0x3d4c1188db309ab) (w 0x1406d8df90a72 0x20dc41d83eb0fee 0x371c4d683250ba2 0x21ec3d187c9000e)) (q (w 0x8c3708871141a 0x21c4426840d06c2 0x7c1bc80270dc2 0xc960658dc7000e) (w 0x133c6ee859f1e85 0x292428e85390afa 0x21c4506837910e6 0x1c00f83250dc2))))) (q (q (q (q (w 0x27fc24480cb1b8e 0x3c41c043258e66 0x7fe2fb81fe86c3 0xa4a244c963145e) (w 0xa3455a4293851a 0x186e1468a328b47 0x281233dc28d1011 0xa3457f46ed851a)) (q (w 0x1c2e1468ade8deb 0x2c42394c28d1625 0xa341cb473b851a 0x1d561468bc4872f) (w 0x2f1a3abc28d1795 0xa34547477b851a 0x1ebe1468be28f03 0x31823e6c28d189d))) (q (q (w 0xa3456a47d1851a 0xf7e14683de8fcb 0x32404c28d170d 0xa345f5400d851a) (w 0xaae14682aa9023 0x4217dc28d05f5 0xa340094011851a 0x20ce1468d088027)) (q (w 0x34c2421c28d1a2d 0xa3431c4863851a 0x27e61468bde8c73 0x3162502c28d17c1) (w 0xa345794a19851a 0x28fe1468cf29467 0x3932464c28d1191 0xa345314a47851a)))) (q (q (q (w 0x24c6146893094c7 0x3a8a547c28d1c8d 0xa347254ab5851a 0x2b7e1468cbe95ab) (w 0x3b1238ec28d0e39 0xa3476e4af3851a 0x2c1e1468b0695ff 0x264a146c28d1d71)) (q (w 0xa5c3d84b11980a 0xc443c48ccf05c2 0x3954794843112fe 0xfac3f980cf1972) (w 0x283443d87a30f92 0x1ed2589c02310e2 0x24410187f909aa 0x12245888b13000a))) (q (q (w 0x21ec3e48871135a 0x172c2e3840d01e2 0xd86370802706c2 0x9c07883250701) (w 0x371c0038705003e 0xdda244c2570506 0x357453743778952 0x2d4e188875089ab)) (q (w 0xd7c5de83771bf9 0x13521bbc9ad04fe 0xa5c3d344d5820e 0x25fc1888789199e) (w 0x1fcc72a8f290862 0xddc26a83eb0ff6 0x21ec3d187c9135a 0x21e44018871141a)))))) (q (q (q (q (q (w 0x165c24485cb0b8e 0x1b844398a490a3a 0x3c41928b111c0a 0x1c382801f004e) (w 0xfae12b82831b8e 0x11bc12e82590549 0x1eb43fc8391087a 0x12c425784a90faa)) (q (w 0x62411583c70406 0x37e464c8091177a 0xfac00280f701b6 0x21dc43889ad1622) (w 0x21e4401887b0f92 0x1c01380f1064a 0x12242e585c70506 0x1b844398a490a3a))) (q (q (w 0x371c7028705003e 0x1c9c64c420384ae 0x17ac2b9895d06ee 0x165c10188c312ca) (w 0x21ec3e485c50a3a 0x21e440188731492 0x1c00f80270dc2 0x172c2e387050506)) (q (w 0x80e12b8dc70912 0x1bc12e8cc505c1 0x14e2037c9ad0e7a 0x21c4506820306c2) (w 0xa0c003801f0dc2 0x95c6e38705064a 0xcfc39582a28407 0xe9419c8309077a)))) (q (q (q (w 0x1bc131820b0df2 0xc94588848f081e 0x12242e585c701e2 0x1e1422e8393081a) (w 0x283442687530e72 0x1f246fc89ad10e2 0x9c01182030462 0x1e8c1418dc7000e)) (q (w 0x1c1400f86e110f6 0x3ddc4ae425d84ae 0x2594247840f054b 0x26b41c9825d1186) (w 0xa0c00387a30b8a 0x371c24485cb0b8e 0x8c43a9887b0f92 0x1b844388a0d0406))) (q (q (w 0x97612b8705003e 0x37f41af8b1112c9 0x1d4c12e851d19ce 0x172c10182311bf2) (w 0x9c19280f10912 0xa0c4d680071b8e 0x292443d87a30f92 0x1b844388a0d10e6)) (q (w 0x80e12b8705003e 0x43212eccdb0ea1 0x3b6a170cdf919ce 0x97464c43618622) (w 0xe4c3a2822b01b6 0xa6212ec7d90046 0x3343a84391941a 0x10543f387ed0bea))))) (q (q (q (q (w 0x3ca400280230722 0x160c17240cd941a 0x371c4e880cd0ce6 0x21ec3d18257000e) (w 0x3363708871141a 0x14e43a8845f16a9 0x95c003823b01b6 0x21c4506887b0f46)) (q (w 0x1d4211dc0230dc2 0x105406d87e70bea 0xb942c1823b1bda 0x7c4d680071b8e) (w 0x292443d87a304ae 0x1b844388a0d10e6 0x25f2066c0cd0046 0x33211dc965050a))) (q (q (w 0x8ec5068dc713a2 0x21c443d87a30046 0x33612b80070dc2 0x3ca4703897f0a71) (w 0x1e1c3fb837b050b 0x1cbc2e888371076 0x3342428487081e 0x95c00f80071b8e)) (q (w 0x21c4506887b0f46 0xcea066c0230dc2 0xa9446142e58e76 0xaec7ba82e5054b) (w 0x1da4086837f0ebe 0x99c3c2878d052e 0x10bc020804308ba 0x14794820b0a72)))) (q (q (q (w 0x3dc67542e581e2 0x12b41728539019e 0x17342e4822d081e 0x8c11d80cd0b9e) (w 0x17144d6840d0a36 0x21ec3d1801f1b8e 0x21c45068873110e 0x95c14180070dc2)) (q (w 0x1d8c4e887a4819b 0x14000810d0476 0x36ca002ca0d135a 0x133c782882f1bae) (w 0x26b46fe853901b6 0x27443d440cf941a 0x6401082bd0f26 0x1450689ad019e))) (q (q (w 0x50436d86ec819f 0x25944be891513ca 0x33e07880cf11aa 0x37f406d87070ea1) (w 0x8415e423b935a 0x1e542b5823b0032 0x173c2e689f71eda 0x15f42ce8005019e)) (q (w 0x2924066851d0b42 0x21ec43988710f46 0x26b4003801f0dc2 0x1612b8dc70506) (w 0xafc29c843709a5 0x95c4d680071b8e 0x292443d87a30f92 0x1b844388a0d10e6)))))))) (q (q (q (q (q (q (q (w 0x1c3c150829a8043 0x117411587ab071a 0x1d4418885390402 0x128c24787850b06) (w 0x843a287390e86 0x283443988871b8e 0x1b8443d87a310e2 0x274412b89ad000e)) (q (w 0x21c45068dc701ee 0x8c28d80050dc2 0xd5c33f870e819b 0x1f6442d83cf0502) (w 0x160c3a884a30ad6 0x3264115872f1b66 0x846fe80db1bf2 0x371c0668539099e))) (q (q (w 0x95c14189ad000e 0x21cc443887b0f92 0x143708871141a 0x3772010c0230a36) (w 0x84245848d1eae 0x242010c2031b8e 0x123c40587450ad6 0x27fc2e385cb057e)) (q (w 0x371c4d6802113e6 0x283443d87c90406 0x8c00286e110e2 0x1fdc142825c8043) (w 0x20ec41f87870806 0x8c50685d1106e 0x33609c88488123 0x15cc6a48d6f02f2)))) (q (q (q (w 0x2f5c4b588db1392 0x121c20780910e5e 0x371c2998021090a 0x95c14189ad000e) (w 0x1f2443880f10406 0x14370887b0f46 0x23fc1d183f48043 0xeec4cd896d0123)) (q (w 0x2bc07b80cf9932 0x8c43d87c9135a 0x95c6e380070b9e 0x1b844388a0d0042) (w 0xc2456c4023800a 0x19cc4b28f530e1e 0x21cc44388710cda 0x32641dd8090815f))) (q (q (w 0x1f244d68b1301ee 0x17242e685cf10f6 0x2bc011840f1eea 0x3c428d8dc706f2) (w 0x28340108539085e 0x103400286e110e2 0x25b412b8283000e 0x1c6e380210b9e)) (q (w 0x16744ff402184ae 0x8e2be89ad1b66 0x41c1af83770509 0x2ef43c787f501ee) (w 0x26b4003848f1016 0x283443d87a30506 0x15f443c880310e2 0x1b844398a490a3a))))) (q (q (q (q (w 0x2b7a048c2571b8e 0xc415780a505f6 0x248c0e4833b031e 0x167c47e896b0ece) (w 0x266448d8091094a 0xa0c011872f11b6 0x80c12b80071b8e 0x8428e859701e2)) (q (w 0x274437088731492 0x1b844388a0d1b8e 0x2463798b528047 0x647a78e1908dd) (w 0x36c067810c81b7 0x8ac78280910f56 0x15ac40982e1045e 0x3db44d787a50eca))) (q (q (w 0xde429c85a10b3a 0x1c01185cf0b9a 0x1e8c3e48283135a 0x200c4388a0d10f6) (w 0x8428e857d10f2 0x1437088731492 0x23da002c2571b8e 0x8e18485a11902)) (q (w 0x25947a989f31326 0x8428e800511aa 0x1b8443988711492 0x80c12b80070506) (w 0xfe416e8314800b 0xa0c370887b0f46 0x266c0788ca104ae 0x8612b800712da)))) (q (q (q (w 0x296c4e58d491581 0x103c15288dd1ed6 0x26b40038021045a 0x95c6e385c50506) (w 0x283443d87a301e2 0x29242d0851d10e2 0x8639786e110e6 0x1cbc4b687611335)) (q (w 0x3c412b80070042 0x5fc6898a5a8043 0x1cbc22e805911ba 0x1d4c67387390f0a) (w 0x1c01082311bf2 0x3c412b8283135a 0x21ec3d187c9000a 0x863708871141a))) (q (q (w 0x3d4c4c98023015d 0x21c401088d512ca 0x95c00382830dc2 0x344c4e4402181e2) (w 0x117402c817f0ae6 0x339c3a987390f0a 0x1f243d18a0d1bf2 0x8c4370887b10e2)) (q (w 0x14010801f11b6 0xa0c4d6800701e2 0x992002c20304ae 0x80c7a340219b12) (w 0x147c5c58daa8047 0xa0c37088731492 0x140118257000e 0x246006886c8047)))))) (q (q (q (q (q (w 0x8c00fc027003d 0x95c14180071b8e 0xb140f34023800a 0x5041eb8349069a) (w 0x5441a44027862e 0x7c3978022815f 0x1c6e38283000a 0xc9439a800584ae)) (q (w 0x36ca002c257000a 0x1e71a8a73078a 0x219200fcd431961 0x2a3c011c00d0026) (w 0x36e6e588a2819f 0x34086c0131091 0x80627c84f1151e 0x80e27c84f11969))) (q (q (w 0x34009801110d1 0x1406588c0845b 0x8ee1818f348197 0x299206ec18301b9) (w 0x40c74141838746 0xa06175839684bb 0x1192141c30b1ca9 0x390a142c4cf099a)) (q (w 0x2eb43e6429b8506 0x19a45da42a58606 0x19746b842bd810e 0x4404842bf8436) (w 0x1a1430240918026 0x254a162c65d042e 0x1a1430542e1800a 0x1cea172c65d042e)))) (q (q (q (w 0x289a18ac21b1b9e 0x1b8443d83258f92 0x25b40848ceb06ef 0xfe41fd83bb062a) (w 0xb8617083030cba 0x1acc206805908e5 0x3a0a1bcc2e504fa 0x9f2170c99b05c2)) (q (w 0x17421bdc42d00fe 0xfd21bfc485090e 0xe64531438d9942 0x34009883c8727) (w 0x7141b58a62877b 0xeac2dd8ac507ea 0x3c41c0810911fe 0xfd41e88a628703))) (q (q (w 0x298c64243cf87f6 0xfae1e783990fa2 0x4fc05d81a503cd 0x255408188c48177) (w 0x22f40818902834b 0x10c666187448807 0x14e222ec0f51d5e 0xefc5a08c991df2)) (q (w 0x2a82239cdb3091e 0x4408644858c9e 0x15cc64b410d801a 0xb8654f82e0890f) (w 0x182a244c5730ce9 0x123632e848b8d02 0x23ba257c3b11ba1 0x15cc15e44b196ce))))) (q (q (q (q (w 0x134e11f8278857b 0x254a26ac4ed16b9 0x1474078840d057e 0x1b844398a490a3e) (w 0x42446142bf800a 0x3de22b5cb011176 0x292428f896d0212 0xb842e286e110e6)) (q (w 0x86c58142bf857e 0x328c080843085c3 0xa7a218c16702d6 0xd14021873d0202) (w 0x283421881cd1932 0x21c43e487731492 0x3814370887b10e6 0x160e2e28cd28863))) (q (q (w 0x19b615f85f58b2e 0x5dc54780811079 0x12120bbc5730bd2 0x1cd442346758436) (w 0x123c2188db28de7 0xafc2be859d1eda 0x1482218ce05099e 0x15f4239835f0822)) (q (w 0x1172239c59f0532 0x123c6d989a70202 0xa4a22ec2bf0afa 0x9dc37cc2ed05f2) (w 0xd743ae47078cd2 0x1484012873d1932 0xa0c185829b0656 0x21ec3a787c910f2)))) (q (q (q (w 0xd763bb88731492 0x246c4cc8a851091 0x390c290472b92a2 0x36cc2e884ab107e) (w 0xd7441845d18afa 0x15f42e88c27106a 0xa0e4398a490506 0x262a1aec1eb1cc1)) (q (w 0x17423a8ca591c36 0xa1423784650082 0x21e440188731492 0xca420889dc850b) (w 0x123c14c80bf0a42 0xca22e8c9ad0b9a 0x1734247870d0536 0xcf4070830b0afa))) (q (q (w 0x1674370887b0e9e 0xf741ed82928537 0x21c560817c8ea7 0x1d7652d89cb159a) (w 0x1bea3afce4113d9 0x1bee71e82bf0b42 0x21c46d98a0d13a1 0x37ec4b686e10536)) (q (w 0x144a9857d1336 0xafc2d088ff0b3a 0x26e437d843111ba 0x305c4b6429b8e6a) (w 0xf3a218c99b13fe 0xe4c79a46fb8756 0xd7448e838d0727 0x10c408186fb11fe))))))) (q (q (q (q (q (q (w 0x27fc00289531336 0xe3646e89850536 0x3c45de84ab0a41 0x15f40d48a9913a2) (w 0xa6c4ff89b9057e 0x3f40fc8e608863 0x29244c2843111fe 0x1b844388a0d10e6)) (q (w 0x1172218c8dd071a 0x40c29084ab13a2 0x2924506843112da 0x21ec43988710ee6) (w 0xafc46e838d0dc2 0xfac4cd438d9372 0xa3450e4431930a 0x39e456085971ada))) (q (q (w 0x27fc4c2800512a6 0x117615f838d0536 0x23fc3ae8d130ebd 0x283429c842f130a) (w 0x254c1c686e110e2 0x17440da46fb800a 0x1bec2e8c59f0706 0x165c2e28141123a)) (q (w 0x21ec3a789850afa 0x21c450688731492 0x10c422e896d0dc2 0x254c14d89ff071a) (w 0x1d7237dc2bf000a 0x12a425588ff050a 0x26e42be8ddd0b3e 0x12a42558d7c850b)))) (q (q (q (w 0x26e447f8bbd0eba 0x171437d82850ba2 0x21ec3a7857d0b2e 0x21c450688731492) (w 0x25b437088791006 0x27fc1c6843108ba 0xafc00289530536 0x1b844388a0d13a2)) (q (w 0xe361d88df6850b 0x6d2218cc171335 0x23fc4dc85c508e6 0x1f2415f8597071a) (w 0x28344398a4910f6 0x19b421886e110e2 0x144a9829b13fe 0x21c450689d1050a))) (q (q (w 0x3ce41fa41b58dc2 0x232c1dd899b0702 0x1d5a1c0c30b144e 0x3bac194899b06ea) (w 0xe0448e82830212 0xc2c43d87c90e9e 0xa140da896d0dc2 0x254c4dc829b13fe)) (q (w 0x3dea0dac005057e 0x4400a4283804a 0x1c7a142c00d0026 0x2e24462429b855a) (w 0xe0631a8846857f 0xcc411f82ed04e5 0x63456a423f8fca 0x454093886a871b))))) (q (q (q (q (w 0x19a435844319176 0xc3c06e445d8a06 0x1484141832a81bb 0x11ce7b6851c8507) (w 0x27221dec0110779 0x44011457d9c3a 0x17461e882928047 0x371a336cb8d11fd)) (q (w 0x1a0449841b5836a 0x4e42e789008df7 0x35246b7883d1b8e 0x32c078857302f2) (w 0x147a3aec0051272 0x1b844398a491a9e 0x371a3afc0cb0ae6 0x1d763ae875f0b8a))) (q (q (w 0x326411cc2c30471 0x30146aa475f9bf2 0x1d860da800501e2 0xa643a28d130ebd) (w 0x123c01387971276 0x173c2e389010f6a 0x10446e3893f0b8a 0x1d84290851f0956)) (q (w 0x28343ae89431dc6 0x21cc43887c91492 0x24f449c86e110f6 0x9e0da80050196) (w 0x38c23aec7671ba1 0x1cbc0da475f848a 0x3f460288da8ec3 0x23a23aec0f10eba)))) (q (q (q (w 0x231c4cc80fd095e 0x236a3aec0f10eba 0x52c3954763982e 0x246c4c183171e82) (w 0x298410a8219180a 0x26dc39547658676 0x8f418b8f4d0296 0xe945d4891b1306)) (q (w 0x283414f47658eca 0x21cc43887731492 0x3843b4c6e110f6 0x1d8c3b28777867a) (w 0x305c4c14765800a 0x394406f872a8f1f 0x2ea4531823d1e9a 0x1e3c60b82e1072a))) (q (q (w 0x1d843ae8765000a 0x1ddc01381b50b9e 0x9c3b0875d0ec6 0x5440a588468e57) (w 0x1f9411e83dd0692 0x2ba3b1c9bb198e 0x1da446340af8486 0x9c3ae872b130e)) (q (w 0x22c42b5472b8ec2 0xf3a3aec51901e2 0x1d743b443938726 0x25644ab88c312d6) (w 0x171436f85330e56 0x15fa395cdc70ec2 0x2f5a1afc35f0e8a 0x1d842998c17054a)))))) (q (q (q (q (q (w 0x4fc0ba457f804e 0x4e41c6475d80ea 0x86418d8846871b 0xd7a3b2c33b066a) (w 0x30aa1afc10701ee 0x248413989910452 0xe04176807f0432 0x25bc3b287e50e4e)) (q (w 0x2d9c3ae87631316 0x26640da85cf120e 0x1be471742198ec2 0xccc36483191086) (w 0x211c03a823f0436 0x266410c81110242 0x1cac013857f0ec2 0xfec17a861a8433))) (q (q (w 0x298c3e6423f87ea 0x8fc17ac3a90732 0x255c4818c630703 0x9c0da85cf0432) (w 0x8661ea85d0804f 0x9ea013c0271b8d 0x15cc6ea457f8cba 0x1cae2088eec8ba3)) (q (w 0x21c23b1c38d1081 0x1d4c77f43918722 0x1da61ee8a9a8ecb 0x9e0da8733004d) (w 0x1dde48d8a19120d 0x1e3e4c8839313d5 0x3bfc3648a47187d 0x1e3c1228e1318ea)))) (q (q (q (w 0x50439787331886 0x13b465784648f27 0x1ddc3c985ed086a 0x173c2e287330e5e) (w 0x25ba3cac597036a 0xe044c147a58702 0x2414399872f12de 0x6d42e785f50f2a)) (q (w 0x1b3432a89268beb 0x10d43c787959c26 0x382428e47a7885e 0x1d8a2fac5f50f53) (w 0x24340a0817500fe 0x4246f98b670962 0xe4c3a844b181e2 0x9c25889a28ec7))) (q (q (w 0x17d42cb85cf0b8a 0x3c40ba44b1836a 0x1d4611d87508f6b 0x231a258c4b10f51) (w 0x22f43eac8db0726 0x165c25885828fb3 0x17147bb44b18f52 0x6944d1458392ea)) (q (w 0xc8c2fa84b10b06 0x13d42f644b1804e 0x12a45b1846e8b07 0x5dc4a18391017e) (w 0x238c1c68ad50322 0x147407881090b2e 0x292450688030a42 0x504439887110f2))))) (q (q (q (q (w 0x32c49d89010dc2 0x171401380050962 0x2fe0da85c70b9e 0x5de3a9888b0525) (w 0x35e21c8c7330369 0x1640ba8da10ea6 0x13b427a850908da 0x50462182e50bda)) (q (w 0x1e3a237c1410f4e 0x12c621784351c82 0x3bfc1ed82e50525 0x1c8c3c986250452) (w 0x310c23787fd109a 0x11be25885c50282 0x1d845de81a90722 0x103401383230a32))) (q (q (w 0x172c2e384ab0b2e 0x12c605f83ff036a 0x1cbc2be83910ec5 0x12c60da81410962) (w 0x173c3b083910eed 0x78a258c4b1036a 0x2124172818d0ea6 0x50420685ed0b76)) (q (w 0x9ac3b2457d9be6 0x15f447e82e5091a 0x30fa135c07f081a 0x17946f5846f1466) (w 0x4243da817904d6 0x1b7c299851901e2 0x57c20680270646 0x1d842e285cf0e66)))) (q (q (q (w 0x9ae05f8141036a 0x19ec11486250f1d 0x50417287530eca 0x9ac28f8817109a) (w 0x103439987230f4e 0x2fc25881410ec2 0x1ccc3a8426b836a 0x9ae0da814104d6)) (q (w 0x9ac3b087330eed 0x1bd2135c1b50b9e 0x1ccc3d2446f8606 0x9ac48287611306) (w 0xa7a135c1b50b9e 0x21ec3b983ff0a36 0x21c450688731492 0xe443ec84b18dc2))) (q (q (w 0x9ac05f81b50b9e 0x1ccc3ea451b8ec2 0x9740da85cf117a 0x1d8413580270a36) (w 0x2314258825c8a37 0x2fc013826b0a36 0xf5c3e883f4817f 0x24ec0a0893d1886)) (q (w 0x24043b089510722 0x17142e780bf0196 0x14d205fc1b5000a 0x2fc6e340cb941e) (w 0x97651988fc817f 0xd6a065c4350195 0x9ae50e865d0d02 0x1c2c10482cd1d81))))))))) (q (q (q (q (q (q (q (q (w 0x12c611d891a8723 0x146e206859704d5 0x39122bec29d0421 0x1c9c1a045f58baa) (w 0x21ec312c7c90616 0x6d405f80270dc2 0x2fe50283f6804f 0x27ca013c0271b8d)) (q (w 0x1ccc3978993182e 0x259400280271296 0x1601389f7004e 0x6d61e782810ea9) (w 0xc2c3708f5310e1 0x1c8e70580268503 0x1d463978a1913e5 0x31942d0838b1035))) (q (q (w 0x264c3a889f68eab 0x14140897d0e46 0x9bc0bf4005804e 0x9be0a08178804f) (w 0xa060a8814b1365 0x1c8e47d80fd11b1 0x23723a8c5710cd5 0x11ea3b0c8ff01fa)) (q (w 0xf7a3b1c4f9083a 0x1d9618b8b1d1e82 0x14823bbc4ab1779 0x514098478f8e56) (w 0x2daa098c0df0012 0x9ea3c9c3350fca 0x29243c747a59e02 0x195e32b8af08f1f)))) (q (q (q (w 0x7923d3c2171651 0x26ca3d4c2d1059e 0x18ca3dac139027e 0x16a444247d58d3a) (w 0x17ac73584f50fb3 0x2cd429047e78bde 0x1fce43385388fdb 0x34423fbc5090be1)) (q (w 0x22123fdc6fd0bb6 0x1fec68a48138bb6 0x1fee4fd83b11562 0x1aba40dc5db0b05) (w 0x1c54176882f8d3e 0x7e459b48318fca 0x236447d8723106f 0x20f61e089fc9077))) (q (q (w 0xa7a41fc0491365 0x29243b8885b95ca 0x26ca433c7c30f8e 0x1d763ae817500fe) (w 0x222e340865d0c09 0xa4a491c68f0525 0x12ec21649279652 0x38ac6078926927f)) (q (w 0x9e413e82c70fca 0xa4c49784d2924f 0x2ca418d8037080a 0xcec60783330c0e) (w 0x198c10d82571c56 0x24be03a884a89a7 0x256603f80751091 0x249a4bfce850c09))))) (q (q (q (q (w 0x8a413c49278436 0x269e3e48de09347 0x1fb24dbcef51059 0x3a124e8c0fd03f2) (w 0x27763038605006e 0x283e35f86c3066e 0x291e21d82371055 0x1f3452dc2ad07f5)) (q (w 0x268e10589a294c3 0x29ce2d485b90025 0x222c301821d127d 0x28bc6c68b810d7e) (w 0x255a542c6610e0a 0x1fea547c8e50756 0x7429047fb8b76 0x2a6e10e842c803b))) (q (q (w 0x1b1430186050966 0x11b2550c6610e2e 0x225435a4acd9002 0x14d44148ae510a2) (w 0x2b5621c85cb0d2a 0x20c256cc0051869 0x198475e483189ea 0x86c50786e495bf)) (q (w 0x2c463a88af18cc2 0xc56532865d0629 0xaf424485030b45 0x2b6418a89969627) (w 0x1d42054315800a 0x1974493888b00fe 0x287231ac21b0c6a 0xb421686c50b6e)))) (q (q (q (w 0x1974493848d1116 0x144fd85190436 0xe7437c8d9a924f 0x249c33484d30d02) (w 0xc5618a800513f6 0x182a269c5b90fb1 0x27723ecc6830836 0x2c42493cdd1181e)) (q (w 0xc5618a8ad98a32 0x19aa588c1f7166d 0x1354358466b8aee 0xfe416b82cf0afe) (w 0x20045c688e515e6 0x344c41288291492 0x230c32b89631356 0x199c3a88d5112ba))) (q (q (w 0x25a439889570606 0xc544b5896d000a 0x2cd6034846c89ab 0x25a428c87511509) (w 0xc5618a84d5000a 0x13562d385b70121 0x1c641fa868f0c35 0x1e925a9c2f5150b)) (q (w 0xc7450d84e10df2 0x1e561228e130f2a 0x3323d2c05d02d1 0x219c51340cd827e) (w 0x1d725aac3c11437 0x108c305438d871a 0xa7a3aec663043a 0x283414fc771103e)))))) (q (q (q (q (q (w 0x28245aec7b90f7a 0x323c3b6816896c7 0x260a00dc0250036 0x3c42434b5596aa) (w 0x4fc09c884a890f 0x2d9e5d88406827f 0x32a5c3c2c704a9 0x5444244b8980b2)) (q (w 0x268c5844bc58296 0x219c5ae864f0686 0x268e18581031362 0x27a25e3c10316c5) (w 0xc7c4d94bcb9c82 0x2f8639889fa97bf 0x13f42164be3800a 0x265c5f189fc97d7))) (q (q (w 0x10d41b74be3800a 0x30ae34286ae86df 0xde2625c3dd06a5 0x23ec15a85a10cba) (w 0xfec23787cd14c2 0x16845d243798606 0x28cc47d8c4f8212 0x1ac427a8f0098b3)) (q (w 0x27a432a892115fe 0x22541a3872d0c32 0x209457287c9101a 0xa2416b8537105a) (w 0x31644c083e10616 0x1bbc1bc89190b9e 0x116c002853313fa 0xfe41dd83fb06ca)))) (q (q (q (w 0x28dc58943478606 0x141a389c711b2 0x2f8c00289fb062a 0x22142698dcc86f3) (w 0x1f9e3f385d50bb6 0x370262cc1f11169 0xd1c18a4c5d8b42 0x176c3418884868f)) (q (w 0x18944104c618baa 0x34542cb851f174a 0x146479a898118c2 0xc0c081815f0a66) (w 0x295c396462593fa 0x173c29b8ae5112a 0x27f437786251232 0x11746cd86930606))) (q (q (w 0x1aca312c6690606 0x18944e34c6189f6 0x2f8c00289fb068e 0xc921a3c31506f2) (w 0x2e9459b8821039a 0xd1a192c1030a3e 0x1cc446343799be2 0x9e42068b888c4b)) (q (w 0xf2c1148d751d1e 0x26441be83890416 0x28245848a270686 0x2d744338e630cae) (w 0xc2c08183470cce 0x195c4c84b89862a 0x25bc5c4859d1046 0x40c07083470e62))))) (q (q (q (q (w 0xd1c7508625062a 0x165c5d24b8986f2 0x140c2f785f10b8a 0x2e24398898b0ae2) (w 0x3a8418a86250206 0xe145b14b89868e 0x23744cd89850206 0xc541bc80e11712)) (q (w 0x368a1bcc3471d42 0x2e262e28b638ae2 0x26d44ff8df116a9 0xd1c75088db0206) (w 0xde61bc8999062a 0x1aca0e1c1910385 0x13b45664b558d0a 0x9ec358882900b2))) (q (q (w 0xb3c16b8539159b 0x2f8e1818af307f2 0x1d3c302820b0659 0xe2c3aa88210cfa) (w 0x2f8c2b588bb18ca 0x2314469830b086a 0x195c6f883231d42 0x28dc33386e50d7e)) (q (w 0x2f8e33386eb000a 0x2f8c3778d5111b9 0xd1c1bc83150cce 0x31d651b8aa297c7) (w 0x219c5e38c210681 0x2b345c24c838616 0xfe448282cf05ae 0x10d4181846f15e6)))) (q (q (q (w 0x239c2d08822959b 0x40c4bd8acd190b 0x32466858a26959b 0x2f1c64bc86706ea) (w 0x40c1818acd1947 0x37c432b80e1062a 0x2f8c1a383790cc2 0x329e3a88974959b)) (q (w 0x2b346f880e11906 0x2f8c081834706f2 0x3846414acd862a 0x40c3308df11d7a) (w 0xd1c1bc8315159a 0x3a8446d4acd97c6 0x28225f1cacd068e 0x260c610ca271842))) (q (q (w 0x20843e4874f1be2 0x82c5ae8b1e995f 0x1b944c18d750616 0x148420686611be2) (w 0x26d41a38379195e 0xc545f18103159a 0xb0c14e87d6868f 0xe5c47e43798686)) (q (w 0x2f8e0028c74959b 0x2f7e08d8bdf1c25 0x290a01fc03f08d9 0xa0a657c42f081a) (w 0xfa141ca911492 0x10dc4148b331002 0x943f5403f8532 0xcac290851f0a72))))))) (q (q (q (q (q (q (w 0x2a445248ae51dd6 0xc2c1a087c30f8e 0x1fae4a08536886f 0x14e4689842f1795) (w 0x24640a0838c9797 0x16ec2e289fd0b9e 0x169c2db8884871b 0x33165d18918997f)) (q (w 0x2212669c9970702 0x2f242f58d430b4e 0x2cca66dc9c7146e 0x374a11bc2370876) (w 0x32c4f44ce78616 0x18ea065c05917be 0x28dc5e4463b88a6 0x32c0ba4bdf938e))) (q (q (w 0x175444240cb9be6 0x340c50e4ceb9a86 0x246424784a51036 0x26c42e585cf0b8e) (w 0xfc72185bb13fa 0x17142dd85ed09da 0x26c41c689810616 0x2364078810911f6)) (q (w 0x28dc0028315068e 0x42447d85bb0bd6 0x17140028347062a 0x26040a08cc4807f) (w 0x171c1e08436871b 0xe34252c9fd086f 0x147a1c6c9b10e0a 0x209452485210a36)))) (q (q (q (w 0x271c0028bcb198b 0x236400289811c3a 0xe342528347000a 0x26c43828315007e) (w 0xfe002834711b2 0x206c50e84fd1a05 0x1d4c27481e6871b 0x1a0427a8ab90d52)) (q (w 0x222a252c8850cba 0x16ec679ca1d0d8a 0x33d6002810911f6 0x33d45d2859719e5) (w 0x23644c088a9043a 0x10341354cf5800a 0x2e9428d85209a07 0x16ec68180ca8a37))) (q (q (w 0x42424388fb138e 0x146c002898101e2 0x33d429b88251492 0x23ea065c00511b2) (w 0x85c14644878212 0x146e340871719e6 0x20f6185883d0fd5 0x287435986ff0df1)) (q (w 0x33d632e8681071a 0x28dc66d8bdf19d5 0x2ee47754bdf938e 0x165c2dd88fb0212) (w 0x32a66dccf51773 0xd1c18a803f107a 0xbac155403f800a 0x1482065cac50756))))) (q (q (q (q (w 0x32c47d81091a06 0x14dc4128a49062a 0xd1c01f8cd3132e 0x121c5d240cb800a) (w 0x334c06585970b76 0x141a38315007e 0x22141c88a94807f 0x34542bc85d50cd2)) (q (w 0x32e2dd881b0fce 0x1dda1c8c5cf1dcd 0xa4a243c5c90b9a 0x146406545c98faa) (w 0xd1c01f815f0a66 0xe444fe45cd800a 0x40c2e6883d9232 0x17360028315007e))) (q (q (w 0x6c3f48bcb0829 0xcbc4058c8f141a 0x2d742cf876d0ed6 0x57c4d8883b02ce) (w 0x23ec0fc83830206 0x13d427e871c8037 0x33cc4ad826b0dfa 0x171c00d4415943a)) (q (w 0xfc2e683150b96 0x6e002898113fa 0x1a3420d835b0e2d 0x40c00d8d3c86b7) (w 0x173447d81f9062a 0x1dda00dc03f000a 0x2cc459b857b099e 0x13c40fe88850fda)))) (q (q (q (w 0x17b42bc88b509f2 0x14642e281a11d96 0x57c4d887050a66 0x1d3c50445cd8352) (w 0x14dc3f583e5105a 0x1dde18581031a7a 0x7e477587bb1c49 0x2ee42e64bcb8616)) (q (w 0x23ec3bb830b0206 0x141a3801b1796 0xd1a00dc315007e 0x1400d899707d6) (w 0x1bf41d5871a8b9b 0xe1e1c38a0899d7 0x133c5488db31c6a 0x285c59b876d0956))) (q (q (w 0x7dc71287ed1662 0x22142bd8ceb11f6 0x15e445a84f909e2 0x14642f58ecb0bda) (w 0x40c0af89b10a66 0x2bda675c1cb0b8a 0x28241808af78776 0x1f243a788b5144e)) (q (w 0x147c47d882103ee 0x33ac2cb85bb166e 0x31643f64ceb8206 0x14640d484871d96) (w 0x17140af89b10a66 0xe1c3d544878b2e 0x26bc1e283c91522 0x393c2cf8a170eda)))))) (q (q (q (q (q (w 0xc9424388fb03d6 0x26c43828ceb1232 0xa7416543258206 0xb0c0d983570597) (w 0x1d3c1a18a091612 0x2e943f5882d0f92 0xc2c1928d3d0a6e 0xd1c38285cd1302)) (q (w 0x265c18a803f0206 0x231201fc0050036 0x1c2c41941b39d42 0x22ec46986d3124a) (w 0x165c21786671aa2 0x2b9428e85391a26 0x339c3e187c71492 0x40c6f881b30212))) (q (q (w 0xe1e01f8315068e 0xa6441687c919cd 0x26b407c83870e56 0x37c40d985c70b96) (w 0x31d401f83150206 0xc54081803f000a 0xe1e2ba85ee81f3 0x1faa1e2c5bb0df5)) (q (w 0x37c40d9830b0782 0x3e418a8103007e 0x199c63f897a81f3 0x10dc18a43c98cae) (w 0x26b407c83470e0a 0x6ce01f8df10366 0x1a40fc8f7101b5 0x1f3a06dc16902ce)))) (q (q (q (w 0x148428f840d0b2e 0x17365488a49090f 0x31fc2e6876d01b5 0x3e41a3803f0cce) (w 0x36e18a81b30b8a 0x36a0d9cdf101c1 0x3e43828315086e 0x36e1a3803f0366)) (q (w 0x173437dc8250a6d 0x3e41a3831501b6 0x36c5f1803e81b7 0x20ce6f88ca68b9b) (w 0x173441984370eed 0x3e4382831501b6 0x36e1a3803f0366 0xfa07ccdf11189))) (q (q (w 0x23fa0d9c0db15be 0x3a8446e44378212 0x1fb22e6c03f01b6 0x1b143038777881a) (w 0x289c38d820b07ca 0x219c1ba86611612 0x3842dd8bc716ba 0x2f2c47f8103067a)) (q (w 0xc5406d81b30b9a 0x3e206dc03f068e 0x165c6c640f99d42 0xd1e30d83f48367) (w 0x1e3a1f2c6df18e9 0x20b4412859b01ba 0x14e44118a4715aa 0x1af45a988bd079a))))) (q (q (q (q (w 0xc8c45d856b1cc6 0x234c21a89ad062a 0x231c6f788dd0cae 0x37675080f907ca) (w 0x8a402c820b1b79 0x1d3c1a181691612 0x14dc41687c90ee6 0x20b207cc30b0206)) (q (w 0x2e9429b85971b92 0x40c64143e58206 0x173619e80e1062a 0x165c1ba8abb1cc5) (w 0x1d444c58823178e 0xc5406e81030b9a 0x27b22e6c33d01c2 0xdd411f89130b9e))) (q (q (w 0x3842e68991178e 0xc5406e833d01f2 0x37c448240f98cae 0x29240d9851e8b9b) (w 0x40c21a8535104a 0x173c1c085cc8367 0xc5407c88330366 0x292c63f40dd81ba)) (q (w 0x95c36f80dd12de 0x3e41e48adf01f2 0x3e62bb866481bb 0x14da0d9c20f0eb1) (w 0x2dfc4a143c995f6 0xc2558aea8aef 0x2924141851f0a42 0xf243e184390b8e)))) (q (q (q (w 0x26b411b83431666 0x1f322e6c2310616 0x2b141fd88df0752 0x173c3cf826705ba) (w 0x1641a183c90f8a 0x3c40848a4d02fe 0x1bac2bb82310b9a 0xc2c06e86df146e)) (q (w 0x17365e188c08aef 0x283442683630a69 0xb2415543638e9a 0xdd42cb83fb07ea) (w 0x2cca32bc3290a3e 0x10d42e686658462 0x15de18580dd0aee 0x207c29b8c5b0a3d))) (q (q (w 0x17363dc87bd141a 0xdd441089a707e9 0x15d42e683290cae 0x2e5446945cd8616) (w 0x39d22e6c5cd0caf 0x1b4c47a87598756 0x195c0848f1f0d7a 0xd840d945cd8b9a)) (q (w 0xd8641088170f92 0xd822bbc5770b99 0xca4195820f1ece 0xd8618588210e9e) (w 0x78a2e6cb951381 0x207c00e46578c36 0x98c13287bd00de 0x3c3c1e381b30656)))))))) (q (q (q (q (q (q (w 0x26b414187c30f3a 0xf2200ec2310616 0x2a342ba85eb0b8a 0x2e7c118830b0212) (w 0x3742bb893d118e 0x14840d88e2080df 0x1d0457283290a3e 0x1f1c2e38a911492)) (q (w 0xc6fc83c90f86 0x175465840038616 0x165c0d385eb09b2 0x241c194851f06ea) (w 0xd8c5bb87b9102e 0x15d4001801d086a 0x2e7c11b823100de 0xc2c2bb88c7127a))) (q (q (w 0xe4d680dd0e0a 0x39d200ecb831189 0x1af436b88e71ed2 0x765e1801c80df) (w 0x69e46e80038006 0x19920d8c0f91395 0x26140d9c4350616 0x2e0436b8ebf12a6)) (q (w 0xc06e81a70362 0x69e7448b808007 0xe9432c8a2f092d 0x2e3c30d41b18752) (w 0xaaa141cf4b07ea 0x6c40d345778b2e 0x3743828b810d7e 0x197c4ab41a78006)))) (q (q (q (w 0xe00181a70363 0x5a20d3c1031435 0x20b4584877304b2 0xc2c29b8b5d0792) (w 0x26dc29b465f8206 0x5a40c4876a8ccb 0x2c2410682590f5a 0x2d741e383cb0686)) (q (w 0x40c18581a710ce 0x69e3cc84a28313 0x33a0c4c1890cbd 0x17ac2f78d430b4e) (w 0x25d2067c9051792 0xffc39543c796b2 0x1c143c18b008797 0x258c5ac895c8cbf))) (q (q (w 0x1e0e6a189048e57 0x1e0c06785d50045 0x7ac69e40cf920a 0x2f2406747838b9e) (w 0x62408183c6819f 0x15c406743c781c2 0x1bc4bd8783078e 0x1b5c07086d30312)) (q (w 0x1be00181031702 0x24045e383751509 0x1bc49d83e50b9e 0x38435e800301ba) (w 0x1faa037cb810dae 0x1caa067c5cf079a 0x1af45bf8e710cbe 0x1bc5c080030da6))))) (q (q (q (q (w 0x2a143c189008313 0x2ac419a88e301e2 0x1bc0c48939074a 0x3745c086bd0d86) (w 0x1bc443f406f8006 0xc2c43383428313 0x2dfc5ac89ca878f 0x3afc3ac88ff01fa)) (q (w 0x1bc0018b810d7a 0x1be06e806f12a6 0x262c28285710be1 0x165c033806d114a) (w 0x2c7a1f2cba50cca 0x103465c8aef061e 0x192c2fb85210a72 0x1dac4c88a49141a))) (q (q (w 0x171c0b48b4f0eda 0x40c4c38b5d07ca 0x24f45db898b00da 0x266c03780dd0006) (w 0xf9603781b100de 0x8c40d88103078d 0x1b4c36b899112de 0x1bc49e898707ca)) (q (w 0x36e2001c0dd0006 0x171428f89c30b2e 0x213c37d88171ab2 0xc2c22781091ea6) (w 0x1be338866f0ce6 0x24542e783cd104d 0x3c8c38c82b1068e 0x23dc0378965074a)))) (q (q (q (w 0x27dc4f2897d0eb2 0x2e0435e86d30dae 0xc339866f1326 0x1be34d81368007) (w 0x25d206ecdbb0005 0x1eec0b441b18ae2 0x14645bf8cd0878f 0xc06e86bf0c7a)) (q (w 0xd0c30a85388007 0xc2c22787c3104a 0xf9634d86b081bb 0xa4a32fc69b0d51) (w 0x81c77d466f8172 0x19ce2fb86810c92 0x38dc21683a9152d 0x192430186050072))) (q (q (w 0x862369c5f70d02 0xc8c36941bb8376 0x1cae18580ce8df7 0x6ee1fa81bb07f5) (w 0x1f4410c8c131679 0x6ee2fb81bb0752 0x3c416485771749 0xe947a58c0507ea)) (q (w 0x6ec4c0872b12d2 0x2f7c32689190b9e 0x1bea0ddc9fd138e 0x15de22d803f0a32) (w 0x24642cb85cf1749 0x3c416483470556 0x3d2c60283f5171e 0x6ec2bb8969074a)))))) (q (q (w 0xc00289e913fa 0x15de16381368557 0x246450c872b1301 0x6ec4f446fb97be) (w 0x116c36941bb8006 0x373c6af882c8eb3 0xdd43e885370212 0xc0c56283fb11f6)) (w 0x2604185875919a6 0x1464191863d1432 0x27a415581bb0006 0x7598006)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139547600761561152),(2,66527433515093),(3,17614197995915266153719024705901805612),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(13,74959636293042663605313601),(14,16710549528),(15,65894427081281970336161856),(16,732917933985560745725237952520),(17,981897982156128310),(19,8597155608787969843348),(31,9150346227178059522133),(55,1044962121036120230),(72,981897982156111924),(83,1067465272343003277),(85,47522051017481406482645614444041871364),(86,8597155632980245651604),(87,855784545857036423),(93,549711271537546043973914738823),(95,106115624304826),(101,5132063712668711695940676975001720),(102,9297875169613139968124),(103,572004985123258399),(109,6235476935654773530689),(110,36876111778426312362221621),(112,1491011),(117,972894631594926228),(124,16711753881),(133,98967322140813),(134,1135026966690889852),(135,207993875794555023565875363844),(141,761194658957279365),(152,7822243731756700311687),(153,954862087519273109),(155,1071984270166769830),(159,716156463525953662),(173,963857191877664901),(176,9076798002144061571207),(187,67102135280663800726134934),(189,954875284611965093),(192,136905708183705),(193,106115020169373),(194,136904633532440),(195,2150128559605231334346751075393563),(196,51177427936563469212387985891740778502),(201,74357719601440902302261449),(207,1130525566757953671),(208,139103120851101),(210,6715425574331791884309),(211,19797950563),(214,792301272474824569175759085589),(216,1121515616441270326),(217,3800421132487614701609),(218,106115154387101),(221,5131927510850574890134579284803608),(222,70126220906302428560302276),(225,8117553768172308562060),(233,14765719633),(236,85770027671580),(255,15839584452),(256,1135026966892191868),(257,119860794826878),(258,14899937425),(259,139101979811997),(260,139103791849648),(264,1315075283132653572),(265,1315079681447600132),(268,106115691372716),(271,99517413433477),(278,1035947774888738918),(281,2150190453584585897409895756611588),(283,463918594066366471),(284,10847144917140509089798),(285,106115154387103),(287,106115489931423),(292,855784546259615879),(302,1135013221251383324),(309,139102986469545),(311,972878135497531540),(319,99135754523020228232028167),(320,9150409306713055330424),(321,1139516821214765215),(322,981897982155915292),(323,1806001728584532012),(326,9335183005420361162902),(328,990910679572783237),(329,12483674284),(332,188022327418887),(333,1139540462862180517),(335,1062255920775534930185565708308),(337,108202919607636518030991401),(338,106115020169375),(341,5131927506619408376014766806138904),(350,110514073313433),(351,6715317487940734992405),(352,886458763716739078921877053478),(354,15168020649),(357,307041168638452088749129244700),(368,103366375415977),(370,13154754729),(372,11216408561937858002960),(378,1139516821281775775),(381,106115355779217),(383,936843839980814476),(394,761165517469425716),(400,122060287893649),(402,2821381859793162821031786063190870013554106393),(419,106115489955999),(420,104465886920854),(424,1107989974220185750),(429,1139538263839187145),(430,4464580457243334615060),(431,56494339979131811298532873379673972742),(432,464166252124781127407921999191312863215622),(433,8376949634513990102791236048298025),(439,128452205720740276673740808),(440,9076770979996205965462),(443,544992733677674549),(444,51510140682738183651674896389533638686),(445,4706043976286440924873786215661721),(447,1576329145188196382),(448,139101174309023),(451,136904097530009),(454,9335169514964927111288),(455,98964167204916),(456,4685864843626015825940),(457,1139516820879122591),(459,106115557081245),(478,981897982156013608),(482,139103724445853),(483,169876224376840),(484,423386197420032038),(485,262470492295739760873408970758),(487,106115490046121),(495,9076662876011016405140),(498,1044962121103302832),(501,139101174423721),(503,139104060186781),(510,80273342496835),(513,6641539518845151330325),(514,108311694327940),(515,109411205955716),(516,116008275722372),(517,124804368744580),(521,1261054627659587589),(522,9335043398780251873436),(523,1459212463857246212),(524,972894631594926281),(534,954875284611965060),(536,6678405983748827086872),(539,702630816807034901),(542,12027736546106405347334),(543,12027736550504854511622),(551,1878068121399910453),(553,963883583378350214),(554,1035941177416278150),(555,1035945575462789254),(556,1035945575865442438),(558,130855374028969),(567,106114214781085),(569,980551274420851867922324815938),(578,127006747730084),(579,12545173217901650812948),(580,110514207531161),(581,139103791775908),(582,139101375635620),(583,15053020595190753755202),(585,112709740839044),(587,8707908162161353261224),(588,113809252466820),(590,972894627769270419),(591,120406322233476),(592,76170517971993845298725020),(593,27381252195),(594,42041865953990941521821710269627416696),(599,1139510222869733524),(600,9298028308494352875550),(617,1117014217448464504),(618,1139532215585505332),(620,14765719759),(650,9224480046622621188243),(651,981902380739747986),(653,1139531664286097558),(675,999917878962077846),(678,118211393167510),(682,118210990170247),(687,16711868617),(689,16711868569),(693,810733705034899477),(699,8781695141206178537647),(702,1315084628981489668),(703,96768366002312),(705,14899970255),(713,118211795869897),(721,118761216073925),(735,139102516584605),(740,74357498236005666696560806),(742,136902620266568),(744,110513200767111),(762,8228175710558555930648),(766,20737630312),(781,106115691282591),(786,864774699862695960),(787,1076488417469587590),(788,1062976519612530855),(789,118758464233607),(794,139100369002649),(796,119860794556553),(797,4990062091780815740251610734182534),(808,136905708331224),(811,8191223658023794983062),(815,1062977070912110799),(818,423386195406520328),(821,136902687924377),(822,12544488600941986750489),(823,837764099362381959),(825,9335092949372611600541),(826,127006747828393),(827,3991977687542609296293890848450006720660520964),(828,130857722839185),(829,1040435979809554582),(831,200118431744044),(844,1648386740299874350),(848,131407076245678),(858,7748766872050519959116362566647870),(861,235303676428338),(873,76473081441260434231820456),(884,136903694672041),(886,9076622342513382047892),(888,11363433064927097757716),(889,7084207323526202368121),(890,106114684543133),(892,12483698857),(893,5132063706318714975755373319200792),(897,138555311210687),(899,7416428880081804624008),(901,139100905914525),(910,981897982156251301),(913,9150287705672744869909),(916,103915996954781),(917,572004985123282975),(923,22972247214609227875139588),(924,1751936540138848260),(925,106115557138606),(926,1787965337157812228),(927,106115489980583),(928,1878028534149185555),(929,1823994134176776196),(930,1842008532686258180),(931,7748447747163028619411),(932,279253417023799316),(933,3800452665382795665449),(934,3383607),(935,3547445),(936,16711753897),(937,105015642783903),(938,4612235516961259692061),(939,12953551007),(940,42040750168889118979213424687652970520),(941,3547409),(942,129755862343813),(943,1040435979809603753),(944,702645113209921557),(945,7969916788280344510597),(946,1107986125795016852),(947,869298644079050780),(948,824254950418931862),(952,3514649),(953,3547417),(955,887255857983856660),(956,3416349),(957,12953510069),(958,3514655),(959,3547423),(960,105015844151461),(961,4685864824934183936020),(963,3219749),(964,3252517),(965,1139531664151527452),(968,3186983),(969,58035486812987758201766036),(970,70126220897290829648175254),(975,3481897),(976,1261054628464893960),(977,3547433),(978,1261048029516038151),(979,1139538264241578153),(980,999895335752163482),(981,1819512527466643500),(983,12953551031),(984,32038895664264827462058000),(986,9150301217023463555192),(987,815235655193903188),(989,2531609),(991,869299194304995473),(992,2548009),(996,3547447),(997,120960709206217),(998,106114684649631),(999,11364333881070241357844),(1000,139101174472878),(1001,9335178522162235408436),(1002,9076843046387410395302),(1003,311992928795602618697247981598),(1004,127557107785892),(1005,16980312269),(1007,11400380605617169367072),(1009,3547457),(1010,139100905971886),(1011,1117011465515278456),(1012,3252549),(1014,382843353869525012),(1016,117111478493331),(1017,3837386691975114702886),(1018,3252551),(1019,14765719697),(1020,3318087),(1021,42041865934182086655867883548243361912),(1023,954875284611965065),(1024,3481929),(1025,3514697),(1027,80273342496875),(1028,106115624247441),(1029,14610298737421724516418),(1030,229256362475570),(1031,16712007895),(1032,106115490046097),(1033,9150589483137300160632),(1036,1139538264241840324),(1037,14765645983),(1039,3514709),(1041,3800443658184346378260),(1045,31435871731111197359398950),(1047,1062963875161702575),(1048,9335047910626820530345),(1051,3394583751266958254100),(1053,74959156884871126444580929),(1054,74959230527714089452642324),(1055,9150337241971252297848),(1056,900800198816596040),(1057,1139548157161939118),(1058,954843394345042004),(1059,864771401797632064),(1060,1134987379439861884),(1061,80273342496894),(1062,3383655),(1064,3481959),(1065,9076770979996205637767),(1066,544992733207871526),(1069,8701995603821999145087872115351572),(1070,2990405),(1071,1652857348336697348),(1072,963850593599782998),(1073,959366238379032733),(1074,819735405523927094),(1075,93997893576640946013151252),(1076,1035908187637710950),(1077,684627416702812184),(1078,810728206269186100),(1079,657604719426961424),(1082,900803498021822473),(1086,127007083143303),(1087,51177427936563469212387987541813526534),(1088,972894631460675720),(1089,14295834760),(1090,1117012568181407864),(1091,3416445),(1092,13490135173),(1093,139103388901540),(1095,3383679),(1096,887309742174822532),(1097,936845489248239625),(1103,756683907134595081),(1107,16980082875),(1108,9150409303414520447096),(1112,5132063715086637315819705837224084),(1113,32039854998555396720312336),(1119,1040449724912705683),(1124,118210990121095),(1125,1396151622304153631),(1131,959367336615452819),(1136,1139529467276435661),(1141,9335115471769868869828),(1142,8560329705973257527462),(1148,63475357754257671850197139),(1156,972894631259308180),(1157,711649014467035166),(1163,1261030437329993735),(1167,968374537145360519),(1168,127005338443912),(1169,139104127238318),(1171,70125519857959036698042532),(1172,16980336853),(1173,120960709157065),(1174,66498890031610683836121220),(1175,6235688627930359955582),(1176,9335115477817450897565),(1177,9076770979995400183955),(1178,923346238124040346),(1179,16980025501),(1183,995412079304810628),(1184,188570405363762),(1190,122060086575261),(1196,9297920205609078169724),(1197,76472675594872015193186460),(1203,138550545686580),(1208,1035937876733272169),(1209,1396185707164639263),(1215,70126036420842894237401220),(1220,4464580473187864035348),(1226,4464580486932766040089),(1231,117110136447123),(1232,136905708208297),(1233,337598492872013224181001323125439872802841),(1234,990910129817165977),(1236,972894630990479507),(1237,8486403092793753395252),(1241,1116972980930379896),(1245,824258248953725061),(1250,99135754491495030840434713),(1256,382843356084150297),(1262,8560307180278673342613),(1267,17613609726801645310645872814238875652),(1272,1044953874296258756),(1274,972894627769155717),(1276,106115020087441),(1280,1121514518809403542),(1281,779213455781740692),(1282,12953534641),(1283,3468379737510031597576),(1284,11363577188362450542617),(1285,1535760461839351828),(1286,3383639),(1287,9113736524087724253348),(1288,2547993),(1289,154485544902706),(1290,2287643992258695602196),(1292,16980123831),(1294,16980590812),(1295,16980345051),(1296,66498963570875804693971084),(1297,2810137),(1298,1004414879169675294),(1299,170428463505461),(1300,6936791010669057171596),(1301,7969952822025367494789),(1302,11363464594523139842073),(1303,130304208502836),(1304,139104798736604),(1305,12953510045),(1306,119307280253000),(1307,119305065267224),(1308,990909030104211609),(1309,136904835055688),(1310,136903694205000),(1311,8043748802220925706372),(1312,188571948974100),(1313,3468379745758919294996),(1314,2548021),(1315,3837386685926122905607),(1316,3416405),(1319,1062973770363863209),(1320,74357498236005668642955430),(1321,1337598229742911508),(1322,1535760461839237140),(1323,12953452607),(1324,977386682523910208),(1325,106114684657829),(1326,11363757329598631878676),(1327,2629943),(1328,106114684592287),(1329,106115355779241),(1330,12953551017),(1331,14765719753),(1332,1387138925356941332),(1333,136905774579798),(1334,9150274193224595308596),(1335,16980345020),(1336,689132665060360244),(1337,121509860581523),(1338,2040023),(1339,76473782525558394936655892),(1340,16711876791),(1341,103366241001619),(1342,117110606307475),(1343,1139548159443738805),(1344,3088693),(1345,120960709206164),(1347,1040450274668888260),(1348,16711868629),(1349,9335025395928627650708),(1350,1139532214645030940),(1351,9334903780586948034588),(1352,3416373),(1353,16980222140),(1354,139101979771037),(1355,139101979844796),(1356,1139511323186667668),(1357,7822338331541218074789),(1358,16980123805),(1359,16912425025),(1360,626472924218527541036272124073),(1361,16711876777),(1362,972895730300870806),(1363,139104194724048),(1364,7969961814377993781383),(1365,1139532766012637389),(1366,139104194724016),(1367,860291444891771038),(1369,131407076188334),(1370,119860794368133),(1371,12953567401),(1372,1139538263033618601),(1374,968358042658701342),(1375,968374537145335958),(1376,689133764974985270),(1377,905329639316308104),(1378,139101174366365),(1379,972894631594893460),(1380,11437553318590417354790),(1381,12102005421855090458632),(1382,9298028311793223303196),(1383,1044959372659728548),(1384,9076816018191838306482),(1385,12544848947193070714965),(1386,4685941425714160590910),(1387,1387141674270367780),(1388,136901345747029),(1389,1396149973036736550),(1390,103366241173677),(1392,122060556402895),(1393,9224412492627606724791),(1394,3514711),(1395,20871569478),(1396,391851652166090760),(1398,959382732328190084),(1399,127558517030949),(1400,1121512868871053481),(1401,106114684666013),(1402,127558517104836),(1403,106114683756605),(1404,170980367065158),(1406,130857454403693),(1407,71939646596761015184359593),(1408,810733700538114069),(1409,103366375415972),(1410,15975348768584749072392),(1411,1040433780048076967),(1412,11363577185613537116185),(1413,103366375415981),(1414,886458763938104537795170590758),(1415,99135754459968184181399577),(1416,3394583731475480477713),(1417,118760746066073),(1418,75566055071195379098968221),(1419,139103792021668),(1420,7379400237759766667285),(1421,103366375415941),(1422,99517749108884),(1424,38386530966984125631946777),(1425,180871810457608),(1426,31435207585274149434720264),(1427,83571004416024),(1428,1139538264241578148),(1429,2793753),(1430,1396185707164516383),(1431,2810165),(1432,391851652635893780),(1433,391851654179602470),(1434,99135754491495030974521361),(1435,414377897109954580),(1436,154487558414356),(1437,1121524414615560345),(1438,1071984270166646959),(1439,9224227824150620070042),(1440,1396151622304055327),(1441,1265540635704983572),(1442,170427993727014),(1443,1044959372659425413),(1444,7674638263315883761806),(1445,1107989974219931699),(1446,1139511323186667673),(1447,3800421132485601165320),(1448,120960574963913),(1450,127557308907693),(1451,8117553784115361456276),(1452,3800421132486674948116),(1453,1950092727203282982),(1454,93393430666833631425798164),(1455,8191327264458348617881),(1456,1108009767241474203),(1457,16711925961),(1458,113260906021007),(1459,9076694401208206639236),(1460,3210048754887929774118),(1461,76169411045732989051043988),(1462,99517748904069),(1463,279256165937225748),(1464,16712007881),(1465,139102986444981),(1466,8191196642473344655502),(1467,38386604821515515600355359),(1468,130857454641328),(1469,113260906135695),(1470,89464347903039054343880729),(1471,2040009),(1472,2040054),(1473,2039991),(1474,12618144960200697258015),(1475,1035927981732978822),(1476,16711753823),(1477,1531292598487195668),(1478,1531292598487195673),(1479,139100369068205),(1480,12953567407),(1481,16712122581),(1482,2040039),(1483,105565935476894),(1484,136904701427878),(1485,9076770979996205965510),(1486,1108005919353659590),(1488,9150553435095270719608),(1489,1116958684661604383),(1490,423388948346871828),(1491,900799093062967305),(1492,869298644079460476),(1493,465521675651793341274494484620),(1494,12953493677),(1495,3394583733124747919368),(1496,1107994922022486151),(1497,314470321470415540720478142508),(1498,1044953874296242312),(1499,16712122569),(1500,626472621433219885376301604914),(1501,8486452634044358377606),(1502,307041169708493860410606764060),(1503,972877037260972165),(1504,2040024),(1505,2039961),(1506,9297983259302731743356),(1507,262469585601320999558234677273),(1508,139102718107849),(1509,3136239256746529628185),(1510,14899937487),(1511,118761685909663),(1512,14497276111),(1513,122060489293981),(1514,120411020517533),(1515,1135024764445753439),(1516,16711999704),(1517,118757524684933),(1518,106115624198311),(1519,9335169481423849062424),(1520,1135043454063018049),(1522,83571273310232),(1523,15973556400),(1524,1134990677504892952),(1525,954878033391034500),(1526,75564874335441879278280861),(1527,1108007568553975958),(1528,103366240837765),(1529,8117414171977157157012),(1530,8523251546600475107475),(1531,138548666638360),(1532,1035937873579024425),(1533,16980590780),(1534,118207768871048),(1535,1135023662853726292),(1536,963883583378350231),(1537,138550679904310),(1538,139101174407316),(1539,841874186793285181288087486549),(1540,9076843046387410083975),(1541,990910679237648543),(1542,972894630118334617),(1543,124807187701924),(1544,124806717800596),(1546,968391031027835033),(1547,139101174407337),(1548,986407080079966358),(1549,129756332302511),(1550,127008023036070),(1551,99135754491495030840434705),(1552,93703115083724627141632025),(1553,9076622340863510519943),(1554,138004548583588),(1555,1567320846287626268),(1556,31132127499062362874519560),(1557,130855843791021),(1558,8191210148874180280465),(1559,1116998269227999352),(1560,15839338672),(1561,9298023808193663434908),(1562,136347831435329),(1563,1108016912255041711),(1564,1107986125795221654),(1565,9335183005420965167254),(1566,1040435979809628310),(1567,138551351042169),(1568,99517748945029),(1569,999899734335545494),(1570,855784546394038422),(1571,136899466543252),(1572,136352327770232),(1573,74355690216367624021074070),(1574,2398346975800010727444),(1575,4612109404626821226525),(1576,954848893111279751),(1577,1121500773102297223),(1578,16711606425),(1579,1139529467276443796),(1582,4612068841440090988564),(1583,16980566236),(1584,1062977069167222960),(1585,1135006070667681844),(1586,1531292598487392285),(1587,1135011022027219100),(1588,1108016365787996358),(1589,106115154436246),(1590,995412079304810661),(1591,7969952822021810364549),(1592,1112507869511753861),(1593,1540287703718486089),(1595,13873086560494963662889),(1596,1139540462862368932),(1597,7896021713497137275014),(1598,1121500773102297238),(1599,16712007863),(1600,869294245831483545),(1602,3691784822939593339900415862816788),(1603,93698687811147172499873813),(1604,860283745827127432),(1605,103366241173637),(1606,229265019519026),(1607,229253879201812),(1608,11437850623793909129269),(1609,64079746868077093224218708),(1610,9261373529272213880982),(1611,262727232429022607188950713577309330415636),(1612,170428463505427),(1613,74961333785352945877303326),(1614,4464580466589988864008),(1615,12544200348019940556805),(1616,869299739899117598),(1617,32071195364870923729119956854810812436),(1618,229254349103124),(1620,139102986404027),(1621,887303695062114436),(1622,108202698242201285109932073),(1623,7342691402145879203860),(1624,981897982156210240),(1625,1396146124410396679),(1626,119860593524862),(1627,186931808477204),(1629,9150553421901131186296),(1630,1261048029985841169),(1631,1139547059999326328),(1632,10921215642751927107592),(1633,188022326894599),(1634,1544873771751088148),(1635,103366375415956),(1636,1139542110049312935),(1637,886458763716739087169086742566),(1638,9298127387684947132540),(1639,170427993694255),(1640,9335174025162765533384),(1642,3088665),(1643,544992731664162824),(1644,7121289985950399578142),(1645,5132063699066340649687215700877362),(1646,1139516820879220900),(1647,9335043399330074755220),(1648,99135754491495030974652441),(1649,108312969494662),(1650,10330505466592283009044),(1652,76170185763930494244798588),(1654,74356870862035935812698271),(1655,106114751381520),(1656,3136252770294190981140),(1657,139102986248356),(1658,9335169514962242756728),(1659,9076843046387410460847),(1660,981902380337037398),(1661,614085362838499057492575682680),(1662,972894630990749843),(1663,959372835784401053),(1664,89464348038150891455676424),(1666,106115624304785),(1667,38385424085766964454301704),(1670,9150566960191495544952),(1671,1117012568382709880),(1673,188023401275465),(1674,9150584980637855940760),(1676,18858360919),(1677,2287643984012358393864),(1678,12953550993),(1679,936844939492442252),(1680,959376134184804486),(1682,8560262142083443769477),(1683,7969952822025031950483),(1684,8191327264457543311495),(1685,8523395679932774531204),(1686,2941209),(1687,936844940431990924),(1689,990909029500231833),(1690,421967749342159459622661963987299036446724),(1692,6004316231099708694555039738429444),(1693,936845489248256133),(1694,423386195876323348),(1695,62871669684270893469147278),(1696,122060287893705),(1697,118761148981407),(1698,927837191354376335),(1699,1035950524204638342),(1700,972888032578576517),(1701,1387141674270367764),(1702,4381525421418350378097667254435984),(1704,16712007833),(1705,972895729294188692),(1707,609136020532996765652469596297),(1708,108202919607636519910301769),(1709,127557309145264),(1710,1139514621720789020),(1712,74357129233564152391721113),(1713,131404995559591),(1714,972877035583185029),(1715,7785431306752970793092),(1716,1035950523265114246),(1717,609136020532996765652469596294),(1718,139102986346669),(1719,118757524668551),(1722,135805256892580),(1723,990912328840544404),(1725,127558516908205),(1727,129757943226532),(1729,117110136520837),(1730,968373436022988947),(1731,74357424264358147099312296),(1733,25300754502),(1734,16980582620),(1735,968358042658701438),(1736,99517748977797),(1737,120960574890132),(1738,89464347903039054343864345),(1739,2040021),(1740,139104060350652),(1741,129757942980784),(1742,100617462063261),(1743,67405731727066671241920652),(1744,954862087519248519),(1746,14899929289),(1747,1531276106215890964),(1748,990910679572709523),(1750,3088695),(1751,990910679573217413),(1752,8560081976655523029127),(1754,887312492832915590),(1755,1261037034869596185),(1759,8117436686676624883860),(1760,3394583732575260581908),(1761,16712122584),(1763,66527433572439),(1765,14899970193),(1766,14765719757),(1767,1044941228167471268),(1772,8560262141533687939208),(1773,206716306792489),(1775,11363577188362316300317),(1777,7674768869354344947848),(1778,8523368657784919343254),(1779,1067452079008948356),(1780,995408780232728640),(1784,16711606441),(1785,824251650810216583),(1786,1062977069301235887),(1788,170427993604115),(1791,9076798003793396162710),(1792,972894631594926276),(1793,8560239617486827618436),(1795,1315079681783144452),(1798,7932955736241568268438),(1799,1108001519562055830),(1800,1139529467276443844),(1801,1040432131183288470),(1802,959366238378950809),(1803,100617461989524),(1806,110512261243030),(1807,127556839121065),(1809,100617462030484),(1811,981901280825409620),(1812,972895729159970963),(1814,117108257226888),(1816,1040435979809603750),(1817,589329584920792349826102902918),(1819,887308094182588581),(1820,71335183664430754255143077),(1821,8707908162161957306536),(1822,105561573007481),(1823,972870438513442949),(1824,127006882062505),(1825,15089819494550180372486),(1826,981897982155882520),(1828,27716730967),(1831,1261037034802487321),(1832,792726454291046533),(1833,129757942775889),(1835,1139538264241643693),(1836,20871626839),(1837,423386197889835061),(1838,118211795820692),(1839,18858582120),(1840,544992731664162836),(1841,16712122537),(1842,16980287676),(1843,981897982155816976),(1844,74356907868128918665355417),(1845,14899847325),(1846,959366238378991749),(1847,139102651064516),(1849,999917878961578119),(1851,1040451924943102153),(1854,1697874653382606856),(1855,869295345141883030),(1856,96766755192968),(1857,544992735691186196),(1859,27918000198),(1860,16980566204),(1861,1062977070844739758),(1862,20871848040),(1864,1107989974488637606),(1865,106115422920873),(1866,10330307299411780313096),(1867,40878466961410820634091620507504132230),(1868,16711852215),(1869,117112082866324),(1870,16712007893),(1871,14295834781),(1872,16711491737),(1874,1130524467044843668),(1875,14765695177),(1876,14765596825),(1877,16980344893),(1878,1022438075987951764),(1880,252559716987521837668862312452),(1881,9076870067985174569126),(1882,130857387352233),(1883,71335183682455599869984942),(1885,1071984268623061157),(1886,136904767946806),(1887,136905774579814),(1892,13909340484717529980966),(1894,999917878961954963),(1895,139102181204144),(1896,139103791816880),(1897,70125113921483229197443096),(1898,139104060407987),(1899,954848886466486293),(1900,120960709165209),(1903,968389931113570457),(1904,549710667369995835210221011076),(1908,8560329705974398263431),(1909,11363577191111095369757),(1911,1022421581635739802),(1912,188025011888159),(1913,207264116547604),(1914,238045945298952),(1915,1139529467410686085),(1918,1072180899449401205105204060198),(1920,963883583378350217),(1921,9076870068535266394247),(1922,2150187984958800258232302042628102),(1924,9076766458802244731033),(1925,36573843430014714292641833),(1926,118757524660360),(1927,11437445230550093045801),(1928,1396172513494884393),(1929,1261024939771830280),(1930,89464348038150891925479432),(1931,117108257128581),(1932,1391641423996231705),(1933,954875284611965077),(1934,36573843430019112808931369),(1936,28412966809700321191993352),(1938,74357498236005667501957255),(1939,38085258972469627871150124),(1940,103374078517964623246032903),(1941,227056064061513),(1943,1878047778421514265),(1944,8523395679932774604953),(1945,1035941177416278159),(1947,810742502202318997),(1949,99515735515187),(1950,8117540287059636330629),(1951,572023680109568031),(1952,9076667379610442629270),(1954,1139514072100151446),(1957,139101174407344),(1958,76169447826614099730939934),(1961,27716837426),(1962,6936846554941240843252325578981394),(1963,138546988916843),(1964,11363487112520941248532),(1965,139104194527408),(1966,972891882211819716),(1967,110514207752345),(1970,1139534963693428900),(1974,119688268305299409180672066),(1979,14899814553),(1984,139101711081625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181a3c7c0771365 0x10b23ccc423044a 0x1fae11287ad952e 0x17dc34086050c06) (w 0xe9428c845b0c7a 0x27a43ac89690376 0x1aca0ddc2ab0006 0x281420d871d09e6)) (q (w 0x1d6630286030dfa 0x209e3e8869d1559 0x2812419c63d1559 0x24961fd8915914e) (w 0x1f44502869d1065 0x20ce15589250732 0x1d62492ca6304f5 0x1a045fd88a70d8a))) (q (q (w 0xe645028d9a8eb3 0x269e31e86810eb2 0x20ce15588331382 0x272a4d6ca05104d) (w 0x26b24d7c63d0eb2 0x18f43ac49ad8732 0x180c1d287ea936f 0x17dc34086d30c0a)) (q (w 0x180a3f5c63d12e2 0x222c340821d0f5a 0x29943f547ad8bee 0x209a50bc51908b6) (w 0x4ec33d48278606 0xb5c1fc4a1b8432 0xc0c3e886810d56 0x20cc22d87eb142e)))) (q (q (q (w 0x6ec155863d0a32 0x27bc4db80048377 0x26b40dd89c30006 0x27bc002863d13ca) (w 0x1eb2155c0030376 0x116c322894b104e 0x2794002863d0556 0xc28c81bb13de)) (q (w 0x196c3ac89c68377 0x250a155c003138e 0x18f453288278eb2 0xaac0028641000a) (w 0x1bec4fe48338376 0xc41983a512d2 0x23045318ed28df7 0x252e002863d119a))) (q (q (w 0xb4e49282d30d55 0x3b444a149258d02 0x24960438924935b 0x243439583eb12e9) (w 0x28144d68381124a 0xe643e880050c7a 0x190441983991296 0x252e0dd86fb000a)) (q (w 0x28144a989251395 0x1f4400286410c7a 0x20cc4a588dd0732 0xb4a492c1bb0df6) (w 0x28bc04387d114c6 0x24944ae88c31272 0x20cc1d283990e0a 0x1bec00286410c7a))))) (q (q (q (q (w 0x1b1456942d38376 0x1a045378bfb0b2e 0x260439589188df7 0x396a419c7af0eae) (w 0x24644c089258b9e 0x252e1dd861b0432 0x20ce001883313f9 0x285e4538a051e95)) (q (w 0x20ce001883312d2 0x25a44fe894b1721 0x20cc1d483a50fa2 0x18fc00248338006) (w 0x6ee0dd82d31066 0x268a169c9ef0649 0x40c169866500b2 0x165c68a432593de))) (q (q (w 0xbec052494b8b8a 0x292e1eb89189347 0x146407888b10e45 0x1d6632d87589163) (w 0x20943088c8d0e35 0x2e9429b83c90b2e 0x26021e4c1030616 0xfc1e48a4d87d6)) (q (w 0xf260dd800313de 0xb4c48c83931301 0xc0dd83c90b9e 0xe4e2818ece85a7) (w 0xaac1e4c399140a 0x2462155c003138e 0x6ec580878305ea 0xc1d283ab11f6)))) (q (q (q (w 0x270217ac00313fa 0x2a1632082570da6 0x1428c8323136e 0x2ac63ac895c936f) (w 0x2924002863d0df5 0x2fa37dc537104a 0x17dc72b88a70c36 0x190431e89c1121a)) (q (w 0x2ac437d85cf0eb2 0x144d78005136e 0x2a144d380048df7 0x1428c86fb074a) (w 0x1431e88268df7 0x4442048278df6 0x13d44d3c013001a 0x1a0453786b30b4e))) (q (q (w 0x209c18187590412 0x2822413c0050c7a 0x289a2becb090afa 0x219c5e38b0906f2) (w 0xc2c19e80e116ba 0x1ddc242437992da 0x2c24513820b039a 0x219c1bc896d13da)) (q (w 0x3840dd89f716ba 0x209c1554379867a 0x18f450289ac890b 0xe4c4ae4777800a) (w 0x20b43a78a09104f 0xe4c4ba49ad8a6e 0x26b64d689af9432 0x3724dbc3931381)))))) (q (q (q (q (q (w 0x3840028bc70ce2 0x1a744db8827067a 0x18f439086810d56 0x3764d689af000a) (w 0x372413c7bb065d 0xdd43e8877714c6 0x37637d83a50732 0x1ef45068f53053d)) (q (w 0xa7e1858a090f72 0x298c3bbc3931395 0x3741cc86fb12a6 0x3760dd82ab090a) (w 0x14643698b4f13d1 0x40c036825708b6 0xc06e89690376 0xb4c19289e88557))) (q (q (w 0x29340dd800305ea 0xc4b482ab129e 0x118c2308a428557 0x2032169c0050cca) (w 0x289c3e188670ce2 0xc2c16987270e42 0xbd619e80e10206 0x1eb4355869d0fa1)) (q (w 0x258c5178303064b 0xc92242c63d0e0a 0xfac181897b0d02 0x1431e8519064b) (w 0x116c00287eb0c7e 0x1fac24282f50a32 0x146415580050c7e 0xaae06e845b0376)))) (q (q (q (w 0x1d2c391867313d1 0x57c28c845b0cca 0x165c59c42f580da 0x171445885eb02d2) (w 0x146422d857905ea 0x1b4001815f0a66 0xfca17ac1bb01ba 0xe941108219122a)) (q (w 0xaac17a898119ba 0x86c49342f58006 0x253c01f863d07d7 0x37422d851905ea) (w 0xc4f782ab074a 0x14641f587ea85eb 0x1431e83a508b6 0xaae06e82ab05ea))) (q (q (w 0x1214081837905a5 0x20cc00287eb0c7e 0x146406e845b0556 0x18f419241bb8376) (w 0x116c3f5863f0376 0x1464419800501ba 0xcf4070829e8377 0xe941f5429f8206)) (q (w 0x1431e87eb0376 0x146406e845b1066 0x1bf434d8cb081bb 0xa9c54b8bfb0d56) (w 0x181424b8603055a 0x19044c886810bee 0x2c4a0ddc63d04ae 0x6ec49e898b14b2))))) (q (q (q (q (w 0xc4cb88c7000a 0x110c03742ab81ba 0x229c37c839280df 0x262c00281bb127a) (w 0xb4e06e8003132e 0x116c31f87ad1321 0x24f431e851905a6 0xc4cb80050376)) (q (w 0x165c58842d381ba 0x1bfc1cf8a1d11d2 0xe4c18286f9114a 0x262c155810301ba) (w 0x140dd893d12ae 0xb4c06e8003132e 0x12ec498895a8557 0x180c10e842d0966))) (q (q (w 0x264434085f71116 0x24f431e845b0c7e 0x265c00282ab0376 0x6ee06e85190006) (w 0xf92155c41b1031 0x13cc35442d389e6 0x1bf41498cb10d3a 0xbd63408bfb114e)) (q (w 0x1aa435584710aed 0x106c17a87e50d3a 0x26442fb8e570c06 0x18f432286411316) (w 0x11d438342f58d02 0x262c35586b31992 0x1f941ce863f05da 0x1b142fb8bfb1322)))) (q (q (q (w 0x24f410d848d0c0a 0x1431e868105ea 0x6ec00180dd132e 0x1b143d3828c8007) (w 0x6ee34d8cb481bb 0x64a146c0810f1d 0x1a7c35441938d36 0xc9615386b285eb)) (q (w 0x1af435f8e3b17f5 0x2e041bcc6590d02 0x125c192860487cb 0x1c642d786c51a1e) (w 0xc9632d86810e3e 0xfce24b82a70c09 0xaa41da83651b0d 0x17dc50e8bfb0b76))) (q (q (w 0xfcc35f86c50d9a 0xe4c28186a9059a 0xf8c4e3865b0d02 0x221223ac3e50006) (w 0x17042d78d0f05ea 0x1c2c24b86c5143a 0x196c34083250766 0x2f7c6268918864b)) (q (w 0x23ec5e581090706 0xc23a8981064a 0xc961f28969138e 0x1ae4187830d0ced) (w 0x121667b829288eb 0x5ea246c6c50dfe 0x1b143018605152e 0x15de32c868117f6))))))) (q (q (q (q (q (q (w 0x27a443f86971ab1 0x103431e864904fe 0xcbc10586090c0a 0x1d3c42688010de2) (w 0x147c4108817103a 0x1ae447d81090706 0x165c5dc85bb13fa 0x27bc5fd8a6f0d8a)) (q (w 0x16be34080031362 0x147c6d385cb1779 0x1ef4506881f0a6a 0x103420787cf0f72) (w 0x3d6443f45cb8e0a 0x2c94410805f0e9e 0x172e00185cb0a42 0xe3440d84c71109))) (q (q (w 0x89c00580311442 0x287437e868118f2 0x309c277438d8b76 0x1ac2548815106a) (w 0x9fc23584651c86 0x20a452488010a3a 0xe342068d13104a 0x27a421a85cb01e2)) (q (w 0x1b1424b863d0c92 0x1c2c50e82bb13fa 0x1c140d485bb0766 0xdd434089b113de) (w 0xf944b4894f0b5e 0x19246bf427f864a 0x190c21a8676871b 0x83c426838d13d2)))) (q (q (q (w 0x29dc40b820b041a 0x147c35c830f061a 0x27bc2cb8bb90e26 0x16bc34080031362) (w 0x2c9403282328767 0x1ae4187830d0c46 0x323c6788435109e 0x181420689e90c7a)) (q (w 0xa541568c79071a 0x287436286ff076a 0x26c44f783e30766 0x16bc1ba86810006) (w 0x9fc4b488fb0212 0x19619283e5129e 0x248a119c14102f9 0x170438b427f8dfe))) (q (q (w 0x16c0b543258d1a 0x1c6c13f871e80b7 0xed21d9c70b04ff 0x92c62543b586ca) (w 0x1a3c14d8b2887cb 0x119615686088537 0xeca254c30b1dd5 0x83419343b38b76)) (q (w 0xf9636d83e489df 0xdcc07685910a2d 0x99a076c31d15c6 0xb6431d405f80be) (w 0x32aa28bc0bd0172 0x131405345918066 0x16be2ac8e76814f 0x2d7a2e0c3171cd9))))) (q (q (q (q (w 0xc5c62045cb8aae 0x18ee2a88ef68c47 0x1ba338c65b0fb1 0x1b6c67b406f8ca6) (w 0x64e32981928ce7 0x3c521ffc3ff0e6d 0x15cc58946778c82 0x1c1e2ec8f308df7)) (q (w 0x2ea200c4011e09 0x196466840bb801e 0x145e16885168e17 0xd72160c2350581) (w 0x19543ca471381f6 0x14a42fd86ea8e43 0x16cc38b85670d82 0x1c1a2fdcb930d7a))) (q (q (w 0x126c05d47078aba 0x1cde07e87828177 0x1c2a3a5c06d02d1 0x116c385cb810d7e) (w 0x1e3e16682928f07 0x1ac23cac5190e15 0x5b23d6c4f30d3e 0x1aca3ecc1fd00d2)) (q (w 0x17d240acaa105da 0x16ec0d084d91792 0x17d65bf88cc8343 0x1c2a40cca451e1d) (w 0x207628c881b96fe 0x20ea409c5d51025 0x146406584150b2e 0xc03283e30a66)))) (q (q (q (w 0x2364001883d103a 0x204c25240cb903a 0x37450e85a70b6e 0x6c31e80cb0282) (w 0x20744f7800300ca 0x26041858cda8037 0xc03289690036 0x32bc15e401b903a)) (q (w 0x138460040dd8912 0x129675a8e410e42 0x12944f48cc518e5 0x173c29980dd138e) (w 0x1cac03280cb1302 0x25a400d891913fa 0x3b4149401b903a 0x395c3f2848d0ea6))) (q (q (w 0xc5c2fb86db07ca 0x23ec38287fa8197 0x23640f981f91232 0xa4c3628e5681bb) (w 0xb343f288a717f6 0xe4c340865b0d52 0x253a076c01b0a06 0x236406e83e599ca)) (q (w 0x192414080ca8e43 0x344c4f4838d044a 0xe443b58919141a 0xc28c85330e42) (w 0x271c4c089fd0036 0x207446c868101da 0x33cc4188cbe8197 0x31121c8c21b05c2)))))) (q (q (q (q (q (w 0x13d434f86af0f02 0x169c21688850c12 0x30ec35f8a1d0b6e 0x1f941ce83af1872) (w 0x32c31188a91e8a 0x146407686810722 0x32e40e89810036 0x5de3a98c2d02ed)) (q (w 0x146429980dd1a79 0x207400188d90036 0x32647aa87ec8723 0x59c3b5874d141a) (w 0x23641c880dd0b8e 0x26c44f785190a66 0xc06583c10036 0x207407689c713fa))) (q (q (w 0x1aa434e87e481bb 0x89421684fd152e 0x19242fb838d0c06 0x3bf440b43918d02) (w 0x8c441547219042 0x27a43f6c4350c86 0x146431a8391129e 0xc06583c10036)) (q (w 0x37407689c713fa 0x66c1b9401b903a 0x3760fc81668197 0x1bc16982c704a1) (w 0x139c65f40ed8ca6 0x21410287f701ae 0x140c16e82e7116a 0x1fee43e80ec810b)))) (q (q (q (w 0x1fce3f986b91665 0x238a40ecb191199 0x2cb2415c8c101fa 0xafa419c5cf1cb2) (w 0x23d241ac9371706 0x2dfc40e87ed0722 0xc1e0851901fa 0x20ec3c185f49077)) (q (w 0x20d449b87611056 0x1e0e032801b0a32 0x14643c180f90e15 0x20d621b896c8f07) (w 0x16dc65f88131799 0x17ac27e88129077 0x20ee41d883d8be2 0x1df43ee81ad039d))) (q (q (w 0x6b60f787c70e9a 0x27a43fd8cbf1d51 0x2140d68b2d0462 0xcf42e789c7129e) (w 0x204c2f64085879a 0x40c49b8968835b 0x1e0c00d88d90e46 0x28742f08c42839f)) (q (w 0x2c7419a8c3b0fca 0x1f7618b86231152 0x20a43e488511995 0x171c1af47fb905a) (w 0x291c39087fb18e6 0x26041e0823115aa 0x190c21a89fd0fba 0x20ec49b89e911f6))))) (q (q (q (q (w 0x3c428c80650722 0x253c4d889ef0036 0x1e0c5ef800308b6 0x3d121afc1cf02be) (w 0x1aa445482cd0fca 0xe4c44485031302 0x271c51a80850cb6 0x27f449b88fb0d02)) (q (w 0x32fc27a86ae810b 0x30ec1f68a1d05ba 0x2c7419a88a906ea 0x1c8634083170c46) (w 0x1c844c082311065 0x214444a86b50d26 0x20b44148ae50fc6 0x27a4321843518e6))) (q (q (w 0xf0c042845b0722 0x23ec0f789fd0b9e 0x6c0788519126e 0xd7c48c81cf129e) (w 0x19600180650f06 0x15c437186bd0fa5 0x18f42b585bb0e0a 0x19400d8103062a)) (q (w 0x1c145178814810b 0x15ac1d985bb0a32 0x40c18a863d010a 0x100a042c01b00ca) (w 0x15c40d088dd0e56 0x20520d0c8c30ad6 0x6940d083b30d02 0x235406d863d18fe)))) (q (q (q (w 0x146400185bb010a 0x19ac00d856b00ca 0x19456c879500ca 0x6862dd8cf4810b) (w 0x9ac67980391151 0x27f20d2c5bb0a36 0x68448c81cf8e56 0x42447d81a51302)) (q (w 0x6c08188d900ca 0x6860428969010a 0x19400d80f1095d 0x18d403241a58342) (w 0x68400d81a50e46 0x19044f6401b810a 0x19143bb406592a6 0x1431e83f312a6))) (q (q (w 0x21634085f70036 0x1af437e81931969 0x6962388bea8343 0xd321afc4f11815) (w 0x6ea1f9c6bf0d9a 0x68435487170b4e 0x180c1c8841b0a06 0x146403285f7010a)) (q (w 0x1a0400d80050c7a 0x17dc71c838c810b 0xc39980848343 0x3e0446e40858036) (w 0x100e4b688350206 0x10b438e85030cbd 0xf1420a85a70b6e 0x17dc1c68603043a)))))))) (q (q (q (q (q (q (q (w 0xf8c002863d0a32 0x1a04042801b0006 0x11c60a8884a878b 0xd9c2728b7503d2) (w 0x1d4c35084e9114e 0x2ae435482ed0df2 0x272c281875d0726 0x165c59b41e98d02)) (q (w 0x12240fa841511ba 0xbb455988b90766 0x140c1c986a9060a 0xc1f1891d1396) (w 0x27b431f81e90d02 0x1431e8085078a 0x100c4e541e98036 0x144f6863f03d2))) (q (q (w 0x23720f4c3c50036 0xecc24488ff1796 0xe4c35482ed1566 0x1a044e589850a06) (w 0xc0f489ed0c7e 0x1431e8085078a 0x6c00187330036 0xe00d8003071e)) (q (w 0x7a645d84311531 0xece3f28ca90525 0x2bfa1e2c0131215 0xa3c34e89211e02) (w 0x4c006840a8807 0x1b145fd88310022 0x33cc44585a70b6e 0xe04280030436)))) (q (q (q (w 0x29ba042c6fd0e2d 0x105632486810342 0x122608b850f1515 0x2d1c257c0350a61) (w 0xbec06a451b8856 0x75455a80d28c6b 0x2d40f341d58322 0x16dc713465f8bb6)) (q (w 0x1934567466b8b4e 0x1094304471d8bee 0xb2414947218d1a 0x91436d8e968ebb) (w 0x16cc2dd88f08eef 0x1e562ea8d148f07 0xca20eac09303a9 0xc1c35847d3861a))) (q (q (w 0x4400984048fbb 0x34a3f1c42b084a 0x13643f140d38162 0x10242028e108ff7) (w 0x13f4008800d0026 0x16cc2f884d91252 0x86433d48158ad2 0x20c659d86ea8cf7)) (q (w 0x1eee0b387bb1a95 0xc2c320823110a9 0x1a0432481a09077 0x213e07d8d3c8343) (w 0x289a32ac6551559 0xfe242ac3cd15f2 0x1a74149487f940a 0x22c676486e09117))))) (q (q (q (q (w 0x248645a8069138d 0x248e144828b07c1 0x44204812f0a5d 0x1a343f18013001a) (w 0x209e413816c924f 0x1f8a494cb2308d9 0x24c650e826b0dfa 0x213a418c56f1061)) (q (w 0x1f3a427c5cf03d6 0x1aba4adc52f01e2 0x13d42c189ad89ca 0x182479b852e935f) (w 0x1f44502882e936f 0x288627a882f8732 0x1b1c37e89b70fc6 0x366438b83a90d8a))) (q (q (w 0x271a517c6810b66 0x205446e43e587ca 0x256c206846b00da 0x21ec43c874f1006) (w 0x27b44e584350dc2 0x10544b8896d12a6 0x16cc50e86c716a2 0x1b440a88c69487)) (q (w 0x200c4ad840d08d6 0x1b8443d88790e9e 0x24f44c8898b086a 0x25c4521873312ae) (w 0x28743638b51082a 0x297c787495b8b66 0xf0c0fa898107da 0xb2448c88b50696)))) (q (q (q (w 0x6b416e82c705e6 0x109434f84f50d5e 0xdd44db82930fc6 0x290e4cb8969129e) (w 0xaa439089af1109 0x27f44f48a43055a 0x1b1c37f86fd12b6 0x105476a86bd0d8a)) (q (w 0x16cc3408a1d14de 0x17fc19b4415945e 0x1f8c27a869f0d52 0xdba2ffc6c70a5e) (w 0x31e43b789ed081a 0x3c4198816d071a 0x7e4322806d0bfe 0x254c46e89cb0766))) (q (q (w 0x3b546b6878b1336 0x29bc1d286fd0d02 0x28743638b511472 0x149c26c478b8b66) (w 0xcc43908c791962 0x1e2c39983b30bfe 0x1b143408ed51ada 0x287453783a50dfa)) (q (w 0xdba390c5b3082a 0x1dbc4f4840d0c7a 0xf941c68c790c0a 0x1b42ff80f10662) (w 0x23644e383b303f2 0x1c844a7899711f6 0x1bf41d28a3916a2 0x29bc76a86c50d8e)))))) (q (q (q (q (q (w 0x16cc6b68681143a 0x9fa1b7c4150b7e 0x37d4149427f8fa2 0x1b1437f87a70df2) (w 0x1f421f2c65d0d02 0x32f220ac3031bea 0x3ec6a545ff83ee 0x1c862e788548df3)) (q (w 0x24c23c5c6a30bd9 0x1e9e2d98a1d07ca 0x8c43f9436f86de 0x8c421a87f290ab) (w 0x256e360852e8fe7 0x29e24d7c0df025d 0x2d0c3a54a2f8ade 0x1f8c49388ea9487))) (q (q (w 0x4420448eb8b66 0x122414886c7064a 0x16cc3f188eb1c22 0xdbe2fd836e864b) (w 0x14e2244c4fd1c4d 0x1dac09b8a0d085e 0x23ae68d816b0452 0x3c821d9cd6d0765)) (q (w 0x190c3f949278b9e 0x291e38589d28fe7 0x19146ed836310e1 0xe9450b4363886a) (w 0x26f41b1895f142f 0xdbc00189d7128a 0xe461c886d286c7 0xd8c369ca1912ed)))) (q (q (q (w 0xdbc4e98391139e 0x1ccc4eb43638006 0xd8c526c98d0723 0xd8e001836f13a6) (w 0x36342bb8a210cd5 0xd8c1b780030d02 0x1b4493890e9443 0x1b8c2ba88cf03ca)) (q (w 0x10d41bc83b506ce 0x13944e787e50526 0xaa434d82cd09d2 0x275c27a86b30d52) (w 0x36342bb85bb0cd6 0x25144de86810cb2 0xc510898d06c6 0x214713436386de))) (q (q (w 0x82435984f50cd6 0xc340865d0606 0xc526836f06c6 0xdbc0018a4706de) (w 0xd8e17887d0810b 0x2141e4c3c90eb1 0xe445bf89d28aef 0xdbc0018577131a)) (q (w 0xbcc69f4085810a 0x194c16942f38512 0x3541598d3e85a7 0xea41d2849686df) (w 0x1a0450e8a6f0d8a 0x125e05b8d3e8723 0x38c22bbcd5d151d 0x5045a54927849e))))) (q (q (q (q (w 0x2cc1794a2187ae 0x21c331848285e7 0x29360dd86b0948f 0x296607f80f30e89) (w 0x11c23cbc7f90f2d 0x3420444718296 0x27b431f89ca8ff3 0x258c31f895c94bf)) (q (w 0x2a1621a8b0e94ef 0x380a232c465136d 0x103463c49b78246 0x120c02584789517) (w 0x29c653888dc951f 0x24ba54bc12d10d5 0x2f6c0be892f8226 0x2a860f5816a9533))) (q (q (w 0x201a556c3d1167d 0x2ac6008800d0026 0x264a559ce0f0a91 0x2ae67ab87331432) (w 0x27ba55dce7d0dc1 0x31a255cca751572 0x16dc5584ad38d36 0x1f8c2944ab18b4e)) (q (w 0x276c55c89f695b3 0x1a8475d49db92fa 0x2ae6144849109f6 0x14a2115c22b13cd) (w 0x27224dbc531136e 0x19fa4f3c9d51106 0x133429a44ad895a 0x18c402b8250899b)))) (q (q (q (w 0xe5450245358c66 0x19fe5d687570f9a 0x16841788afd0e1d 0xcd447d83750e76) (w 0xc246038c810c92 0x1cac06789e912d2 0x265c1e686ef0fda 0x292400d89fb0e62)) (q (w 0x1fb67788825110e 0x86c307844f12d1 0x13d42018dcf13d2 0x1aac35883e1056a) (w 0xfe41fd863d06ca 0x1fb44a78303007e 0x265c44a872d0d26 0x3bc4398882515ca))) (q (q (w 0x27bc48c83cd0b9e 0x2604377853308b6 0x216a00dc01b13f6 0x319201fc771103e) (w 0x2f72307c1091416 0x169c50f42cf859e 0x216e04289cc8fdb 0x2272505c1f71575)) (q (w 0xd4a56fc1fd03e6 0xea438f405780ae 0x11042a246898d12 0x2be62eb858295d7) (w 0x2baa57dc4e10d5d 0x1022575c5d70ab2 0x2bac6948ecd1a4a 0x1b742ac84f10882))))))) (q (q (q (q (q (q (w 0xbc05244418bae 0x250a0e3c1c7038a 0x1b82278c89f10ea 0x350243bc79f10ee) (w 0x3c4a44fc5590bae 0x28fc5434afd80ce 0x4c006822d080a 0x39a257fc5590022)) (q (w 0xc7134b0f8dba 0x2340bf4b1399f2 0x36b456d4b19826a 0x2c645e8800c963f) (w 0x15746a68147027a 0x2c662d385bb0b6e 0x2c8e26b801108a9 0x8c443d83cd16b5))) (q (q (w 0x8c6ed830b157a 0x3465a83bd045a 0x16dc65f84d5134e 0x122476c4abd8b4e) (w 0x15742f585d309b2 0x12dc2598c788913 0xc9c084820b050a 0xdd41d5830b1a96)) (q (w 0x1b8443d874f14de 0x22123f5c7eb09b2 0x3b642b187eb09fa 0x15742f585d309b2) (w 0x13f401147eb8912 0x3b6426c8a190fd6 0x8e2ae85eb0ba6 0x8c3f5c4fd0121)))) (q (q (q (w 0x3b642f584d90ba6 0x13fc58cc55d1632 0x174c26c8ed90122 0x1464011855d0bd6) (w 0x151436c8abc8047 0x4c20384091dc2 0x13dc2f18ab50022 0x2ad62d385b70aba)) (q (w 0xa1432281091d05 0x175c65f89a7077a 0x165c2b1855d0bde 0x2af62d385bb0b6e) (w 0x158c50c8ab51631 0x135255ac0230a32 0x2ad42f78abd0bae 0x2c62011c55d0046))) (q (q (w 0x16cc33585d70642 0x122255ac0230aba 0x8e0118ab5102a 0x8a190c5d70641) (w 0x30640094023942e 0x368409a816f08aa 0x157440a857f0caa 0xb5c56282cf182e)) (q (w 0x5be01182eb07f2 0xb5c16786c51d65 0x355c38b82eb07f2 0x4f478685131462) (w 0x3b6447084b7026a 0x157460b816f0b6e 0x5be01182eb158a 0x1f0c0848a911a95))))) (q (q (q (q (w 0x315c1858341108a 0x2194204801510da 0x5bc0bc8d6f027a 0x2b1460b855d1432) (w 0xfe41dd83fb06ea 0x38fa0b7c02305d6 0xbac167816f1ca2 0x29920b7c0230aba)) (q (w 0x2f44011816f0fa2 0x10147af40238aba 0x340098011147e 0x1fb40118bc9113e) (w 0x17646d240238aba 0x12262ec815882df 0x325232ac65b0901 0x299638b886d8d7a))) (q (q (w 0x101255ac00902b1 0x1be255ec157029e 0x640b346f98716 0xea430d401982d6) (w 0x2b163f18e008753 0xe242774b19934e 0x8946088b4689df 0x2a0e0958a82964b)) (q (w 0x2ca620384090a89 0x25da59dc7331095 0x263a59fc9790006 0xe5c1fa4b43800a) (w 0x171e2e38c729697 0x12ce24884b31d6d 0x3745a7cf2b0ed5 0x2144b040dd81f6)))) (q (q (q (w 0x2d6e340838c96a7 0x152a5aec5b50391 0x1b740a485cb1ad2 0x18222e5c5570a16) (w 0x1904370468d8d1a 0x2dd632d8ace96bf 0x21925cfc4d708a9 0x2cbc29c4bb99706)) (q (w 0x2ef62da8530965f 0x17aa5e3c4b50bd5 0x2f7e2e98bcb8b4a 0x2a92541c5b51505) (w 0x1d0a552c55d0286 0x1e825f1c0f50202 0x1e041fd4beb80da 0x15442944c0187ea))) (q (q (w 0x304e2da85289817 0x2ea5dec5691779 0x175c0b040bb8bb6 0x5862e981609833) (w 0x1cc4613c08513f5 0x30ee1218272985b 0x2182620c1230a59 0x2182621c1110242)) (q (w 0x5d2622c13b028a 0x1fc4304c4b823a 0x289c0874c4d80ea 0x43e19e80e11932) (w 0x2dc2597cb2f1411 0x32d251dc45b1476 0x183a5b8c4f709fe 0x86c4b6460f8716)))))) (q (q (q (q (q (w 0x316e2268ad298b3 0x19c24185071171 0xac4745450780b2 0x1942634c289054e) (w 0x28f2328c9ed1d7e 0x254c4fe86510fe6 0x28f654489e28ca3 0x28f43288a791309)) (q (w 0x275c4fe8c590ace 0x29ac3f98ebe8ca3 0x1fcc32589ec947b 0x1b94056850b13c6) (w 0x29e64a98a3d0ace 0x27b41188a5304c9 0x29e431e80f10c96 0x82c1858a3d0dca))) (q (q (w 0x2612325c95300da 0x272a325c64b1d32 0x23743258a3b9476 0x28f61188b448c97) (w 0x290a325c64b13f9 0xe42574a438616 0x294e20f8e02895f 0x34253cc65918d1)) (q (w 0x2bd226ec0d909ba 0xa9c52d4c598cb2 0x15bc0c08c71044e 0x294c56341818646) (w 0x15bc5ec8a7894a7 0x37fa52dc323044e 0x12bc52d45dd8bba 0x296e2b785b3095f)))) (q (q (q (w 0xe1a257c56f095d 0x169465a85db09ea 0x232c48e84af0b62 0xe1456b87b90e9a) (w 0x82c1858a5b13fe 0x26120c0c1811336 0x27f43258181145e 0x5f449781788303)) (q (w 0xac0bf4387827e 0x29821c3c3870246 0x159c55144af8602 0x5340a9884a8adf) (w 0x6042b789fc829b 0x212a0a9c9d70ca2 0x3c645344181843a 0x11c0ac464b81f6))) (q (q (w 0x11ec0a680df0dba 0x32d4101854d15d6 0x142c20c85a5147e 0x3ba44a942038aa6) (w 0x18f452f86450bee 0x380465a447b9396 0x142c2eb85d30fc6 0x11ec0c089528ca3)) (q (w 0x15320c0c9cb0c8a 0x80c2d28cb51b1e 0xd42a9850b0832 0x275c72e841f0f96) (w 0x9a416e83fa8407 0x21ec37044198f46 0x399454f44198832 0x60403684191336))))) (q (q (q (q (w 0x86c08c833112a6 0x80c4e5820b13ae 0xc2c4c4433182a6 0x34ac1c5898514be) (w 0x4bc4d789ff1d9a 0x19442da85b311fe 0x1066292896d01e2 0x10642a886510bd5)) (q (w 0x275c46e8331006a 0x2c8a198c20302a6 0x17ac2f785a50b62 0x363c32885471a56) (w 0x275c01a83310aae 0x2c8c2f743318406 0x19442d285471a56 0x363c10180eb0a56))) (q (q (w 0x142c2ab852d0072 0x1f8a20cc9d70662 0x34ac2a5858509be 0x1f8a23dc6d90a16) (w 0x39c368858918b6 0x297c0c086d908f6 0x39e2fc80390a16 0x60610d806d12a5)) (q (w 0x192c0f5896d19ae 0x14ac10585b511fe 0x53448e8abd130a 0x14ac05680e70072) (w 0xcc420c88dd0a5a 0x54c28582031396 0x13942a3447b93ae 0x6044b6452589c2)))) (q (q (q (w 0x1d3c40186f908d6 0x2614370887b10f2 0x23fc4ff86dd085e 0x16d462b8bef0a8e) (w 0x1034073847b0ca2 0x142c296852b015a 0x80c4e5833113ae 0x2b60a9841911ba)) (q (w 0x27b2073c06d1a01 0x154405641819e1e 0x11345cd40ad93ae 0x1b455d42038db2) (w 0x10662d88dcc8663 0x26a2235ca9902f1 0x1b0474d447b8aca 0x11ec42580530696))) (q (q (w 0x2a84078806d1396 0x864238891d06ba 0x21ec3b98221044a 0x33fc47f83170dc2) (w 0x275c0a9821b12a6 0x1cec53e884a8a8f 0x17dc10c8673124e 0x18f40328221044a)) (q (w 0x54c18b821b0a8e 0x1ddc4a9454793ae 0x272c52f86450bee 0x18f442580df08f6) (w 0x154e2fb88ec88f7 0x154c0328ac314bd 0x18f4029804700aa 0xc7438080ca80a7))))))))) (q (q (q (q (q (q (q (q (w 0x64c3418293196a 0x1b6c0ff89cb0ce6 0x19410c86450bee 0x874111815b12a6) (w 0x57c029847b0072 0x3940e040538c7a 0xe2c19740cb81be 0x88c14940e581f6)) (q (w 0x7043d5818f0576 0xc401a815b0e86 0x57c4dc89f7002e 0xc3418780e511fe) (w 0x14e4020832f0712 0x1d3c04289ff0656 0x5a44388a0d0416 0x25b4370887b0ee6))) (q (q (w 0x13746a2404193c6 0xa2415382af01a2 0x8643df82268447 0x24740f888b90446) (w 0x5a402c804108e2 0x1b8443d87731cc2 0x6d4113404180a6 0x21ec3a780e511fe)) (q (w 0x1b84105808513fe 0x32c5d5422392da 0x88c14582af1406 0x1d3c07288ff08e2) (w 0x27fc02986e110f6 0x3c410589e3010a 0x2d72065c96d0082 0x10407880cb0062)))) (q (q (q (w 0x21ec3a780e511fe 0x27fc10580530dc2 0x1064b689e3010a 0x105c4e584ed1389) (w 0x1fbc1bf8e9f129a 0x3ca439e87451072 0x14dc2e2821d12a6 0x39419388ff061e)) (q (w 0x1e8c3a78a0d1006 0x1b8443d887110f2 0x2144ff820b1372 0x1041ba896d13c6) (w 0x5c4eb81530a8e 0x57c056815b0396 0x191444189ca802f 0x56c00b823b12a6))) (q (q (w 0x54c056815f0056 0x2adc113401793ae 0x1041568219002e 0x54c4eb80ad0a8e) (w 0x16d44ad8352802f 0xc9c47f82290612 0x1e8c3a7826501ca 0x1b43228ddb10f6)) (q (w 0xac01a88831396 0x2adc4a982271c6e 0x82c1ba82ad0432 0x3024044404192da) (w 0x220c36d85f70056 0x272c31e80651a0a 0x393c6ed86e11942 0x1ef4548877110e6))))) (q (q (q (q (w 0x2144ff820b01ca 0x14e4a9833d02be 0x1b46ed8ef510f5 0x7244e580f10197) (w 0x14c47f85b51d3e 0xf3c4b689530216 0x278c04289ff0082 0x54c4eb80170ef6)) (q (w 0x143c6934017815a 0x289c57b8ad68083 0x14e18187c90e9e 0x1ac45bc85090149) (w 0x7141b582930d3a 0xeec3a480f10392 0xe2c47f85b507ee 0x38cc358415b86ea))) (q (q (w 0xe5c01e869d0447 0x3cc07f88ff1d62 0xaee11489b901f6 0xaec0b484610a71) (w 0xd0c1dd82c307ee 0x1ef43a68771144e 0x17dc0ad8ad70f72 0x27fc4e58a5f0c7e)) (q (w 0x56e31e830b010a 0x23fc3e6864b1239 0x14c416815b1d3e 0x87412b820b0606) (w 0x14ea029c96d042e 0x330c0218cd7039a 0xdf43eb8d351d62 0xb0c07980ff0712)))) (q (q (q (w 0x289c1a18a6915ae 0x21c43e4874f141a 0xc2c02986e110f6 0x27dc12b821b12da) (w 0x2144ff820b1372 0x2b44f183e313ae 0x14e0a98017130a 0x3cc07f837d0455)) (q (w 0xd0c5348ad709de 0x3ce18587c90e9e 0x220c0ff802b1bcd 0x21ec6ed89cb083e) (w 0x25b441d89ed01e6 0x27fc10589b913ee 0x35da079c953010a 0x32d4690815b8b4a))) (q (q (w 0x2a1c34184430896 0x17dc2b2841f0c06 0x18f403286451396 0x17ba15dc9530dc2) (w 0x110c48e8cb50baa 0x23fc2838a871542 0xc3674f85650a06 0x1ce225807308f9)) (q (w 0x180c186c6830619 0x19144e585f7083e 0x1dcc4a9863d00ca 0xc9e07982bb10f6) (w 0x107c28785651a4d 0x18442f86988657 0x98c13288b1199e 0x215411884391bf2)))))) (q (q (q (q (q (w 0x27b418681fe86ff 0xcac425803d06fe 0x26e4112865b083e 0x1002186c9e30416) (w 0xc344a9437f899e 0x21ec3d187730f92 0x278c19380f30576 0x180472989c4861b)) (q (w 0x29321e7c649081a 0x192445c815b0a12 0x2d720adc1ff0d06 0x17fc05288ff0746) (w 0x7fc341815b018a 0x3c41108225079e 0x36543a589ed05ba 0x82c18689cb0fe6))) (q (q (w 0x21ec3d1877312a6 0x3cc15d88791006 0x261402989e3064e 0x54c05689d7002e) (w 0x272c20f81fe802f 0x14e12b80650c8a 0x254a062c6451b29 0x2a7c4cd405380a6)) (q (w 0x278c042801701e7 0x29c200bc153015a 0x5c10580f1065e 0x278c0428a9e82b7) (w 0x38fa15dc153015a 0x2b04235430d806a 0x1d3452b8a26864f 0x23fc1c58ad70f72)))) (q (q (q (w 0x267c4b6852b0b6a 0x35bc136815d0a1e 0x2144ff820b1c5a 0xc9c19e838713c6) (w 0x15fa193c569061a 0xc9c0bc43878606 0x18ac1c343278ad2 0xc9c089884b00ea)) (q (w 0x2b44eb8569061a 0x5c46e82bb1336 0x2dc41778496861b 0x16c42d2808d196a) (w 0xac425892d0fe2 0x35bc156873b0746 0x25b45388c0d1c5a 0x266c4eb8569061a))) (q (q (w 0xc9e00b88dd0576 0x4fc560833d07c1 0xa9c156817907e2 0x15a411382890516) (w 0xac716413f8646 0x17f40ad413f827e 0x23fc158838b00a6 0x4fc01a811f044e)) (q (w 0x266c18683270646 0x27fc00b88dd0576 0x54c05689e3010a 0x129c20b401793ae) (w 0x2d6c54d81fe806b 0x2b62e98dfe80a7 0x9d209fc73513f9 0x111c54341538606))))) (q (q (q (q (w 0xa9e5358bb682b7 0x2ef215dc4211881 0x1adc3aa430d823e 0x176477043278c1e) (w 0x14ac0168aec870f 0x16d41868d6f02fe 0x10063458c60879f 0x13f4341865d0d65)) (q (w 0x10862128908882f 0x25aa230c73112d9 0xb64061446b810a 0x11c616b829285b3) (w 0x11ae2358a7512c1 0x24223dc009025d 0x1fb45e884d51b9a 0x135627a87ea892f))) (q (q (w 0xf2a26ec1eb1a0d 0x22c2bd8313007a 0x142426a8b7708ce 0x164309869509da) (w 0x8742bf872d0d62 0xb3c1e685cf05ae 0x2bcc48183f91b9e 0xc0c5c688e508de)) (q (w 0x2b945248801112a 0xc5429c88251052 0x1bac4aa856712be 0x1d4463f895d1356) (w 0x11ac377896312ca 0x29d44b08bc31186 0x31fc4aa408b8cb2 0x289420d8c588797)))) (q (q (q (w 0x1afc1e5883316c6 0x1fcc4ae8231176e 0x258c49c86590796 0x22e0458a7512c2) (w 0x1acc35882b508e1 0x2d4c63143cb86ca 0x22c4b4853308cf 0x1aa417886a088e3)) (q (w 0x151e3e08b2c8a0f 0x8aa2bdc39707ed 0x141c359457f8622 0xa8e21782a28a0f) (w 0x16261eb81551565 0x1bd43ab82f1072d 0x17f659c874a8bf3 0x25a44b68b950115))) (q (q (w 0x196c27d8d5a8117 0xbc43e889148c03 0x192e56280908c27 0x7fa328c6d918b5) (w 0x1a563f1868b8d06 0x1a660aa86dd0a9d 0x1cf216cc4e905b1 0x358202ec06300ba)) (q (w 0x14c49c46f58dba 0x257453b86450d02 0x22c39889568eab 0x125a3e0c46b0f7f) (w 0xdba3e8cb530ab2 0x359a3f5c2ef0166 0x192432847ef8102 0x20e626a85e68ca3))))))) (q (q (q (q (q (q (w 0x379242ac2b30151 0x53c1a7485f88a2 0x19e20a7c6dd063e 0x1cbc3df4679860e) (w 0x318a3dfc7d112d6 0x48c63747d18fa2 0x232e0918f3c9163 0x1f02484c30701b1)) (q (w 0x142c32547c18dbe 0x2c52325c4950922 0x3c23d49158b5a 0x174c2eb809088f7) (w 0x25ac2d988388123 0x1fb44b548398e5e 0x192c048872f1072 0x70a325c7c112d2))) (q (q (w 0x154432541c38b5a 0xcc25f842c8c97 0x132e26584cc897f 0x13360a2813b1089) (w 0xaa61b282a90eb9 0x63c1a98b6503bd 0x13c40b441df863a 0x234407d88f289e3)) (q (w 0x22823e0c9610ebb 0x217401a48398bfe 0x9601282a1095a 0xd7c150c5d50219) (w 0x109c04b84c686bf 0x147c25583fe812f 0x112c79243ff8a42 0xb5c1a944278db6)))) (q (q (q (w 0x12ae36d824b167a 0x12b618b83650669 0x38c25680e91879 0xdb45fa8cc681c7) (w 0x1b6c07186d106d2 0xa4a071c3170bee 0x38c2fb824b1af6 0xc5c06f834e895b)) (q (w 0xce242ec6db095a 0x22861108605056a 0x38c256885d0b92 0x38e18b85f70db6) (w 0x8943cc89dd16d9 0x172661f89fe895b 0x24fc301485d93f6 0x1f94340848d0e36))) (q (q (w 0x93c47680550956 0x395c18b86db084e 0x101430144ab8bee 0x17dc25684ab0d02) (w 0x272a255c0e3062e 0x275a38dc9530c8a 0x1cbc42549278e5e 0x24fe3998998925f)) (q (w 0xdc4ee84270809 0x17dc11088a10c0e 0x23b201bc0e3062e 0x17dc36d824f1762) (w 0x1cbc4d948a1862e 0x256e4248c7f11db 0x12ac07188a11096 0x12ae18b85f7095a))))) (q (q (q (q (w 0x14343f18af50021 0x1541a9836d0da2 0xa4c18b862f08a6 0x12ac2fb86731af6) (w 0x2122256c69b0db6 0x93c112801711da 0x181c5a384048c5f 0x1a0463f862e9143)) (q (w 0x18dc12788a10a32 0x12ac2fb80e3095a 0x228467186030db6 0x17dc2568637049e) (w 0x12b636d84ab01c6 0x93c20382251141 0x38c2fb86330c62 0x11e2317c6db0956))) (q (q (w 0x101c30186a30aca 0x12b42138799083e 0x38c2fb84ab0c5e 0x18c44ad81ba8957) (w 0x101c249849f091a 0x38c45082250442 0xc5c255850b0da2 0x3c92256c6db0bee)) (q (w 0x32317c6db08a2 0x1a8e20284290d36 0x124c0dd868112b5 0x1a8c3038603044a) (w 0x92c01b829315a2 0xc5c36d86370c62 0x12ac31784ad01c6 0x2b4424246378bee)))) (q (q (q (w 0x8943038429001a 0xc5c36d8037080e 0x17dc31784ad01c6 0xde2558637089a) (w 0x89400684290d19 0xde324803681c7 0x121611083af0671 0x12ae10c873b1615)) (q (w 0x2342256c1f311bd 0x251a317c8cf0006 0x3d9231bc9450006 0x1f8c301468d8442) (w 0x274c00189de8d47 0x42e08584c69143 0x8e2476c119152d 0xa0a21ec43d0f2e))) (q (q (w 0x3ec74a4283874a 0x7fc6368b5a8f2f 0x10c087495b8d02 0x362c0b383450032) (w 0x6643d87730f92 0x43e1a082390685 0x1b7470984550a95 0x15d41194239923e)) (q (w 0x16942d888848467 0x247e57383448a97 0x1b6c02782d104a1 0x13ae318813709d6) (w 0x19aa4b0c18f03c9 0x524622466b8b66 0x23b609288ec92c7 0x372a4b2c5731a85)))))) (q (q (q (q (q (w 0x4b459249ab8b76 0x27163248ad2825b 0x304a0b0c51102c1 0x15640ad4a038ace) (w 0x289636e8cec82b7 0x12aa48ac50d1229 0x286425844ab87aa 0x28be3218a848963)) (q (w 0x2aa21e5c2a90795 0x10c21e4a3f828a 0x10f635e848c8087 0x14a246c4bd0965) (w 0x190c07340538d02 0x100e144840281cf 0x27aa259c15f09e1 0xb9225ec9c90c7e))) (q (q (w 0x25ea172c21706f6 0x10a1bdc9750c7e 0x40c4b54043899e 0x97c02144f191b6) (w 0x20940b485390a6e 0x147a021c0050eda 0x2a445248a090e1a 0x219c1a183410086)) (q (w 0x54a021c1030616 0x35ec10d8e93160e 0x30fc079425f8bee 0x18f412f8003149b) (w 0x1bec5f44a5b800a 0x1bec46e4a718006 0x2612538ca7114f3 0x25b44fb89ff0086)))) (q (q (q (w 0x318a021c0e10006 0x1c9c7244a7d8006 0x1d24543c7b9150b 0x260a54bc1031612) (w 0x29f454b8a998e5e 0x8643af4a9b8006 0xa4c18e8c3f0ebf 0x18f40018a9b0ce6)) (q (w 0x1d7a554c0050bee 0x19cc4cd8293063a 0x2aa44ff8043027e 0xc36f820b042e) (w 0x183422d80050c7a 0x1d7e5388a5b0bee 0x27fc09f81531335 0x1b7c0218003048a))) (q (q (w 0x183422d80050c7a 0x2aa63af8a7114b6 0x43a559c0031531 0x8444f9800110ce) (w 0xa7c185829d0e5e 0x2a6c54c81030006 0x1e1c00180e114fa 0x191c42b879110b2)) (q (w 0x183422d800504ae 0x65548a7114b6 0x41228153187d 0x18f4001875f1552) (w 0x42412e4001800a 0x42c338421192d6 0x864748410b8d06 0x103430186850526))))) (q (q (q (q (w 0x84431e8a490a42 0x30fc3978e870006 0xdc0018553085e 0x1b6c002863d0ce6) (w 0xd9c0f2429d8bee 0x14dc2e28bd7068e 0x8640018533104a 0x182c0158088868f)) (q (w 0x14842068f5f08fa 0x281406083471492 0x8446b182fd060e 0x140c61f86a90c52) (w 0x1431e84270ce6 0xa742fb86db0326 0x22600180370002 0x246a14ec003187d))) (q (q (w 0x65455643478f2a 0xcba0cac701072e 0x18f41b9837515de 0x14842068a910e02) (w 0x222446d43679492 0x67448d88490e6e 0x65447e83670336 0x109c14e82110432)) (q (w 0x1a0c086803712d6 0xc7436d81930006 0x19cc04486850526 0x676002863d0bee) (w 0x8464448a1b093d 0x393c1a3858715c5 0x65447e821111b6 0x1c040ce876d187e)))) (q (q (q (w 0x1a0c342810d0526 0x1464299896b0112 0x19cc01b86df0006 0x64c002863d084e) (w 0x22639785f70db6 0x3aa20cec35f0bd1 0x148428e84f10b2e 0xd8412d8df8853b)) (q (w 0x1f24659874f14d2 0x3dda1afc30b1042 0xd7c27889650542 0x14206841b053a) (w 0x25ac395891b13e6 0x29cc424429d8006 0x21f447e8d430be2 0x13c408485731112))) (q (q (w 0x1834281800506be 0x27cc000895101c2 0x2244c1872b1236 0xd7e397800312d6) (w 0x110c539810b0339 0x21f47af88fd1092 0x13c408485731112 0xd8648d896b0a06)) (q (w 0x2a5c433825b0685 0x67212dc30b000a 0x42c12d88db0ae6 0xd7c1b0851f0b2e) (w 0x25ac395891b053a 0x1cbc4a889f31306 0x430685030006 0x5e20cec08901c2)))))))) (q (q (q (q (q (q (w 0x4e608885730272 0x3ddc75485850bbd 0x246c419822900de 0x14cc43e88490272) (w 0xc1c5f341398006 0x1cb445b825b8d26 0x2b943b5889515fa 0x266429b86b71c92)) (q (w 0x1ccc2e780cf079a 0xe8c179429d8006 0xc1c68286010e76 0x176c22184ea85e7) (w 0x1a2a1afc5030d36 0x6643d443618836 0x11f4024884904a2 0x3021b3c5d5026e))) (q (q (w 0x7945f382f305e2 0x101c42e81990c36 0x140c36f83670896 0xd7c1b0810d0baa) (w 0x4e446d829d1236 0x18f42fb8d7b0f32 0x2244c1819d000a 0x306001800112a2)) (q (w 0x112c203862d0a29 0x147c595816885e7 0x165c2d488fd01fa 0x1641a383678006) (w 0xc6438082f308fa 0x14cc060869d0526 0x43428186df0a32 0xa7448d835f06c2)))) (q (q (q (w 0x35ec3cc813911b6 0x674002863d0bee 0x44a880891306 0xd9c2f340c18006) (w 0xbce281805908ee 0x246c225c5d50bd9 0x24244cc44778006 0x2a403389d1116e)) (q (w 0x11dc2d4836711fa 0x175446d850305e6 0x30420680031236 0xa7448d835f021a) (w 0x25444c1813911b6 0x35ec04480010006 0x1431e85f70f32 0x226397819d06c2))) (q (q (w 0x33bc43e8afd11b9 0x2d044cd8be701da 0x14dc41687c90ee6 0x261411485c5123a) (w 0x1bc275835f12a6 0x18f40dd8cb50886 0x42fb8503000a 0xb1c29a40c18112)) (q (w 0x183a076c6ad0c66 0x30209cc8ff0616 0xe2c52a40c186c2 0x25b441a88ff0a3e) (w 0x165c2dc819d93fe 0x106c338810b0416 0xdc36d8193196a 0x17dc28180030182))))) (q (q (q (q (w 0x2d52060c0890002 0x266c0ca8293140a 0x27fc28186df027e 0x18f42fb86730006) (w 0x42e04480c1000a 0x33bc108879711b9 0x1dcc1308d9b05fa 0x266c410819d0cfa)) (q (w 0x1cd463285a1064e 0x109c4b6810b11fe 0x17dc002863d006e 0x3044ff800112a6) (w 0x224a085c0030112 0x5a44cd88b919de 0x1dcc0fc81f70152 0x208459b8d7b0f32))) (q (q (w 0x23743b08b8d0086 0x183422d80050c7a 0x27fc47f85a10bee 0x1614754413f8006) (w 0x140c09f81959eee 0x22408580c1092a 0x6762d48ea8827f 0x1ca108c5a90895)) (q (w 0x22e4290884b081a 0x36fc57e80f1022a 0x20944cd87731492 0x163c29b8a9f105a) (w 0x1431e80030b8a 0x67446e85a90a06 0x1e64108891d0bda 0x16a40ce88dd0086)))) (q (q (q (w 0x3044a9810b027e 0x18342fb80010112 0x140c22d80050c7a 0x40c3868ba48003) (w 0x17b44b685c5053e 0x27fc28185a90306 0x1d8462e40438006 0x2a7c4cd804311fe)) (q (w 0x261400189ff02be 0xa944b6404394f2 0x7e43a7899b0df2 0x16845c68b371042) (w 0x84446e88ff0ec2 0xc4ff85030df6 0x1944c28043123a 0xc5f44043800a))) (q (q (w 0x22632089ea80e7 0x1cc37d872f12a2 0x1ce0008003000a 0x3060008ab30085) (w 0x2544085c21b02a5 0xa74114896b187e 0xc39788330e56 0x2e9208ac0050c7a)) (q (w 0x165c43383410e4e 0x11c41a3856b0616 0x14cc61f8211054a 0x57c28186df0a32) (w 0x254408a891b13e6 0x1400089eb0c82 0x1cc060872f0006 0x10e07080010086)))))) (q (q (q (q (w 0x1ce206873d08e5 0x291c060c8911c39 0x19042b9888912a2 0x4fe28189eb11b6) (w 0x4fc21180c117c9 0x1400180010086 0x30415e8be48183 0xc0008043027e)) (q (w 0x1cbc03240c1800a 0x4021813f0182 0x2472060c0050006 0x8ec47f876118ba) (w 0x19454f899b036a 0x400180050e5e 0x4fe060815f0086 0x6d4258873711f9))) (q (q (w 0x54e54f80031332 0x27fc4f5864112a2 0x40028003027e 0x236a021c0c10086) (w 0x25444ff86fb02a6 0x1400089eb0c82 0x176c08640c18006 0x30fc18185ed0c02)) (q (w 0xaf446d81151236 0x147c2908597081a 0x19044a880430a06 0x260c002800113d6) (w 0x30fa08ac0030182 0x19044a884f10306 0x254437d8003000a 0x4fe00180050c82)))) (q (q (q (w 0x14e418586150685 0x283461f818312d6 0x45441088170f92 0x27ac3208951027e) (w 0x3044c180050002 0x13942f640c18006 0x180422e810d0b86 0x140c28c8c3f0606)) (q (w 0x27ac32089510086 0x30400180050002 0x1f5a060c00313fe 0x289c1a181cd046a) (w 0xe244338b37174a 0xc2c14f81030e1a 0x1eb41498e9312da 0x27b44fb8cb51336))) (q (q (w 0x1a1446e8735130a 0x1431e86b30c02 0x30402180010a06 0xc0c71e411581c2) (w 0x1403281150182 0x456060872f0002 0x3ca09fc00113d9 0x54e001845d0606)) (q (w 0xc9a0c1c003153d 0x1acc4b688ff0cfa 0x266c1818e93036a 0x1431e82930306) (w 0xc1c0c10a06 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040442022962061397),(1,16979255381),(2,66527433515093),(3,17614197995915266153719024705901805612),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,11073994836),(12,933433086857085603257308643353),(13,5030488239638129294046518336725065),(14,16710549528),(15,65894427081281970336161856),(16,732917933985560745725237952520),(17,139102650900633),(18,490938544308133925),(19,8597155608787969843348),(26,1459212464192790532),(27,15503646901),(31,129661205255272506666983444),(32,972894630655205523),(33,986398827433615445),(41,9335092949372880093353),(43,74356280566225577106915463),(45,1261030437799796743),(46,14647043593583743614985),(47,89464347903039054343880711),(50,1035920281728655465),(55,127007486189734),(57,56496185765067893469347983654979158020),(66,2072663),(68,9298194909241751183401),(69,106114952658996),(72,1004420928095289396),(75,71334740884036637108084869),(83,130302598054029),(85,47522051017481406482645614444041871364),(86,1108005919353659542),(87,855784545857036423),(93,932332544510337159),(95,106115624304826),(96,905291702943277141),(98,89464975092337560468619289),(101,544975689837912084),(102,9297875169613139968124),(103,572004985123258399),(105,7674561686727914750087),(109,6235476935654773530689),(110,31133049917344037193621529),(112,1491011),(113,9335070434673412186245),(114,11363757328497979400217),(115,89464311009554755215458329),(117,972894631594926228),(118,4990062093292194452270971035762856),(121,138551351033977),(124,16711753881),(133,1044941228570124454),(134,1135026966690889852),(135,93702598165046504173404166),(138,7416410856334425776213),(141,761194658957279365),(150,127557644492933),(152,7822243731756700311687),(153,954862087519273109),(155,1071984270166769830),(156,5755951673275610226741),(159,7416158637711587729493),(166,968361341193584766),(167,118209782268051),(169,71938502619365681513816149),(173,127008023060676),(176,1108005919353659527),(183,14430052511),(187,67102135271649454511538321),(189,954875284611965093),(192,93700237089895309034037289),(193,4077217468982983798769350152478805),(194,136904633532440),(195,2150128559605231334346751075393563),(196,51177427936563469212387985891740778502),(201,1108012517094449353),(202,14698487961),(207,1130525566757953671),(208,1139537712002793640),(210,954878033323925636),(211,19797950563),(214,9150575966840859910264),(216,1121515616441270326),(217,3800421132487614701609),(221,1076487319165960318),(222,70126220906302428560302276),(225,8080633258427125235852),(227,66498447197157976588894352),(231,9150125540347669291039),(233,14765719633),(234,48060594305461619596001413),(236,85770027671580),(239,4989982851225372839188888946917520),(244,76471310414191377426645016),(255,15839584452),(256,1135026966892191868),(257,1040450275608510671),(258,14899937425),(259,139101979811997),(260,139103791849648),(264,120410483187869),(265,1315079681447600132),(268,106115691372716),(271,99517413433477),(273,589329584920792344876689965190),(277,2150098843603716459575852614696964),(278,1035947774888738918),(281,1121496923200757896),(283,463918594066366471),(284,4381532852081860014237755643338902),(287,106115489931423),(292,855784546259615879),(301,110513871790191),(302,1135013221251383324),(303,1044962120096456873),(309,139102986469545),(311,972878135497531540),(319,139102986444974),(320,9150409306713055330424),(321,139101174407327),(322,981897982155915292),(323,1806001728584532012),(326,9150490368207477612664),(328,990910679572783237),(329,12483674284),(332,188022327418887),(333,1139538264241963181),(335,3210116307782828728345),(336,9298163429129906806908),(337,108206203155103788065808425),(339,136902687572054),(340,12819341489),(341,1139538264241840329),(349,7969952822025367265413),(350,110514073313433),(351,6715317487940734992405),(352,108210298305266000844955695),(354,15168020649),(357,307041168638452088749129244700),(359,12953444519),(361,127007486189744),(364,131402243891334),(368,103366375415977),(370,574468258824028421667058688153),(372,11216408561937858002960),(378,1062977069368598703),(381,106115355779217),(383,936843839980814476),(390,117111142981785),(394,761165517469425716),(400,118761685901457),(402,76472601843936063990956184),(403,563009332753899549),(405,117111478722707),(408,36573843294895179055702036),(420,104465886920854),(424,1107989974220185750),(429,1139538263839187145),(430,4464580457243334615060),(432,15503827145),(433,139101174472881),(439,62871669742819887648219278),(440,9076770979996205965462),(443,544992733677674549),(444,1139547611499757736),(445,8486403093895547002934),(447,262474119442187531080121769990),(448,139101174309023),(451,534855084335047930789613322372),(454,15839584420),(455,98964167204916),(456,1139538263839088808),(457,16980189360),(459,106115557081245),(468,1139516821416157343),(473,139102986346670),(474,7084410015749225414812),(478,981897982156013608),(482,65894058146376852752597022),(483,169876224376840),(484,16980189377),(485,127557309030589),(487,972894628037730452),(495,9076662876011016405140),(498,139105066934441),(501,8560244123286015221929),(503,139104060186781),(505,124807321936022),(510,80273342496835),(511,102761830938006179968761860),(512,1044947826982125741),(513,70126220897294129323958441),(514,108311694327940),(515,109411205955716),(516,116008275722372),(517,124804368744580),(521,1261054627659587589),(522,76473265998777012165517481),(523,13758759081),(524,14497259725),(528,118761551667348),(534,954875284611965060),(536,6678405983748827086872),(539,702630816807034901),(542,9335183032362355581100),(543,12027736550504854511622),(544,1044953324943122615),(551,1878068121399910453),(553,963883583378350214),(554,1035941177416278150),(555,1035945575462789254),(556,1035945575865442438),(560,98964435640372),(562,4787208281858330549579497157853352),(563,963869284827602996),(565,136901278269492),(567,106114214781085),(570,487301963811353665401371977905545115148292),(573,810733705035423879),(578,1139510223473844372),(579,12545173217901650812948),(580,67405547363205976796840070),(581,139103791775908),(582,8560325190828690899118),(583,15053020595190753755202),(585,112709740839044),(587,1139529467410415668),(588,113809252466820),(590,972894627769270419),(591,120406322233476),(592,76170517971993845298725020),(593,27381252195),(594,1040449175090028713),(596,11363577191111229612061),(597,106115691372725),(598,5829873724570430832665),(599,869287647889318033),(601,10331077493571463618580),(606,9298194951023394496617),(607,116561655931021),(613,188022327484495),(614,7822243730107432730708),(617,1117014217448464504),(618,119860794654772),(620,14765719759),(622,38385424085766414564270088),(629,4827787959671130988326630935019688),(631,11363757328498919055401),(632,9297969744653746610197),(643,8707908164362255843521),(651,609136323133382041685091147919),(653,8560307184677793996933),(658,1076479072627450006),(675,1337638912008699935),(677,1117014217918627960),(678,118211393167510),(681,1044962120432017574),(682,118210990170247),(687,16711868617),(689,16711868569),(693,810733705034899477),(695,16711852201),(699,1139514613868953628),(701,869299193499730077),(702,762659318920820336917485920260),(703,2150098842696874520912291057254404),(705,14899970255),(708,74357129233564151250870431),(712,108313439338637),(713,118211795869897),(721,118761216073925),(727,127008291610825),(735,139102516584605),(736,959367338091946117),(739,12618144960200965808201),(740,138551351017593),(741,69521167687169556727668870),(742,136902620266568),(744,110513200767111),(750,9076784491345179041942),(762,136899398795288),(764,12953313437),(765,16980582613),(766,3394583755665810071572),(767,1261048029784514577),(768,13758963888),(775,562996686222671901),(777,16980123825),(781,106115691282591),(785,100617461899397),(786,864774699862695960),(787,1076488417469587590),(789,118758464233607),(791,1139528367697231896),(794,7674714831655569309836),(795,1139528367697362984),(796,119860794556553),(797,139102651064453),(805,968391029953650740),(808,15503909071),(810,972891882211819656),(811,8191223658023794983062),(815,932349587141869713),(818,423386195406520328),(821,139103053660244),(822,12544488600941986750489),(823,837764099362381959),(824,13758963876),(826,127006747828393),(827,89464975227449398050234376),(828,130857722978449),(829,1040437629076996246),(831,12953493663),(836,139102986444973),(837,15503827140),(838,1139534963693494445),(842,1040451374985887949),(844,8191322758108935544991),(848,131407076245678),(849,8707908162163903733966),(858,7748766872050519959116362566647870),(861,235303676428338),(873,1139527266909978678),(884,136903694672041),(886,9076622342513382047892),(888,11363433064927097757716),(889,7084207323526202368121),(890,8191327264458147291289),(892,11363757329598631878681),(893,13490266265),(897,138555311210687),(899,127008022716569),(901,139104932757704),(905,4464580469338096771097),(909,900812292907540585),(910,127007888842916),(912,4685864846376405737503),(913,9150287705672744869909),(916,103915996954781),(917,572004985123282975),(923,4685864854621132136473),(924,1751936540138848260),(925,106115557138606),(927,106115489980583),(928,1878028534149185555),(929,1823994134176776196),(930,1842008532686258180),(931,7748447747163028619411),(932,279253417023799316),(933,1261048030589820948),(934,3383607),(935,3547445),(936,16711753897),(937,105015642783903),(938,626461740474014395408354975796),(939,12953551007),(940,139101711376572),(941,3547409),(942,7895909108658213396501),(944,702645113209921557),(945,7969916788280344510597),(946,1107986125795016852),(947,869298644079050780),(948,824254950418931862),(952,3514649),(953,3547417),(955,574474002033391393988452622470),(956,3416349),(957,12953510069),(958,3514655),(959,3547423),(960,105015844151461),(961,139103052660764),(964,3252517),(965,131407546138844),(967,131404123218092),(969,58035486812987758201766036),(971,10330415388002196004872),(972,1044959371854258309),(975,3481897),(976,1261054628464893960),(977,3547433),(978,1261048029516038151),(979,16980287657),(981,1819512527466643500),(983,12953551031),(984,32038895664264827462058000),(986,9150301217023463555192),(987,815235655193903188),(989,2213857015963857395732),(991,110512999227444),(992,7896017197252722999317),(996,3547447),(997,120960709206217),(998,106114684649631),(999,11364333881070241357844),(1000,905322489671786548),(1001,1387141674538803220),(1002,9076843046387410395302),(1004,10330505479785952739345),(1005,16980312269),(1006,1071984268623224977),(1007,11400380605617169367072),(1009,119861063303365),(1010,139100905971886),(1011,1117011465515278456),(1012,3252549),(1013,515044718680813029445344657553),(1014,2072795),(1015,950370032562618505),(1016,117111478493331),(1017,463918595274367017),(1018,3252551),(1019,14765719697),(1020,8043730788922128744582),(1021,990911779286196421),(1023,954875284611965065),(1024,3481929),(1025,3514697),(1027,80273342496875),(1028,106115624247441),(1029,14610298737421724516418),(1030,229256362475570),(1031,16712007895),(1032,106115490046097),(1033,1117015316825890936),(1034,16980287641),(1036,11400551742402673942569),(1037,16980582612),(1038,7379400274594278998037),(1039,3514709),(1041,3800443658184346378260),(1043,18135842811238431282331656),(1045,6198808653876867432469),(1047,9335115465172194959549),(1048,136903493329049),(1049,572004985123160095),(1051,3394583751266958254100),(1052,84631448849449059673677849),(1053,544992183452082217),(1054,1117013668363755640),(1055,9150337241971252297848),(1056,900800198816596040),(1057,1139548157161939118),(1058,954843394345042004),(1059,864771401797632064),(1060,1134987379439861884),(1061,80273342496894),(1062,3383655),(1063,4685864837028946092057),(1064,3481959),(1065,9076770979996205637767),(1066,918838238302544004),(1069,139102583947348),(1071,8523368657784918950023),(1072,963850593599782998),(1073,959366238379032733),(1074,819735405523927094),(1075,93997893576640946013151252),(1076,1035908187637710950),(1077,684627416702812184),(1078,1130522268155822230),(1079,657604719426961424),(1082,900803498021822473),(1083,19932323944),(1086,127007083143303),(1087,12953567418),(1088,972894631460675720),(1089,14295834760),(1090,1117012568181407864),(1091,3416445),(1092,13490135173),(1093,131407143190700),(1095,3383679),(1096,887309742174822532),(1103,14430101705),(1104,1139547059529613432),(1107,16980082875),(1108,9150409303414520447096),(1112,7969952822022145908869),(1113,32039854998555396720312336),(1119,1040449724912705683),(1124,118210990121095),(1125,8117540287059971874949),(1131,959367336615452819),(1136,1139529467276435661),(1141,4827787959666002072814074915397640),(1142,959366236432547864),(1148,63475357754257671850197139),(1157,711649014467035166),(1162,9224371956382870790301),(1163,1261030437329993735),(1167,391851654649405478),(1168,9150485859658302169097),(1169,105015575683230),(1170,4685864841978359226399),(1171,116556622143572),(1172,31435023117833409923325960),(1173,120960709157065),(1174,66498890031610683836121220),(1175,657599221734547577),(1176,1139531666299666601),(1177,9076770979995400183955),(1178,923346238124040346),(1179,16980025501),(1183,1135012667737473145),(1184,188570405363762),(1189,9150548947438628757597),(1190,122060086575261),(1196,9297920205609078169724),(1197,1139537714150539464),(1200,8191210155471250104462),(1201,824242854582845526),(1203,138550545686580),(1208,1035937876733272169),(1209,1396185707164639263),(1215,70126036420842894237401220),(1220,4464580473187864035348),(1226,4464580486932766040089),(1231,117110136447123),(1232,136905708208297),(1233,61662338081325388810788996),(1234,990910129817165977),(1235,981897982156275784),(1236,972894630990479507),(1237,139103120367761),(1238,1062972121566273712),(1239,6641530511650326749316),(1241,1116972980930379896),(1243,574470677118448066485179187353),(1245,824258248953725061),(1250,135255434059974),(1261,7181353014),(1262,8560307180278673342613),(1267,1134981881210241096),(1272,1044953874296258756),(1274,972894627769155717),(1276,106115020087441),(1280,1121514518809403542),(1281,1121513419298078877),(1282,12953534641),(1283,3468379737510031597576),(1284,11363577188362450542617),(1285,36573843096727998553006088),(1286,3383639),(1287,9113736524087724253348),(1288,2547993),(1289,154485544902706),(1290,2287643992258695602196),(1291,16980123829),(1292,16980123831),(1294,16980590812),(1295,16980345051),(1296,9076667379609167405107),(1297,2810137),(1298,7932955736241568268447),(1299,170428463505461),(1300,6936791010669057171596),(1301,7969952822025367494789),(1302,11363464594523139842073),(1303,99135717629532080812924953),(1304,139104798736604),(1305,12953510045),(1306,119307280253000),(1307,119305065267224),(1308,990909030104211609),(1309,16711139400),(1310,1396172513025105961),(1311,972895729294188679),(1312,188571948974100),(1313,22064925588528413144195092),(1314,2548021),(1316,3416405),(1317,9150454360303662465054),(1318,16913006713),(1319,1062973770363863209),(1320,74357498236005668642955430),(1321,574469468081893935421320233092),(1323,12953452607),(1324,15089733919008555704326),(1326,11363757329598631878676),(1327,1035937873914699881),(1328,106114684592287),(1329,106115355779241),(1330,76473265944738765915865238),(1331,14765719753),(1332,1387138925356941332),(1333,136905774579798),(1334,9150274193224595308596),(1335,16980345020),(1337,121509860581523),(1338,2040023),(1339,8486403092796035375156),(1341,103366241001619),(1343,1139548159443738805),(1344,3088693),(1345,118211795656861),(1346,227057674674239),(1347,169883070029887),(1348,16711868629),(1349,1139540462862106693),(1350,1139532214645030940),(1351,8560262142083443753095),(1352,3416373),(1353,16980222140),(1354,139101979771037),(1356,1135007170179309622),(1358,16980123805),(1359,16912425025),(1360,1261024940040331272),(1361,16711876777),(1362,118210788843673),(1363,139104194724048),(1365,1139532766012637389),(1367,860291444891771038),(1368,139103053660267),(1370,6715326495144419672197),(1371,12953567401),(1372,8560325190828959309989),(1373,4464580457792821952520),(1375,968374537145335958),(1379,972894631594893460),(1380,11437553318590417354790),(1381,12102005421855090458632),(1382,9298028311793223303196),(1383,1044959372659728548),(1384,9076816018191838306482),(1386,4685941425714160590910),(1388,8117549295912521187534),(1389,1396149973036736550),(1390,103366241173677),(1391,711647910324084761),(1392,122060556402895),(1394,3514711),(1396,391851652166090760),(1400,1121512868871053481),(1403,106114683756605),(1404,14765711567),(1405,1062963875161890992),(1406,1261030437732687889),(1407,8043748803320638677094),(1408,810733700538114069),(1409,103366375415972),(1410,15975348768584749072392),(1412,11363577185613537116185),(1414,886458763938104537795170590758),(1415,7969961829224420925593),(1416,3394583731475480477713),(1417,9335034403677772824780),(1419,139103792021668),(1420,65894427121819315724681288),(1421,103366375415941),(1422,99517749108884),(1423,1697891148070559782),(1424,38386530966984125631946777),(1425,8486484173537817460935),(1427,83571004416024),(1428,74357129233564148096352388),(1430,1396185707164516383),(1431,26297272838395678129823769),(1432,391851652635893780),(1433,391851654179602470),(1434,99135754491495030974521361),(1435,414377897109954580),(1436,154487558414356),(1437,657599221734514753),(1439,1139528367697477686),(1440,1396151622304055327),(1441,7896071221203576725568),(1442,170427993727014),(1443,1044959372659425413),(1444,7674638263315883761806),(1445,106115624190109),(1446,1139511323186667673),(1447,154488296628297),(1448,120960574963913),(1449,139102583685172),(1451,8117553784115361456276),(1452,3800421132486674948116),(1453,16980435108),(1455,206716307038249),(1456,1108009767241474203),(1459,9076694401208206639236),(1460,3210048754887929774118),(1461,76169411045732989051043988),(1462,99517748904069),(1463,279256165937225748),(1465,139102986444981),(1466,124259109773476),(1469,113260906135695),(1470,89464347903039054343880729),(1471,2040009),(1472,2040054),(1473,2039991),(1474,12618144960200697258015),(1475,1035927981732978822),(1476,16711753823),(1477,1531292598487195668),(1478,1531292598487195673),(1479,139100369068205),(1480,12953567407),(1481,16712122581),(1482,2040039),(1483,105565935476894),(1484,136904701427878),(1486,1108005919353659590),(1487,1035942826683719814),(1488,9150553435095270719608),(1489,1116958684661604383),(1490,423388948346871828),(1491,900799093062967305),(1492,869298644079460476),(1494,12953493677),(1495,3394583733124747919368),(1497,314470321470415540720478142508),(1498,1044953874296242312),(1499,16712122569),(1500,1121476580557750326),(1501,8486452634044358377606),(1503,972877037260972165),(1504,2040024),(1505,2039961),(1506,9297983259302731743356),(1507,122060287910093),(1508,139102718107849),(1509,122060489294037),(1510,14899937487),(1511,118761685909663),(1512,14497276111),(1513,122060489293981),(1514,120411020517533),(1516,16711999704),(1517,118757524684933),(1518,106115624198311),(1519,120411020517589),(1520,1135043454063018049),(1521,14942245541958624911366),(1523,15973556400),(1525,10330559527381406916633),(1526,75564874335441879278280861),(1528,103366240837765),(1529,8117414171977157157012),(1531,138548666638360),(1532,1035937873579024425),(1533,16980590780),(1534,118207768871048),(1535,1135023662853726292),(1536,106115490070693),(1537,138550679904310),(1538,139101174407316),(1539,841874186793285181288087486549),(1541,990910129817403588),(1542,972894630118334617),(1543,124807187701924),(1544,124806717800596),(1546,968391031027835033),(1547,139101174407337),(1548,9076770979996205965447),(1549,129756332302511),(1550,127008023036070),(1551,99135754491495030840434705),(1552,93703115083724627141632025),(1553,9076622340863510519943),(1554,138004548583588),(1555,136347764326487),(1556,31132127499062362874519560),(1557,130855843791021),(1558,1116962534630023233),(1559,1116998269227999352),(1560,15839338672),(1561,9298023808193663434908),(1562,136347831435329),(1563,1108016912255041711),(1564,1107986125795221654),(1565,6752301057431852613767),(1566,1040435979809628310),(1567,138551351042169),(1569,7896021699202881994838),(1571,136899466543252),(1572,136352327770232),(1573,815237854485725320),(1574,7895967656007152246870),(1575,4612109404626821226525),(1576,954848893111279751),(1577,1121500773102297223),(1578,16711606425),(1579,1139529467276443796),(1582,4612068841440090988564),(1583,16980566236),(1585,1135006070667681844),(1586,1531292598487392285),(1587,1135011022027219100),(1589,106115154436246),(1592,1112507869511753861),(1593,1540287703718486089),(1595,13873086560494963662889),(1597,7896021713497137275014),(1598,1121500773102297238),(1602,3691784822939593339900415862816788),(1603,93698687811147172499873813),(1604,860283745827127432),(1605,103366241173637),(1607,229253879201812),(1608,11437850623793909129269),(1609,64079746868077093224218708),(1611,262727232429022607188950713577309330415636),(1612,170428463505427),(1613,74961333785352945877303326),(1614,4464580466589988864008),(1615,12544200348019940556805),(1616,869299739899117598),(1617,32071195364870923729119956854810812436),(1618,229254349103124),(1622,108202698242201285109932073),(1624,981897982156210240),(1625,1396146124410396679),(1626,119860593524862),(1627,186931808477204),(1629,9150553421901131186296),(1631,1139547059999326328),(1632,10921215642751927107592),(1636,1139542110049312935),(1638,9298127387684947132540),(1642,3088665),(1643,544992731664162824),(1644,7121289985950399578142),(1647,9335043399330074755220),(1648,99135754491495030974652441),(1649,108312969494662),(1650,10330505466592283009044),(1652,76170185763930494244798588),(1655,106114751381520),(1660,981902380337037398),(1661,614085362838499057492575682680),(1662,972894630990749843),(1663,959372835784401053),(1666,106115624304785),(1667,38385424085766964454301704),(1670,9150566960191495544952),(1673,188023401275465),(1676,18858360919),(1678,12953550993),(1679,936844939492442252),(1682,8560262142083443769477),(1686,2941209),(1687,936844940431990924),(1689,990909029500231833),(1690,421967749342159459622661963987299036446724),(1692,6004316231099708694555039738429444),(1693,936845489248256133),(1694,423386195876323348),(1695,62871669684270893469147278),(1697,118761148981407),(1699,1035950524204638342),(1700,972888032578576517),(1701,1387141674270367764),(1704,16712007833),(1705,972895729294188692),(1709,127557309145264),(1714,972877035583185029),(1717,609136020532996765652469596294),(1719,118757524668551),(1722,135805256892580),(1725,127558516908205),(1729,117110136520837),(1730,968373436022988947),(1731,74357424264358147099312296),(1734,16980582620),(1736,99517748977797),(1737,120960574890132),(1738,89464347903039054343864345),(1739,2040021),(1740,139104060350652),(1741,129757942980784),(1742,100617462063261),(1743,67405731727066671241920652),(1748,990910679572709523),(1750,3088695),(1751,990910679573217413),(1752,8560081976655523029127),(1754,887312492832915590),(1755,1261037034869596185),(1759,8117436686676624883860),(1760,3394583732575260581908),(1761,16712122584),(1763,66527433572439),(1765,14899970193),(1766,14765719757),(1767,1044941228167471268),(1772,8560262141533687939208),(1773,206716306792489),(1775,11363577188362316300317),(1777,7674768869354344947848),(1780,995408780232728640),(1784,16711606441),(1785,824251650810216583),(1788,170427993604115),(1793,8560239617486827618436),(1795,1315079681783144452),(1798,7932955736241568268438),(1802,959366238378950809),(1803,100617461989524),(1807,127556839121065),(1809,100617462030484),(1811,981901280825409620),(1812,972895729159970963),(1814,117108257226888),(1817,589329584920792349826102902918),(1823,972870438513442949),(1826,981897982155882520),(1828,27716730967),(1839,18858582120),(1840,544992731664162836),(1841,16712122537),(1842,16980287676),(1843,981897982155816976),(1845,14899847325),(1847,139102651064516),(1849,999917878961578119),(1855,869295345141883030),(1856,96766755192968),(1857,544992735691186196),(1860,16980566204),(1862,20871848040),(1865,106115422920873),(1866,10330307299411780313096),(1868,16711852215),(1870,16712007893),(1872,16711491737),(1874,1130524467044843668),(1875,14765695177),(1877,16980344893),(1878,1022438075987951764),(1886,136904767946806),(1887,136905774579814),(1898,139104060407987),(1899,954848886466486293),(1900,120960709165209),(1903,968389931113570457),(1904,549710667369995835210221011076),(1911,1022421581635739802),(1912,188025011888159),(1913,207264116547604),(1921,9076870068535266394247),(1924,9076766458802244731033),(1925,36573843430014714292641833),(1926,118757524660360),(1927,11437445230550093045801),(1928,1396172513494884393),(1931,117108257128581),(1933,954875284611965077),(1934,36573843430019112808931369),(1939,38085258972469627871150124),(1943,1878047778421514265),(1945,1035941177416278159),(1949,99515735515187),(1951,572023680109568031),(1952,9076667379610442629270),(1958,76169447826614099730939934),(1965,139104194527408),(1966,972891882211819716),(1974,119688268305299409180672066),(1979,14899814553),(1984,139101711081625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb434f86011969 0x254c70f818302a6 0x190408a80430c7a 0x3043978005027e) (w 0x1cbc37d80648087 0x10c0608001000a 0x10e39a898a8003 0x17dc33a821b12fd)) (q (w 0x14cc252898480cb 0x2a6429984a48183 0x236a060c0030182 0xc0c6d884f11946) (w 0xc39789f3187e 0x18f40048065048e 0xcf40708519000a 0x325a08ac0010182))) (q (q (w 0x237409fc29f0206 0xc07983031b62 0xcf407080050c7a 0x4060811513ee) (w 0x14640328967048e 0x4002863d0006 0x19144a840658012 0x19439780c19392)) (q (w 0x1c6c00280030002 0x196000800500ca 0xa6418583bb1281 0xc0c4c2896d07f2) (w 0x19144a9877704be 0x2a7c397899b1396 0x1431e80030a66 0x3ce2fb80650002)))) (q (q (q (w 0x1c2408781a70d75 0xa7c1858867007e 0x97c4c2896d0206 0x26e432289530eee) (w 0x1cbc4cd89cb13ee 0x18f40018533153e 0x1943068001000a 0xa4a079c0f30bee)) (q (w 0x13d427e840305ca 0xfec1fc83cb06ca 0x237432289530606 0x2a7c397899b1396) (w 0x146429980f30c7a 0x3ce0008003000a 0x1f341e584fd05c9 0x4fc46d823f07f2))) (q (q (w 0xc0c4b5872b1236 0x1ddc4c18c3f04be 0x27cc4da89ff0182 0x14cc03285f701e6) (w 0x1431e80030a32 0x1cbc25e40658002 0x403280f394be 0x2bfa000c0050006)) (q (w 0x56c32885af0836 0xa2461940658c1a 0x10245878864821f 0xec40e44115880e) (w 0x8641a5413f8b76 0x2634000898e82a7 0xe2c5164183932e 0xd641ab8340833b))))) (q (q (q (q (w 0x17dc3268a50834f 0x30945fd41b58db2 0x36a211dc681039b 0x6940764117822e) (w 0x1b6431882250436 0x19240ff838d0bee 0x133c161800681db 0x14e451383430a6e)) (q (w 0x1e185874d141a 0x16742cc823106fd 0x32cc1a185390a6e 0x29243a68a0d0a3e) (w 0x40c185876d0ed6 0x10bc5cc89c0834b 0xd0c29c82290462 0x8fe185874d141a))) (q (q (w 0xffc12c88671bf1 0x8fc3dc88171612 0x69448b816900c2 0x27244ce89c30206) (w 0x19fc4ae40618006 0x271c4c5894300c2 0x8c42e641a58002 0x250c0d2890d1066)) (q (w 0x12ca0d2c001138e 0x2f1c5e7423f81e2 0x12c1c342478bb2 0x2a942ae8bdb02fa) (w 0x142468f42598286 0xa6604289d884bf 0x115214ec5d715c1 0x179c0cf854509f2)))) (q (q (q (w 0xa7e36386bd0922 0xa964ea800113c1 0x2f2a172c5690aba 0x3a844a842f38baa) (w 0x17ac25a85ee868f 0xd665208d1286af 0x5a21afc75112a1 0x2bc4278835908c6)) (q (w 0x344c416877311b6 0x26621b3c9c913aa 0xd9c06d83151842 0x344c41687c90e9e) (w 0x37c45ca898313d6 0xd1c46d835f1392 0x27844a889f313aa 0x268206dc9510ade))) (q (q (w 0x254406d86d50ab6 0xc5603488b681b7 0x17aa1a3c1f911f9 0x16c4086435f8b6a) (w 0x2dfc4e443678b4a 0x1fcc53a89e086ff 0x27aa06dc37f01b6 0x2faa06dc0db172a)) (q (w 0x260a1bfcd131446 0x2ed206dc0db1706 0x16a42ca43878b46 0x115a0c8c19107ff) (w 0x1e62201c00f1352 0x3ec424896b0cb6 0x1b2c08688fd088a 0x100c56385a50b6a)))))) (q (q (q (q (q (w 0x15940788d930842 0x36c4fd800113aa 0x1b2c5ba440393c2 0x1044248a2b044a) (w 0x16945a84427883e 0x220c4ea444b8a1a 0x115e06d89fb0002 0x289c22ec72713fd)) (q (w 0x2834213853b12d6 0x12c0b4876b0e9a 0x1834201845700b2 0x27ec00089d50aca) (w 0x100e21789e101b6 0x3d72213c3cd1235 0x100c20f844b0402 0x27ec00089d50aca))) (q (q (w 0x42a100c9e101b6 0x38a415244038cba 0xa961728959133e 0x27ea22bcf3b0681) (w 0x2122238c0db0002 0x22da239c1210222 0xb3c1cb44779012 0x38b2252c27b07f6)) (q (w 0x27ec23889d5054a 0xb940bc42a581b6 0x4dc02882da8963 0x352028c649049a) (w 0x20c44fd424d8986 0x11c44ea84b10967 0x116632984588987 0x1f8c27b80b701a9)))) (q (q (q (w 0x10417785910b4a 0x2efc424808d125a 0x130c29981cb18f6 0xe845d48d6f054a) (w 0x5fc23889d5181a 0x22c43678bbe854b 0xa9448d80cd099f 0x130c23889d502fe)) (q (w 0x35bc42440cd85ca 0xa962b68cfd1a92 0x275415280cd0965 0x20c44ea40cd88e2) (w 0x2a7c4fd42a588e2 0x1c442442a5854a 0x1944f044b380f6 0x139628180c08987))) (q (q (w 0x112c2b281bd0219 0x275420f836109ca 0x27ac060863d08e2 0x27ac26189510c82) (w 0x3064a880c10c82 0x164724879b04c9 0x13ac114847d0b8a 0x6f603784f30d36)) (q (w 0x6f423ec44b0219 0x1c7420f83610416 0x1944f0847113aa 0x6f62fb80c112a2) (w 0x11c44ea836108f9 0x6f4223844313c2 0x110e5d48b02837b 0x4f60a3813d1091))))) (q (q (q (q (w 0x11f628685a51471 0x33606682a51331 0x27842b48125079e 0x3344f042a5934a) (w 0x5e40bf84cf027a 0xa942da8569024a 0x5fc7148958819b 0x3344ea847113c2)) (q (w 0x275423889e10aba 0x25645fe42a5819a 0xa940908111027a 0x3344ea847113c2) (w 0x1b840788ef2854b 0xa94060855d02f2 0x275423889e1028e 0x2ff44f044c3819a))) (q (q (w 0x139606689d508e2 0x10fa275c317157d 0x307c23684111a72 0x10fe40587890fea) (w 0x134406481af03a1 0x7b40e9846d087e 0xf3447e859f0b36 0x39cc48d811d0b8a)) (q (w 0x1dfc3ad880302f2 0x21e42ae8aa50f46 0x13ac4c186e110f6 0x12cc0258049116e) (w 0x130c2cb84e500b2 0x26d44f988c91392 0xa9406089510646 0x51c01e800f13fe)))) (q (q (q (w 0x3344ea847113c2 0x21ec3e48456801f 0x246c09e83cd0dc2 0x278461f867f0962) (w 0x30406689d508e2 0x3c23989ff054a 0x52436e87648193 0x3c23980c91306)) (q (w 0x3344ea847113c2 0x3c2b189fa801f 0x3344ea847113c2 0x21240238c3a801f) (w 0x118423540c99cfe 0x22e36f808b12ae 0xbfa066c64519c1 0x1ccc4b4413d8132))) (q (q (w 0x25a20d7c9570116 0xae20e8c08b071e 0xaf411341d3897e 0x19c420d88891572) (w 0x28644b341ed8cb6 0x7444ab808b12d2 0x2d4c2ae849683a3 0x6be0d7896c854b)) (q (w 0x239212ac04904a9 0x81c34986791072 0x1adc4b5872d0d0e 0x240c1e683410e5e) (w 0x17b42e285d90122 0x21c43e48773111e 0x25540d786e110f6 0x22c4b4896d03a2))))))) (q (q (q (q (q (q (w 0x22c4b4896d08ce 0x135450f8c628123 0x22c4b4895d0122 0x22c4b487d112da) (w 0x1efc4b6409192da 0x25a4233896c83a3 0x14c63142b98116 0xc0c20b82b90c96)) (q (w 0x257453b86451272 0x25b40458969035e 0x3a0a048c1d10122 0x16ec2db8b010eaa) (w 0x257c0e880910b2e 0x25b4631808b12d2 0x318a0d7c08b12d2 0x25b404881af0b66))) (q (q (w 0x259a048c08b12d2 0x25a404888c3054a 0x7c466b408b8116 0x138c799409180d2) (w 0x7463808372835f 0x322406b84b90151 0x1cec1d082a905aa 0xae63f68cf8854b)) (q (w 0x22a15ec10914b9 0x36b45af42ff8e76 0x2c7c37043739e22 0x105c20a82b8871f) (w 0xe6450286810cba 0x42440a89cc8573 0x105647983230f82 0x251c0d083c917f1)))) (q (q (q (w 0x2a4443986e10572 0xdd41d584151a96 0x68650c89790646 0xeec3228f0b13b1) (w 0x36641fb89bf12b6 0x1a0430983c914de 0x251c0d08a1912f2 0x10560d08a6e8573)) (q (w 0x16dc58983e517f5 0xae40d084150b4e 0x22a0d0c2b90f4e 0x263c4f081a1142e) (w 0x6864f187330e5e 0xca215ccb730115 0xf9618583830fbe 0x32220ac3a50115))) (q (q (w 0x388c2e084430232 0xd12064ce9314c6 0x21c41148e4908ba 0x1b84201887b0f92) (w 0x267c4244403810a 0x4b4085827d0092 0x3a4c53184030c7a 0x260a085c0850436)) (q (w 0x21410d810b0192 0x1cec25583f48193 0x246c5e28f4c8217 0x42c4c144039306) (w 0x16403689e68217 0x100c0f5851919ae 0x33fc47e83171b06 0x2f7400788db1306))))) (q (q (q (q (w 0x2544060898307aa 0x464674410b8216 0x42c5c189fa8807 0x155448d410b9306) (w 0x59c03681eb1392 0x1cec56e441782d2 0x246a1ecc3d90c36 0x3c46d83d906ba)) (q (w 0xf66078812b11fa 0x16464480310549 0x397c57e816b116e 0x1d9c0f58ba90746) (w 0x186c48d800f11b6 0x254419a8337163a 0x397c20b416b8182 0x3041ec816a854b))) (q (q (w 0xa9607882a482d7 0xc241dd8e8d0681 0x5ae08580c102d6 0x89419d8b911751) (w 0xf66201831b1092 0x19340de44179b06 0x10fe43b80e6837b 0x236c221c1f708ed)) (q (w 0x1b466b8767001e 0x105c424832b1392 0xf6419a800f11b6 0x100c4a880c102d6) (w 0x58460c80108657 0x341c02c888282c3 0x236c2aa891b03d6 0x27fc54188fd001e)))) (q (q (q (w 0x254436c89eb0462 0x82c152833687b3 0x27ac1ec89c9087e 0x236c4a886c30db2) (w 0x23f4060810b001e 0x3aa1ecc32b1506 0x23f41ec8161054a 0x236c4a885511506)) (q (w 0x142c19580c1001e 0x8040de89ea854b 0x42c152800f11b6 0x1b42218cd68217) (w 0x42c4e4800f11b6 0x3060b580c112a2 0xfc421282af1345 0xcec2da852f0392))) (q (q (w 0x4ac19a83190d9e 0x24060876711fa 0x35ea060c16b0656 0x22da085c5f70c92) (w 0x15445ef416b860e 0x80636083de837b 0x22a152c5ad16ad 0x5c42674037806e)) (q (w 0xc4e189857e8657 0xf665e086df1469 0x29d44df8af10349 0x272c46683e3137a) (w 0xfc64ba8bc10ace 0x105e4f0847113a9 0x22c3bd8b7f07e1 0x136c4d343f187b2)))))) (q (q (q (q (q (w 0x16ac2de86ab0d66 0x19641c886130d02 0x1864a18061137a 0x23ba21fc1031749) (w 0x2724307890d0bf2 0x26f44df80030e56 0x110e18585670ab6 0x58c2ea81f11219)) (q (w 0x22ac43a8b1901e2 0x17ac3fb84d90a56 0x1dc40ce88ef0b6a 0xd0c3e187c71522) (w 0x1b044e089c90462 0x26f43728bd900c2 0x250c32c830b034a 0x2dfc51d84431546))) (q (q (w 0xf8c1f883d90bea 0x18453a89be80c3 0x2e0c4ba406196fe 0x239a030cb7f00c2) (w 0x17540c841a58b42 0x69c16182ca8323 0x11e20d3c3430682 0x111c69242c3888a)) (q (w 0x19c3cb42cb8ca6 0xf6617e840080cf 0x2045da84590ec5 0x107424880090ae6) (w 0xfc600089268103 0x351c2f744018342 0x16142f8441d8a06 0x100420b44438bde)))) (q (q (q (w 0x278c00089d6888b 0x23cc00088f0888f 0x4343978cb488af 0x11763bd808a88b3) (w 0x118602480470691 0x272a233c30701ad 0x11ce4e4846b8e5e 0x22a23bc2ad0431)) (q (w 0x210c045449799fe 0x28141cb8bf28963 0x32406044b385e2 0x236a060c9e1082e) (w 0x2140d040c9801e 0x12fe04289788973 0x32261cbc3119d 0x1cc448e44298852))) (q (q (w 0x23c400188f289a3 0x16e404f8d9e89ab 0x27e0c8800d1cd6 0x136e2dc85a90019) (w 0x324a1c3c503070d 0x1a271c8f1024e 0x1dac106859d0b32 0x3845f58a430bfa)) (q (w 0x40c0018471067a 0x83619a808a800f 0x136e26d8a73080d 0x139607e85a10bf9) (w 0x1fe20e8cb6103a1 0x1dc40b444f98022 0x28445f545158f8e 0x1844c5451d92e6))))) (q (q (q (q (w 0x14d61ba83fa8a43 0xf1e07d83c70339 0x1eea29dc1eb0f75 0x40c1c28b6f07ce) (w 0x36a1f3c00308e2 0x143c5a845558e62 0xc5c584708adf 0x161608188228aff)) (q (w 0x16122c3c3a30115 0x19fc471808b0b42 0x1845ca89490bf2 0x251c23885751182) (w 0x25145e0855b0c6e 0x8fc19a45859b2e 0x22c18483a31a3a 0x1dcc49d872b019e))) (q (q (w 0x2e14471882d1466 0x116c5ca89490e6e 0x365c4a2895300c2 0x156c4a385751182) (w 0x161448040cf9782 0x3f458840cf819e 0xcd63c6857c847f 0xe8c18c83d317d9)) (q (w 0xf4e0a181788747 0x22a2bec3071bc5 0x3fc0b445859916 0xd8c1fa406380c6) (w 0xe9c05240ff87f2 0xa9624a82a50386 0xd8e5138a450df1 0x23a1d3c65112e1)))) (q (q (q (w 0x2b2a2c8c0d71a76 0x107c4db405d80ba 0x2a0c04545998ada 0x4ae095808a8b3b) (w 0x168e5e887db0779 0x2144a8873112a5 0x29d4067893d128e 0x16ae27e8aaa819f)) (q (w 0x1cbc4a887ed0b45 0x168e067894f12a6 0xc2c4c4863d0411 0xe941cc808b140a) (w 0x1a1c415871f06ea 0x286449d82070b6e 0x147c2cb85828733 0x16ec2f643a59056))) (q (q (w 0x1b844398a49074a 0xe962eb83a709ea 0xe641d287ed0779 0x15742ac8733127a) (w 0x253c2d18551128a 0x254a1ccc953019e 0xe644a343a58e5e 0x253c1d28951010a)) (q (w 0x47404540cf819e 0xe6663e808a823b 0x34218dc31b0115 0x22a068c1e50552) (w 0xeb404541e59636 0x85610a808a874b 0x22a199c3330115 0x87c0454337866e)))))))) (q (q (q (q (q (q (q (w 0xd461a8808a843f 0x22a1cac3950115 0x49404543a18742 0xce619c808a824b) (w 0x22a19dc33b0115 0xc8c09743ad9452 0x49e093808a825f 0x22a09ac3230269)) (q (w 0x46404541118222 0x486090808a8233 0xee218bc3170115 0xc6404543b98646) (w 0xe6e1cd808a8633 0x22a1cec39d0115 0x884045421b8436 0x896112808a8443))) (q (q (w 0x22a113c323044d 0xebc04543b18762 0xef6581808a875f 0x22a2d1c6ed0115) (w 0x2eb404545ad8e52 0x16f65f8808a8b5f 0x22a2e0cc150115 0x2c7404545cd971e)) (q (w 0x17d65b5808a8bd3 0x22a2fec7e50115 0x30e40454601980e 0x18a65b6808a8c2b) (w 0x22a316c8090115 0x30440454637981e 0x192e1918c668c8f 0x22a326cc9b0115)))) (q (q (q (w 0x321c0454653980a 0x19d663d808a8ce7 0x22a354ccfd0115 0x1d9c04546ad9456) (w 0x1bb666f808a8d77 0x22a37dccc90115 0x27e4045470990c6 0x1ca6629808a8e37)) (q (w 0x22a39dcd490115 0x3674045473d9a66 0x1d566df808a8ea3 0x22a3adcdb50115) (w 0x3614045475f94fe 0x1d9e6c8808a8ec7 0x22a3bbc7b70115 0x1d1c045477b9c2a))) (q (q (w 0x1dfe1918e028e8f 0x22a3c3ce170115 0x24dc045478d934a 0x1e56714808a8f23) (w 0x22a3d4cd650115 0x267c04545bf8b7e 0x4ce19181328f5b 0x22a311c6230115)) (q (w 0x1d9404547b7969a 0x1efe61e808a8ecb 0x22a2b5c3230ad5 0x1e4c04544318862) (w 0x1f0653d808a8f27 0x22a170c2e10115 0x283c04547d1982e 0x1f6e578808a8faf))))) (q (q (q (q (w 0xde21f5c3eb0115 0x1e6404543798646 0x7a60f4808a8f33 0x11921dac3230769) (w 0xc8c19244658646 0xece1d9808a864b 0x22a096c12d0115 0xc8c4d7467f8cfe)) (q (w 0x1f96625808a8fbf 0x22a020c0410115 0xa0c04544ab8956 0x13c619184f08507) (w 0x22a1efc3df0115 0x121404540e381c6 0x1fd6476808a890b 0x22a23dc32308f5))) (q (q (w 0x11f4045468d8d1a 0x7b619181ec88fb 0x22a076c0ed0115 0x13ac045413f827e) (w 0x3e007808a89d7 0x22a3fcc9bb0115 0x32404544cf899e 0x2026621808a8193)) (q (w 0x22a060c0c10115 0xcac04542018402 0x100e201808a8657 0x294a271c4e30115) (w 0x42c04548178646 0x22e1d1808a8217 0x277a191c3230b31 0x2e544e743a38342)))) (q (q (q (w 0x6c4e3459993a6 0x377a00dc9df13fa 0x140c32a482b8616 0x5440a588608cab) (w 0x1e5e03487969063 0xd0a41ac20b0475 0x159c4e645158a2a 0x17e4488851d1073)) (q (w 0x1bac4f0819d11e6 0x2e0432c89e306f2 0xde612b830b00c2 0x210e3dc874d1689) (w 0x27641bcc23106f2 0xeec55b4857972a 0x1d3442b894715b6 0x12bc45748598f72))) (q (q (w 0x1dc4114879704ea 0x199c18187bd10b2 0x12be4df8857128e 0x12bc0ce838113c1) (w 0x23cc42b89470616 0xf340f58a148703 0x23cc3ae83811222 0x12921c0ca6b02be)) (q (w 0x20e2252c16900b2 0x1f1c3b884a50206 0xc0c48886eb12e6 0xe044a385f90cce) (w 0x29ac030845b10ae 0xf12252cb810703 0x24421e2c011001a 0xce2257c90f0006)))))) (q (q (q (q (q (w 0x68a1cdc3190736 0x34342f841a38b16 0x227c2ac84d317aa 0x15442858ad88ccf) (w 0x1fae3f582fe8ebb 0x271a1e7c569079d 0x3c40b4483999ca 0x16a62d48dca90af)) (q (w 0x21aa42ccbe113f9 0x11642a54115822a 0x16942d8855f0b26 0x32b222cc7cb0b66) (w 0x1f24426833f0d72 0x27522afc87b10e2 0xce22c9c0850e6a 0x8ec25d86c91e36))) (q (q (w 0x10545378bfb0eb2 0x16cc3f687fa8d93 0x11c23acc5511cde 0x18741a247cb8006) (w 0x1fee36183368c3b 0xcda2afc2310abd 0x115c47d485d81e2 0x23ec62787ca88af)) (q (w 0x260422e8ba31466 0x27431a48638002 0x8e4442808d09fe 0x2b40be83710186) (w 0xa2c14485130aba 0x1b744d9831f1e82 0x8e60e5845b0292 0x8e611c855d147d)))) (q (q (q (w 0x8e40a4855d17b5 0xdc628485908473 0x218c4c0823913bd 0x2a9426b8bce8473) (w 0x170c26c459184b2 0x17c224dc4910936 0x180a2e1cbd1197e 0x106e20d86830cb6)) (q (w 0x3fe07f83a90ead 0x277a1d4c7fb0dcd 0x1b9e0d086359786 0x277a3abc31b0419) (w 0x15b44404863810a 0xc8a440c7f10fde 0x13cc27c43238cb6 0x1fc428684b5896a))) (q (q (w 0x13e2191c3231102 0x293c23f84b709ae 0x1b2c2b6841f0cc6 0x22043f887ef0a1a) (w 0x12d439e43238646 0x1fc428688810646 0x11e403b84068647 0xaec32d85030906)) (q (w 0x107c3f8856d0646 0x196c20f89f080ef 0x9b427086b08577 0xac409782270026) (w 0x35d43018ac70056 0x1dc20f86bf0d82 0x16c422585030cb6 0x4c203426d9106))))) (q (q (q (q (w 0x17dc38e81930056 0x112c2d8826d083a 0x64e22c82bb1106 0x11ec40b80791105) (w 0x196c03b81930012 0x143c28d812e8327 0x64c29485310d96 0x1de32d8077083e)) (q (w 0x106c03c8dd90021 0x1b2c286877f0812 0x107c2948291022e 0xb0a08bc0770cb6) (w 0x45a0c9c01109e6 0x27c203bc0770b6a 0x1dc020865b080e 0x13ec5474041883e))) (q (q (w 0x1b2c35641178326 0x45c02041938f32 0x196c03b8193083e 0x143427c40418896) (w 0x15402b40778a1e 0x1062b2804080ab 0x17f202bc119066d 0x9ac1c8411785ea)) (q (w 0xbbc059824c8233 0x29620c9c2ff0fd6 0x1f6202dc16700b6 0x157437a424d8206) (w 0x9b611286ec84d7 0x2c8a148c109090d 0x1b1c2a285e7053e 0xaee39887ca853f)))) (q (q (q (w 0x20da161c3b10e3d 0xbbe3e585a101fa 0x157c364845f1981 0x7fc46982311e1e) (w 0x21ec34087c90f46 0x23341e686450dc2 0xbd628c840d118a 0x2cdc31e85970721)) (q (w 0xbd4191c1eb1cc2 0xbd650c83c9019e 0x22f202fc64500bd 0x73220ec2f501fe) (w 0x105430d868f0442 0x73620a840d1a0a 0x32e20e80cb019d 0xbd407f83c91219))) (q (q (w 0x2a0453442f58196 0x1f240d3441d8dc2 0x39844c4887b03d6 0x69e18586e1083a) (w 0x1fb444f8bc91969 0xc0d0441d8ab2 0x112e0018635083f 0x12e222fc00b1569)) (q (w 0x3fc48c447f8046 0x184c41783fa890f 0x119a25ac4f50d02 0xc0413b850916f6) (w 0x1e8402c8261019e 0x1d2445587710416 0x25cc1e681f10f8e 0x2434081863d1642))))))) (q (q (q (q (q (q (w 0x3fc1e484b51396 0x15443f68b1881ff 0x98604289bf0a16 0x26fc01180ff1199) (w 0xf2413089bd0006 0xf2402940ff896a 0x191406783030412 0x8b2029c0ff0c7a)) (q (w 0xc0c10480530fda 0x33c31f863d096a 0xc92029c0ff0c8a 0x8c130c5510fda) (w 0x33c3d380528603 0x8b2029c0ff0c8a 0x10b2116c885172a 0x46437e82090852))) (q (q (w 0x1a0465f87170c26 0x14c180863d14ea 0xe4208cc3c9096a 0xc064508cbf1262) (w 0x190c2db85a70459 0xc9631e80cf0722 0xc0419287a70e15 0x3fc02981190c7a)) (q (w 0x1662029c4b50792 0x3fe00189bd0fe6 0x1b1c37e87e308c9 0x1a045378a1d0d8a) (w 0x33c001866b01fe 0x18d425288d081ff 0x12d41e480ff13be 0x23441c08e6281ff)))) (q (q (q (w 0x21407f89df0c6a 0x46640a88a081ff 0x26ac180c5d31109 0x7c447d88b5040e) (w 0x274c25a8b2103d6 0x121c07f802311b2 0x189c532432593fa 0x238434382090d5e)) (q (w 0xbc4442847b0fbe 0x9fc3f68c570756 0x18ec28585511cca 0x12d41e48cbf064a) (w 0x3fc53a80ff0046 0x3b5c2b588ce81ff 0x81c38f83751a96 0x21ec3a785b70d0e))) (q (q (w 0x81e07f80530dc2 0x282213fc7ed1c4d 0x1b8443d874f1d56 0xf12192c0ff00a6) (w 0xc942d38ab1034e 0x14c25a83e30e0a 0x8ea0d3c10301fe 0x8ee2cb8523081a)) (q (w 0x1c7c2f686a707f5 0x82c0d385d90476 0x28240818b0906ea 0x21cc524887b0e9e) (w 0x14e07f80530dc2 0x12d402987ed1c89 0x12d4103827f083e 0x14e07f847f01fe))))) (q (q (q (q (w 0x21440a82610341 0x14e25a80ff00a6 0x112c329812510b5 0xfaa07fc0530046) (w 0x26f432280cf0c7a 0x5a40788652834f 0x233c4de80cf00da 0x69c07f8e5f0fa2)) (q (w 0x105442d8a7513a6 0xae20d3c3c900a6 0x69e0d380530b66 0x1af42eb8203053d) (w 0x122443642038d8e 0x3400984071652 0x1b1c101868702c2 0xcf43af871f0d7a))) (q (q (w 0x14c07f84150792 0x3f419141618fda 0xa1472283c50fa2 0x14c53a85d7197e) (w 0x16ec3f680ff034e 0x3b82103c1610b6e 0x44006801302b2 0xc6c20a820c82b3)) (q (w 0x37c74485488477 0x14c20a85130476 0x67c5fd40df840e 0x14c20a80df0932) (w 0x5842db820702b2 0xcf41e480ff0fda 0x14943098f5a81bf 0x56427a80df08be)))) (q (q (q (w 0x3fc1e4833d040e 0x37e0b085b70fda 0x21d407e86451415 0xa1472289a71cce) (w 0x2f4428480cf197e 0x29d406f8bcf0fa2 0xf2407f81a700a6 0x5842db85bb0fda)) (q (w 0x24643918dc081bf 0x1f420acc8d911f6 0x14c3c8416180a6 0x81e02982b8833f) (w 0x18241128cbb02b1 0x1b1436387110a9e 0x5665fd86bd0b2e 0x11344f4883501cd))) (q (q (w 0x32fc291840d02b2 0x1e7c10385970bc2 0x5b43b6876f1492 0x10540cf88fb03ee) (w 0x271c46c806d01be 0x58453a88b5019e 0xf2402980ff034e 0xadc13680a482b3)) (q (w 0x4fc2dd83ef098a 0x29d40ac80f10e46 0x4fe02980ff034e 0x124469f80b70525) (w 0x8840e9868c816f 0x1b1437f82fb016e 0x24620acc4150e32 0x1a3c1fa861b1b82)))))) (q (q (q (q (q (w 0x16ec47d872302b2 0x175c27b85ed0b2e 0x23640d38519082a 0x14c53a813f01fe) (w 0x32fc537413f8792 0x14c53a8415027e 0x1abc16b83e0827f 0xfdc30d8681114e)) (q (w 0x179419e8613033f 0xa54029841501be 0x17e117805e83a7 0x1b844398a49196d) (w 0x5840678645034e 0xb740cf4207827e 0x105406f85e5067a 0x22ea0cfc29500a6))) (q (q (w 0x3de28f80f501ee 0xd5434782fb016d 0x98c43a822b02b2 0x2de19e80e104d2) (w 0x84c3c2805f0e71 0xcf407081d3016e 0x1e8c06f85e50a32 0x21cc52480f710f6)) (q (w 0x58406786450dc2 0x14c09f85970b76 0x17e07f81a70792 0x2a402c80d910e9) (w 0x1214105822504ca 0x2a619f83090672 0x1d1437b84a31019 0x8c4117822b0626)))) (q (q (q (w 0x38407887610152 0xfdc1dd8207067a 0x16dc02f82dd033e 0x1f2420a80df0bca) (w 0x292407b887b0f46 0x33c32286e110e6 0x4fc2cb85bb02c2 0x3fc0d383c900a6)) (q (w 0x40408388ba80bf 0x165c07f805f0a3e 0x1b844398a490b76 0x5840678645034e) (w 0x32c291405f827e 0x23544fb88f701fa 0x1b844398a4900be 0x4fc0b080cf0c8a))) (q (q (w 0x3fc0d385bb0b2e 0x165c17a852280bf 0x16ec4e588ef103a 0x21cc1d386e08153) (w 0xf2402f80a91492 0x4fc0b081a701fe 0x399c0e6852280bf 0x21cc0fb83c51492)) (q (w 0x1b8407e8abb06ba 0x269c142806d0c8a 0x16dc2d3805f1c8a 0x3fc02985970b76) (w 0x4fc0b080cf0792 0x14c20a8a6f034e 0xf340368c2880bf 0x26fc3ed89e3019e))))) (q (q (q (q (w 0x7ac5ca89d90792 0x3fc3178a9d09aa 0x107c4508283095e 0x69c28c800300a6) (w 0x1dc297400380be 0x1f042c289b280bf 0x2bc18b87690b5a 0xa0409387f88153)) (q (w 0x2c9c46340a98152 0x2de5c188d8815f 0x78a065c2e1019d 0x44bc40df8286) (w 0x157471f40f792ee 0x36342d9881a820f 0x56610d80ce827f 0xe8a0b0c2fb07f1))) (q (q (w 0x68c3b1419f827e 0x1d6c2028587072a 0x155c1e985c10f1a 0x4946b741a3824a) (w 0x10ac0d141a78aae 0x68e37385c1034e 0x3a0d3c27d019d 0xeec43f41cd8e5e)) (q (w 0x1b8443d87c90682 0x221c38786b7130a 0x18a20e9c6e110e6 0x19f430442078612) (w 0x1914323872f03a6 0x168439788fe83a7 0x81c1a041d383a6 0x1aac3248b9e840f)))) (q (q (q (w 0xfe431c82d7173a 0x1c3c33e8a051836 0x168410387c3110e 0x23ec4c086ef079a) (w 0x29d40e989fd1232 0x161c1ba802d019e 0x1fec2de82ff072a 0x11ac4e341d38056)) (q (w 0x274a0e9ca7503a6 0x84e4eb82078e5e 0x5fc00783d303a6 0x194c2ae873b1aa6) (w 0x1b9c0908a75020e 0x24bc4d941078346 0x8c2ae8795001e 0x161c19d41d394ea))) (q (q (w 0x1b9c08381d28443 0x74e31f8f1c820f 0x9a4367820b0665 0x1d40b980cf10be) (w 0x306a115c14700b2 0xbfc31c85f10982 0x8ee17883fa845f 0x98631e8c1d0a0d)) (q (w 0x9a43ce8a490c01 0xc6413083330416 0x17c414982dd0982 0x18e411d85af07f6) (w 0x1643158a7513a6 0x4411780cf0096 0x1d473985d30bae 0x3c6b7814702fa))))))))) (q (q (q (q (q (q (q (q (w 0x27b211dc0230aba 0x1cbc43b86770456 0x8ae03a80cf00b2 0x2612130cc1d17f1) (w 0xb74130872f0456 0x33c025862b07f6 0x174c2eb8011045e 0x5f451f80751ce6)) (q (w 0x23240078d6f028e 0x41c11d80230aba 0xcda083c6e70346 0x1d5a0a3c1110636) (w 0x1ea445a41a38222 0x8be0a486148457 0x274a11dc9a1019d 0x98629983f10036))) (q (q (w 0xcec60083190419 0x99624d85de84c7 0x41c299815d0d52 0x3ddc2b98587082a) (w 0x98c0bc867f032a 0x275a134c5731ade 0xdba136c0170ef6 0x14b407587e309ee)) (q (w 0x81c136427d88fa 0x6a136c415001e 0x9f4136801b8002 0xbfc17d862d05aa) (w 0x14cc0ae867501d2 0x98c1ca8587020e 0x5e46b78bc304d2 0xc1c0ee83f881d3)))) (q (q (q (w 0x3a60bc80e9040a 0x41c136c5330035 0x274c103844684fb 0x3a42b4871b04fa) (w 0x105400781070a66 0x3a65e1826904c6 0x98c20a8213001d 0x35bc04642079786)) (q (w 0x84e7168569099e 0x14cc5e1801b040d 0x9a40748213020e 0x9c1d4401b8cfe) (w 0xbfa013cd510aea 0x1eb413040e99b9e 0x3c083853302ba 0x9c41fc861b082a))) (q (q (w 0x5fc0bc821b01d2 0x6c01383a11ade 0x982074c26304d2 0x3a42b48a630f9a) (w 0x3c1ca83a1020e 0x9c1348263082a 0x130c4e9401b8036 0x6e22e801a804f)) (q (w 0x3a67bb819504c9 0x11744bb80ff0399 0x6c09281070002 0x6c0928533088e) (w 0x2c1441040ff820e 0x27f20aec57f00d6 0x15cc07441cd9786 0x29b433f845d04da))))) (q (q (q (q (w 0x41c2998bc31142 0x3fc00d8125023a 0x1632080048037 0x1ad203ac075019d) (w 0x214444a86190c22 0x20944148ae5089e 0x16e427e8ed881d3 0x41e51f85ca81ff)) (q (w 0x33a08fc11f079d 0x9e406742078cc2 0x86e55b80ce8427 0xc5c2c2810f1b0d) (w 0x7ec0f7889c84c3 0x243c000891884c7 0x8ac4d942659222 0x224418684cc8457))) (q (q (w 0x9a609d8145002a 0x22f2138c3170ecd 0x22ea13cc1f903de 0x242a13cc279095a) (w 0x484088801503de 0x243c000891084fb 0x115c0f7826484ff 0x9962b485750aba)) (q (w 0x242c0fd807b1139 0x1ec44d428391be 0xa0c0f781f5002a 0x5e46b7817f0276) (w 0x1b5c131845682ff 0x5f41a784eb00e2 0x49413e81310c56 0x4c618b826502fe)))) (q (q (q (w 0x22bc45a80011159 0x49422b81fb02ff 0xf741a786d70f26 0xc5c03884610092) (w 0xf8c2e882590282 0x1b9a038c1310176 0x22845f041ef8002 0x29b2131c1ef13fa)) (q (w 0x49413189cd0b26 0x96403881750466 0x4c40a080bb0ba2 0x26cc000880880e3) (w 0x48408887770aba 0x5040ba817d0466 0x202400088848177 0x126408a849f18aa))) (q (q (w 0x4440b987770926 0x4560af833d0242 0xeda090c55d03dd 0x1d1c0cb81a30bd2) (w 0xf8c09089b31142 0x1ec2ba855d0ad2 0x82c3a980208243 0x8618b87870bd2)) (q (w 0x4844e68593004d 0x157422b81fb02fe 0x9bc10085690aea 0x50403880bb022a) (w 0xf8c0af83170262 0xdc4b8802080e3 0x33c63b887b0f46 0x16408e826f0ae6)))))) (q (q (q (q (q (w 0x863db81410fca 0x46c0008df31089 0x15a43f28021189a 0x80447c826f0aba) (w 0x1c40a0811d07c6 0x11842f487528043 0x1fec1a840bb862e 0x26cc10f802b0ea6)) (q (w 0x80447c80210176 0xf8c0a08c470fca 0x30d2010c071023a 0x5e42ae85690802) (w 0x1edc007811d188e 0x3154442400f80e2 0x124c24c849f0002 0x52431186e704d2))) (q (q (w 0x8aa05dc13b028a 0x9a208ac91903ea 0x9fa08dc9630002 0x1ec195817f03ea) (w 0x5c462a81150236 0x3c0a481450276 0x3e01080710352 0x3c0d480bb02e9)) (q (w 0x1d92007c071023a 0x18a443540218dae 0x7cc0078b2680e3 0x1ec399891c80f7) (w 0x338c0a8824880f7 0x235c29787fb07ba 0xc5c2da812b0e12 0x1ccc22340bb8d82)))) (q (q (q (w 0x2ee36e807b0176 0x34a08ac7510ea5 0xeb442281511846 0xc5c10f83a50132) (w 0x16f40ea81c08237 0x18a4422411d8126 0xd440a8814b09c6 0x6a418b811b0ea6)) (q (w 0x218402480d28237 0x1d4c2d680990f82 0x20c41a8834f0c2a 0xc5c08d800104e2) (w 0x1ec36f817f0a12 0x3c05781fd0176 0x16fc54f404987c6 0x4541a840498092))) (q (q (w 0x1ec05d804902aa 0x1ee08a83988093 0x24e059809304bd 0x24c1408b7f06e1) (w 0x2cc0a8823d058e 0x1b5c3b382808127 0xc5c1ee80930696 0x266093811c8127)) (q (w 0x1b4458987031b0d 0x102c5ca86d71be2 0x127c20484930932 0x1c242d680990502) (w 0x52c0a88155062e 0x2d6448640938126 0x244c36b80cf176e 0xc5c10680f1172a))))) (q (q (q (q (w 0x242c0ab891105c2 0x1240f989190f82 0xaec46840998b5a 0x9c106843102ae) (w 0x1c240d4809911ba 0x12404985ad062e 0x7cc46c40bb801e 0x1e04740411b9232)) (q (w 0xa3c02680470e52 0xef43e080991216 0x24c08d81f303ca 0x36a04cc00f0092) (w 0x7cc04c83b109a2 0x3c02480930236 0x6a40f485548133 0x142416480d6823b))) (q (q (w 0x13402387290176 0x237408d811d0012 0x3c02480930132 0x52c2188070808f) (w 0x22640fa88bd02a2 0x11c0d4800f062e 0x52c3b3886e80e3 0x1c40fe8adf02a2)) (q (w 0x22d2023c317008e 0x1240fe8adf00f6 0x45445e4071808e 0x236444c839903ea) (w 0x11c024800f00e2 0x12400780b680e3 0x204c04d80d280f7 0x4f43a9817708c2)))) (q (q (q (w 0x2212049c5090162 0x94c0c88d2f0136 0x197c05486bd0d82 0x14241a887bf0692) (w 0x1f044d940998126 0xf743a985ad043e 0x2e0c48c80930132 0x11c038807b03e6)) (q (w 0x7e446c40478092 0x7e40ec404991f6 0x3c1f180af008e 0x845c98c5080e3) (w 0x54403880490dae 0x86007804704f2 0x28042ad86e91775 0x94a03dcb9502aa))) (q (q (w 0xc5c1a786151be2 0x982049cb950dae 0xc5c3fa85fb0bea 0x34204cc6d7172a) (w 0x75c0ed80950052 0x43c3a9879303ba 0x37c404c862f04c2 0x24c0a5886b0b0a)) (q (w 0x22ec0fd889900f6 0x8413c83e3062e 0x1c402486d7172a 0x94a03dc00f008e) (w 0x24e18b834f0c2a 0x2662aa85fb09a9 0x5542ad86e90125 0x1ec0fc88ff0132))))))) (q (q (q (q (q (q (w 0x1c40248b950dae 0x3c02382790042 0x140c32d8aa6801f 0x11e1bb89848043) (w 0x1c60818c8508e1 0xdfc03dc46f019d 0x24e5ca897b120a 0xc0c358830f00b9)) (q (w 0x1c347b68693065a 0x82c2e78ad50d6a 0x214444a8d751d7a 0x1984731874f1002) (w 0x20b44148ae5081a 0x344c4118359019e 0x384038809306fe 0x25ec21a83bb12fa))) (q (q (w 0x1760818471172a 0x1a4c45185090d61 0x22540b2872d03e2 0x20b457284630ee6) (w 0x24142e78b8506b2 0x1afc16286ef0f9a 0x33c73183031d7a 0x40c02e863d0c86)) (q (w 0x25e459f897708e2 0x6c42b3897b118a 0xeec5ca85750ab6 0x260425f8c0280bb) (w 0xbcc491405d80ba 0xc43240718ad2 0x21442440939432 0x21242028e6e8133)))) (q (q (q (w 0x33a04cc09910c2 0x2cec42340a98cd2 0x1f2a049c8490126 0x124434a40af971a) (w 0x2ee280857c816f 0x54a068c5bb0585 0x1a7402840d3862e 0x35e2c3819280a3)) (q (w 0x77a087c5870fd5 0x13943e5411587b6 0x45e38a8116823b 0x33a090c2f7019d) (w 0x854067412585f2 0x4f617580ce8263 0x33a0a5c303019d 0x193c06741518cba))) (q (q (w 0x59618280ce82a7 0x33a0b8c2ed019d 0x1fc0674087810e 0x1f603e80ce80ff) (w 0x33a03cc079019d 0x9040674173847a 0x5de12280ce82eb 0x33a0c9c217019d)) (q (w 0x20c06741a3843a 0x6c612180ce8107 0x33a0e0c275019d 0x9ec06741d584e6) (w 0x33e13b80ce83af 0x94a0ecc25704a1 0x95c11341db84ae 0x23612b808c83bb))))) (q (q (q (q (w 0x26ca047c257011d 0x1a0430186590126 0x24e424840b080a 0x7964d981df925e) (w 0xc443d841e98cb2 0x1f240488b410686 0x181a0f7c6e110f6 0x203c4d941f582b2)) (q (w 0x26ca0f4c1e903be 0xac40ee41fb8e6a 0x75a100c6030c0e 0x29d44d942158296) (w 0x87600d86f2842f 0xee210fc1510c0d 0xfec1fc822786ca 0x1cd4423814b061a))) (q (q (w 0x102c202821f0326 0x218210fc0930e0a 0x104420422b83d2 0x83c23a42338c8a) (w 0x3c419783290de2 0x15a400a852d0716 0x10d43a7884d061a 0x21a443d88710812)) (q (w 0x210410086490dc2 0x101440383fd0082 0x87c11980930816 0x56049821d0456) (w 0x8aa0fac15103e9 0x5410ec8450002 0x87e1038d50802b 0x8ae00a85751365)))) (q (q (q (w 0x8ac00a86eb1365 0x5600a89b30cb2 0x14a2100c6590401 0x16d420c84d900ee) (w 0x1fcc103422b880a 0x21a436088650dc6 0x2e5429680611d32 0x8ac09781e5080a)) (q (w 0x8ae0f48861002a 0x14b4119c6c11b85 0x24c09787351366 0x8ac4238015080a) (w 0x4bc1198a02825f 0x8ac42381fb080a 0x159c0f2412f8126 0x14d4597412f825e))) (q (q (w 0x18421a8b8310ca 0x21140f488610296 0x21a400a886b025e 0xf0442541e5972a) (w 0x21141c2810316de 0x24c00a886b025e 0x24e0f288471772 0x24a097c12f0439)) (q (w 0x101409789b30402 0x1fcc5dc40938816 0x2e544348b7f1082 0x24c205840503ea) (w 0x85c430412f9366 0x77e0ef812f825e 0x1ac20f2c5db0541 0x13d434d85ff02d6)))))) (q (q (q (q (q (w 0x16942da810d11fa 0x16d41a389990b62 0x3a920b5c5ed0c92 0x64415281c30066) (w 0x17fc0b488fd01e2 0x43445b85a500d2 0x13d427e850900ee 0x27ac48d899902d6)) (q (w 0x173c72f816b97fe 0x36c4fd87cb0b8a 0x7940b5419193c2 0x5ae48d89e10f96) (w 0x12f20f2cdc713c1 0x52c2e441f58aa6 0x27ac320807903ae 0x93c04441fb8aa6))) (q (q (w 0x112420b40898362 0x6c6044804103f6 0x7ee0928193019d 0xc7402a8219127d) (w 0x27fc3ea81fb0526 0x191436d85f70096 0x6c44e484bd03ea 0xc741a740558112)) (q (w 0x17dc3ea81fb0526 0x52c49f40898db6 0x22466681a3019e 0x1a940e0408993fe) (w 0x3334015802d0c16 0x19ec0c981c08363 0x53c0f441fb8296 0x6c40fd8a4c829f)))) (q (q (q (w 0x18cc27084530112 0x7d432286db0bee 0x53a044c9c9097a 0x53e02084170106) (w 0x19040a782151499 0x10420b81b513d6 0x3f450540898112 0x48403e80d8829f)) (q (w 0xf5c5264095812a 0x7e40b089988243 0x36c4fd80fb1576 0x4c43fd85a282c3) (w 0x23f409081610806 0x2c45e2809911ae 0x27ec14580d5012a 0x266204ac41701b6))) (q (q (w 0x3c455d81f907f2 0x254149819701de 0x143c46b812111fa 0x1f45e28849063e) (w 0x2cc06d89fb082e 0x36402c80d50162 0x143c5a8808e80fb 0x2e2d8815f0016)) (q (w 0x2c04c8683012d 0x2e05884170b62 0x17540cd87010b29 0x2c03b810d0b4a) (w 0x2d405984170526 0x1824348805e8017 0xac01680291d5a 0x2122014c0d9082e))))) (q (q (q (q (w 0x105c014808f0ade 0x36403e800b02be 0xd9c06a80b50162 0x2e20b80d5016a) (w 0x147a014c0550111 0x2e540c2402b97c6 0x4940b8829280ab 0x1f62eb830080bf)) (q (w 0x22634184250c15 0x10a047c50b1815 0x1a0c5fc86b30296 0x2144e484fd016e) (w 0x10940478495137e 0x10e31e85650b62 0x264404ac14b0d65 0x1a0c14c84bd0e6a))) (q (q (w 0x23c24a84fd016e 0x18f42b285b1084a 0x10e02186450c7e 0x1aca04cc495016d) (w 0x1f64058c8b502ca 0xe1419787bd0ee2 0x3c427e88d9132e 0x3ab438b89fb012a)) (q (w 0x82c0ac86a30d8a 0x190c27e80890d06 0x10c4e3809913d2 0x109424a84910c7a) (w 0x159c2b285690b62 0x52c0a886b28087 0x2ce27e8683012b 0xc40ee84970145)))) (q (q (q (w 0x6e477780be8063 0x3ab401780a3037e 0xbe10c80310c12 0x17cc3cb8d2d0c3d) (w 0x23ec30483bd0d26 0x28415782b30d5e 0x13f4263802f05fa 0x260421a8043116a)) (q (w 0x15a446c80b30fe6 0x277c4f48565138e 0x159c2d88425011e 0x192c0ed402f8d06) (w 0x1f7c1fb847b06a6 0x1b34756830708ba 0x28642b486090d7e 0xc40ee862c8063))) (q (q (w 0x131c04d809d0432 0x1a0c01784ff012e 0x277c05987f31302 0x271c2d88425011e) (w 0xbe2b389e90aca 0x23c4ef808510b1 0xbc4cb85b1084a 0x11406a402f8ace)) (q (w 0x264017403181b2 0x10e0948280805f 0x195a022c12b0441 0x1fc78b408f8bb2) (w 0x5f40a281de812f 0x4ec24e40999e1a 0x26423081de8137 0x26403a81de813b)))))))) (q (q (q (q (q (q (w 0x3b7c4298d6a8143 0x28e0a486dd0692 0x236c4ea81071305 0x2fe0ed834a816b) (w 0x54c2fb81a3168d 0x4366d787de81df 0x5f2090c2c703b1 0x27d404c413180ea)) (q (w 0x51610386ea8133 0x5860d38b870425 0x4ba0b2c2070dc9 0x79c0c6818f0cde) (w 0x54c0eb412f83c6 0xdf43e9417182ee 0xd2c15481c0830b 0x65e26b8afa831b))) (q (q (w 0x34a0d8c9ad0a9d 0x34e1d082ff02e6 0x2d7a0daca490521 0x1044e541b99de6) (w 0x6ec2268630837f 0x1b1458b41bb996a 0x65e0cb81b083c7 0x6c60a981750fa9)) (q (w 0x21ec3e482311619 0x7a20fac871109a 0x169c00680110026 0x8240bd41e98b6e) (w 0x1b1402f8603162e 0x1a045378a1d06d2 0x297c370417b82a2 0x10dc652887312b6)))) (q (q (q (w 0x1acc02f88a7073a 0x165c2dd81e909ea 0x275c04281a102f6 0x10740a886810e66) (w 0x7ee39980850342 0x80603582e70ced 0x23743b0810301a1 0x17b42ec891c81a3)) (q (w 0x2374068833103e6 0x68465a84fd1db2 0x1ccc4e58645010a 0x68450e86fd15f2) (w 0x3c220f9c681010a 0x261411486dd062e 0x1ac173820104ce 0x1ccc2ae82051172))) (q (q (w 0x7e419842018c8a 0xa4410088dd01a2 0x16ec0f488ff0bae 0x1e8c3a78a4903e6) (w 0x27b45af887b10e6 0x191434080850342 0x3b2068c7331396 0x10f40ee85fd0d3a)) (q (w 0xa6c01c8a6f143a 0x17dc5ad81ff12b6 0x2140d080d10c92 0x7ec340873313ae) (w 0x1ccc04281a1083a 0x263400186d281a3 0x80c6e68cb083e7 0x8c2ae87ed143a))))) (q (q (q (q (w 0x7e606880850342 0x40c3e7840d1329 0x7ee370887b0e9e 0x241a100c98b0c7e) (w 0x22940f58dcb0bb2 0x1b407e814f1576 0x684537817b0aee 0x3444c581f3010a)) (q (w 0x2644463863f0402 0x7e406881f31316 0xae40fd88c48403 0x8040018a1906f6) (w 0x7e606881f303f2 0x56408b8637162d 0x18740fa411782a2 0x21ec3e483cd0abe))) (q (q (w 0x7a42ae8bd083f7 0x80604281a103f2 0x231c07e863f1d05 0x262c4c88a8d0402) (w 0x7e42cb80d103e6 0xdec15f8e828403 0x80400180231432 0x6840fc85970b76)) (q (w 0x7ce06881f3010a 0xa6c01cc03903b9 0x19242fb8b5b03fe 0x7e60f9868102f6) (w 0x1a74340803701d9 0x6840f981f90766 0x7ce0f9895b010a 0x344658865b06b5)))) (q (q (q (w 0x2140d0892b0fda 0x3460f983c903e6 0x6840f9889f03d1 0x6843ac80d1010a) (w 0x23240ef40d1810a 0xc5423641f39112 0x29320fcc4ed0a12 0xdcc4c141ff81a2)) (q (w 0xddc4c1420193d6 0x81666a8bea8407 0x8264f587f31305 0x7fa10bc3f903fd) (w 0x340ef421d8436 0x17ba006c0130022 0x16840dc40118ad2 0x233c46988bb0ad6))) (q (q (w 0x344079401391b6 0x157420082e481e7 0x7ec48d41b981a2 0x7ee4ff89eb1306) (w 0x1cbc4c2813913ad 0x4e637080d103f6 0x111206fc0df01e6 0x2ffc4eb41fb81a2)) (q (w 0x344239422181a2 0x2f4c2c580de8457 0x2f442f58357001a 0x85c0a581fb0372) (w 0x6944c140df83fe 0xfd41ba8a09194a 0x37c5a580130ad6 0x376c43d88730e9e)))))) (q (q (q (q (q (w 0x34410b814b05e2 0x4e115822103fe 0x260c48d83cd1e1d 0x27b206fc9ff13d6) (w 0x37c3978985147a 0x8746ed887b0f92 0x7ec06880130bb2 0x2f4c1dc40138456)) (q (w 0x16441b2800d1246 0x6e41fd8bd106ae 0x7fc0a581fb01a2 0x1c3464f8d348467) (w 0x282411a81850712 0xe3c64c81031612 0x26144f688dd0616 0x616070872f13ee))) (q (q (w 0x1f243a78a490406 0x8cc370887b10e6 0xeec11080f301a2 0x6bc0f0423d8026) (w 0x162c09c8aa50286 0x17ac1ab800d17a6 0x7ec07981b917a2 0x20ec4c14139847a)) (q (w 0x292409c818513d6 0x21ec43987c90e9e 0x3cc068823d1bb6 0x4c1dd822b0442) (w 0x3405981fe8273 0x7ec09c85d70ba6 0x1cbc0c08984830b 0x376c43d87c901be)))) (q (q (q (w 0xeec09c85d9030a 0x8ac06881fb0026 0xdd468288b68027 0xc2c07d89890f2e) (w 0x3444c188db11fa 0x21ec3b9822b03fe 0x23fa06fc0f30dc2 0x1cbc4c288dd0df2)) (q (w 0x1b8443d874f01be 0x10d40fc40df81e6 0x2cd209cc9eb11b6 0x27b446e88b9086a) (w 0x13b40d081390e5e 0xd7c2f68dcb0aa2 0x21e440180df0b6a 0x3cc11580d10dc2))) (q (q (w 0x3445fb40df8026 0x60620c800c8273 0x6162a885d70ba6 0x13d40f0c5a50019) (w 0x15a400884190bd6 0xbcc5e8800c8023 0x11a0fcc551048e 0x3cc06882030e5e)) (q (w 0x34460142038776 0x4410180de847b 0x31cc4f540df8026 0x1cbc63989ec8407) (w 0x1b844388a0d0406 0x80e079822b01a2 0x4c10181850341 0x22da009c0df0b8a))))) (q (q (q (q (w 0x372a06fc91b0122 0x53c45b850901ae 0xb7448d83f70d76 0x27ac1188677165a) (w 0x1e8c3e4822113fe 0x1b406886e110f6 0x8ac079823d043a 0x7fc009801b0272)) (q (w 0xfdc2c3866c830b 0x1cbc4f6867705ba 0x88410e806d030a 0x21cc524887b0f46) (w 0x4e4079822b0dc2 0x8f40ff80130036 0x80e0a883ca830b 0x19fc06f850907f6))) (q (q (w 0x4e4079822b01a2 0x7fc0a581850036 0x161c47f40df8026 0x37c3978b8d07f6) (w 0x21cc52482210296 0x6c09c80f30dc2 0x27aa06fc1ff0026 0x1b8443d87c91e22)) (q (w 0xa5c1888f268483 0x19dc19f84330582 0x8c407381d303ea 0x90439789f713da) (w 0x6141dd80df00da 0x213443d87a30f92 0x8ac06886e110e2 0x4c00d813901e6)))) (q (q (q (w 0x80206fc23d03fe 0x7ba0c2c9ff084e 0x39c33b82c1052e 0x27dc4f6891d0462) (w 0x1f2403681850e5e 0x21c4426887b0f46 0x3cc11580d10dc2 0x7fc009801b0272)) (q (w 0x7ec06f85d9047a 0x175c2e9800d0166 0x37e0ff81fb01be 0x7e447e84dd1235) (w 0x82411881a10b3a 0x8f406889ff13d6 0x4e4115806d01be 0x6160ff80130036))) (q (w 0xb0414b81ef1239 0x68464e80e703f2 0x8c43e487a3109a 0x27b443d88710fe6) (w 0x61439786e113ee 0x4e411580f300da 0x8f40ff80130036 0x18581be))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885333),(1,16980123703),(2,544992185599828009),(3,262469585601352522006712885273),(5,343040186924387554483210459249769632825369),(6,14631420108),(7,100609676443681),(8,14899912857),(9,1035937877672796213),(10,84122438516868),(11,11073994836),(12,933433086857085603257308643353),(13,12953264180),(14,16710549528),(15,65894427081281970336161856),(16,16980492489),(17,139102650900633),(18,490938544308133925),(19,116556286296088),(20,76170886749221838834835561),(21,122416283436329225825755142),(23,119311307481208),(24,936845489248239751),(26,1459212464192790532),(27,15503646772),(28,887303695665373225),(31,129661205255272506666983444),(32,1745097),(33,614082641537667584993763958904),(34,959372834509135924),(35,6715182362910758780981),(36,9150287705672744706081),(40,1040435979339817095),(41,139101173375029),(42,16710942744),(43,959364588171845684),(45,123622995529543825678925849),(46,65592121789856924073115701),(47,12483698728),(48,16711688264),(49,1261048031395127301),(50,15503909065),(51,10330415394599534272529),(55,127007486189734),(56,8080633276020989206681),(57,56496185765067893469347983654979158020),(58,84121834545192),(59,117112150016204),(60,110510113611816),(61,106113543675944),(62,1117015317564457080),(63,84121834528808),(64,963883033689268357),(65,110510113595432),(66,2072663),(67,110511187370024),(68,127557644689572),(69,9224241334397867106356),(70,7379346223155702169641),(71,7932969240991861260438),(72,4464580480333213016081),(73,80273342496821),(74,129756332302376),(75,117108257103912),(76,972894629782560904),(77,972894629782560915),(78,7969849224387309486212),(79,619033495848994622512118792325),(80,7969817682696773599272),(81,69521204589664903871520921),(83,130302598054029),(84,15638011944),(85,47522051017481406482645614444041871364),(86,1108005919353659542),(87,1531271707766267929),(88,74962108724259270552780816),(89,13758898216),(90,5111736737828219481690932295155736),(91,127008224485581),(93,923344037020311688),(95,609136019573621941037566050345),(96,9298122889581065871412),(98,89464975092337560468619289),(100,138546787024920),(101,103366374359080),(102,99136381680793537099407385),(103,8560081975006121230376),(104,2072697),(105,9076667382909312073768),(107,66800826248541567678816308),(109,16913473660),(110,31133049917344037193621529),(111,1035944475951022201),(112,1491011),(113,9335070434673411792948),(114,11363757328497979400217),(115,89464311009554755215458329),(116,56993226487386434706685604706931613735),(117,972894631594926228),(118,71939794170722952454520884),(119,127007888285736),(121,126457259958377),(123,963886880704634934),(124,16711753881),(127,118211258589337),(131,69521204589672051368190105),(133,15503564852),(134,4462664967283387007182228157538357),(135,62871669760841433184608308),(136,84122639949876),(138,609128765908023778373759320208),(139,9335047911177783246888),(140,1139547059529130104),(141,9150296712871999447073),(142,3210116314928714588185),(143,14295474329),(144,819752450168766505),(146,11879686184),(147,86321663090740),(149,117108525670452),(150,127557644099636),(151,549702807765536656959577555064),(152,972861642218987560),(153,954848893111279669),(154,7822122130718134927413),(155,1071984270166769830),(156,10201538584),(158,106114751782952),(159,2072825),(162,16711876648),(163,90170222338100),(165,12953460776),(166,968361341193584766),(167,36573843348931777044553736),(168,1908776),(169,15638257704),(172,11073388584),(173,127008023060676),(174,17281728725311295388871088463302262801),(176,70126183859667699789512744),(178,16712122408),(181,25579088838501419901469223519719443660163875323929),(183,14430052511),(184,1040432131048800296),(185,100617059360808),(186,127005338427432),(187,127005875298344),(189,1139531666232508456),(191,1117010369560313872),(192,119861264687310),(193,1117010369560707136),(194,1035937877672796201),(195,2150128559605231334346751075393563),(196,51177427936563469212387985891740778502),(198,609136623999638260204197675048),(200,343040185281366277900021572933057113235481),(201,11611185192),(202,14698487961),(203,609137833884810180351634047126),(206,11363757328498918924313),(207,16980295766),(208,14362288214),(209,11074052136),(210,6715317473097865142326),(211,1044931881580167208),(214,9150575966840859910264),(215,126457260597391),(216,1108012517094187048),(217,3800421132487614701609),(218,15385971805252921761821),(220,119311239946361),(221,609136625549358439173298159742),(222,14698602709),(223,14295220296),(224,1044931881714614312),(225,8080633258427125235852),(227,66498447197157976588894352),(230,10268688504),(231,9150125540347669291039),(232,609134811717835086471494066354),(234,792724804889280552),(235,1044931881714384936),(236,819750800901324841),(237,1035923583015108649),(238,774709854475821097),(239,9798992004),(240,121510330745036),(241,139105067139236),(242,9298122851647713247326),(244,139103053734094),(246,1035940627727196213),(249,118210990121106),(253,14363033721),(255,1572985),(257,114362028630056),(258,13909227877681059930137),(259,16712015912),(260,76170812957718852141654057),(262,103366039601204),(264,120410483187869),(265,1044926384022028328),(266,1044941227563221032),(267,12752126073),(268,106115691372716),(269,12953567272),(270,12751675432),(271,16711360552),(272,14228070484),(273,589329584920792344876689965190),(274,11074052148),(275,9298019304593834606645),(277,13422764104),(278,981897982155620454),(279,9076766458802043297844),(281,4503219879040666292059715739754536),(283,463918594066366471),(284,614076595801589187452196012063),(285,136905708208168),(286,12214804534),(287,414377896908627985),(291,118761685885087),(294,84627943648315083336130577),(298,1035927981531652233),(300,968387183005393049),(301,110513871790191),(302,1135013221251383324),(309,999917328870596761),(310,74960780333478496520822869),(323,1806001728584532012),(326,9150490368207477612664),(329,12483674284),(332,139103657705574),(334,120960776331471),(337,108206203155103788065808425),(338,542282119628050410523604418692),(339,136902687572054),(340,12819341489),(341,1139538264241840329),(349,69824827531329),(350,11363757346091440709661),(357,8523368657784785150085),(359,12953444519),(361,127007486189744),(364,131402243891334),(370,1135026413377650809),(372,11216408561937858002960),(375,391859901187727385),(377,120411020501151),(383,106115557081140),(395,12282388532),(396,12550823988),(397,12013690932),(400,118761685901457),(403,563009332753899549),(408,36573843294895179055702036),(410,1000348642166891808214816595972),(412,846774597487591476),(413,103365100077108),(420,104465886920854),(424,1107989974219931700),(428,3800421139085892550676),(431,122060287942813),(432,15503827145),(433,4611965271844411645977),(444,5050849887980551291345372323323929),(447,31133049971391630768676889),(451,1044953874296266888),(454,15839584420),(457,16980189360),(459,106115557081245),(461,842263300809064500),(462,139100906020916),(465,16644751446),(470,6936691930377072246836),(471,139100905906228),(473,139102986289204),(474,7084410015748688412725),(476,9298010295745312423989),(483,4611924736697375596552),(485,127557309030589),(492,1044947826982265005),(495,9076662876008936013876),(498,160950945486684027767822196756),(499,3210116310531607797785),(505,124807321936022),(511,9224371956382669447322),(521,1261054627659587589),(523,138552828133500),(524,14497259725),(525,15168282825),(528,118761551667348),(534,954875284611965060),(539,702630816807034901),(543,3468402264857574285337),(544,1044953324943122615),(545,14698610896),(551,1878068121399910453),(554,1035941177416278150),(555,1117010369560412188),(556,14430150857),(558,12953509940),(571,869299744128032933),(573,702645114753835061),(578,1139508573870653492),(581,139103791775908),(582,8560325190828690899118),(583,15053020595190753755202),(589,1135025867581939868),(592,76170517971993845298725020),(596,11363577191111229612061),(597,106115691372596),(600,1139548157161881652),(601,8117436684477735870612),(609,136903425425432),(613,188022327484495),(617,1117014217448464504),(620,14765719759),(621,995408780702490758),(631,11363757328498919055401),(632,9297843628468399939605),(643,8707908164362255843521),(650,2029367048981818015752),(651,609136323133382041685091147919),(654,314462462345625762575249825817),(656,136902620020800),(666,12953452605),(669,18135916674775370298499092),(675,1337638912008699935),(677,1117014217918627960),(678,118211393167510),(682,138555176247361),(689,16711868569),(693,702645110458195989),(701,869299193499730077),(705,14899970255),(707,106115556941876),(708,74357129233564151250870431),(716,116556286443604),(718,118211795460148),(724,122060488810641),(725,139103120851149),(734,103363288014900),(737,9335169512766306910328),(739,12618144960200965808201),(742,139100100599860),(750,9076784491345179041942),(764,12953313437),(765,16980582613),(766,139100905914420),(767,1261048029784514577),(775,562996686222671901),(781,106115691282591),(785,100615582687284),(786,864774699862695960),(789,118758464233607),(791,1139528367697231896),(794,117658012811350),(795,124807187562548),(805,1135011021691519029),(806,74961333785319406343454750),(808,15503909071),(810,118760746303624),(818,423386195406520328),(819,1117010918578036856),(824,13758963876),(825,93698687734529903271772181),(828,130857722978449),(829,1040437629076996246),(831,12953313332),(836,139102986444973),(837,15503827140),(844,8191322758108935544991),(848,131407076245678),(861,869298640253255708),(883,14362550358),(892,11363757329598631878681),(893,1139542110049198132),(899,127008022716569),(901,139104932757704),(905,4464580469338096771097),(912,4685864846376405737503),(913,9150287705672744869909),(917,572004985123282975),(923,4685864854621132136473),(927,106115489980583),(928,1878028534149185555),(929,1823994134176776196),(933,1261048030589820948),(934,3383607),(935,3547445),(937,105015642783903),(938,8117436673482283974708),(940,16980304085),(942,990911779219087566),(944,702645113209921557),(947,97867072053300),(952,3514649),(953,3547417),(956,3416349),(958,3514655),(961,139103052660764),(964,3252517),(965,131407546138844),(967,131404123218092),(968,16979828788),(971,10330505473189151449105),(972,1044959371853865012),(975,3481897),(976,1261054628464893960),(977,3547433),(978,1261048029516038151),(981,1819512527466643500),(983,12953551031),(986,9150301217023463555192),(989,2213857015963857395732),(992,103364630306868),(996,3547447),(997,8322211925),(998,106114684649631),(1002,9076843046387410395302),(1003,9113736524087724113972),(1006,1071984268623224977),(1011,1117011465515278456),(1012,3252549),(1014,2072795),(1017,463918595274367017),(1019,14765719697),(1023,954875284611965065),(1025,3514697),(1029,14610298737421724516418),(1031,16712007895),(1032,106115490046097),(1033,1117015316825890936),(1034,16980287641),(1036,11400551742402673942569),(1039,3514709),(1041,3800443658184346378260),(1043,18135842811238431282331656),(1045,11363577188362450542621),(1049,572004985123160095),(1052,693321382779867144933582512148),(1054,1117013668363755640),(1055,9150337241971252297848),(1057,169878237913126),(1062,3383655),(1063,4685864837028946092057),(1066,918838238302544004),(1067,153941627314184),(1068,138555109081153),(1070,97867541151765),(1073,139104865665144),(1075,93997893576640946013151252),(1078,1130522268155822230),(1086,127007083143303),(1090,1117012568181407864),(1091,3416445),(1093,131407143190700),(1095,3383679),(1103,14430101705),(1104,1139547059529613432),(1107,16980082875),(1108,9150409303414520447096),(1113,32039854998555396720312336),(1119,1040449724912705683),(1125,8117540287059971874949),(1131,959367336615452819),(1141,4827787959666002072814074915397640),(1162,9224371956382870790301),(1167,391851654649405478),(1168,9150485859658302169097),(1169,105015575683230),(1170,4685864841978359226399),(1172,31435023117833409923325960),(1177,9076770979995400183955),(1178,923346238124040346),(1189,9150548947438628757597),(1190,122060086575261),(1200,8191210155471250104462),(1201,824242854582845526),(1209,1396185707164639263),(1220,4464580473187864035348),(1238,1062972121566273712),(1241,1116972980930379896),(1250,135255434059974),(1261,7181353014),(1262,8560307180278673342613),(1282,12953534641),(1283,3468379737510031597576),(1284,11363577188362450542617),(1286,3383639),(1289,154485544902706),(1292,16980123831),(1294,16980590812),(1296,9076667379609167405107),(1298,7932955736241568268447),(1299,170428463505461),(1303,99135717629532080812924953),(1304,139104798736604),(1305,12953510045),(1307,119305065267224),(1311,972895729294188679),(1316,3416405),(1317,9150454360303662465054),(1323,12953452607),(1328,106114684592287),(1331,14765719753),(1335,16980345020),(1338,2040023),(1346,227057674674239),(1347,169883070029887),(1348,16711868629),(1349,1139540462862106693),(1352,3416373),(1353,16980222140),(1354,139101979771037),(1360,1261024940040331272),(1362,118210788843673),(1363,139104194724048),(1367,860291444891771038),(1373,4464580457792821952520),(1380,11437553318590417354790),(1382,9298028311793223303196),(1383,1044959372659728548),(1384,9076816018191838306482),(1394,3514711),(1396,391851652166090760),(1403,106114683756605),(1406,1261030437732687889),(1416,3394583731475480477713),(1419,139103792021668),(1424,38386530966984125631946777),(1430,1396185707164516383),(1431,26297272838395678129823769),(1432,391851652635893780),(1433,391851654179602470),(1436,154487558414356),(1439,1139528367697477686),(1441,7896071221203576725568),(1442,170427993727014),(1443,1044959372659425413),(1444,7674638263315883761806),(1445,106115624190109),(1447,154488296628297),(1456,1108009767241474203),(1459,9076694401208206639236),(1460,3210048754887929774118),(1463,279256165937225748),(1470,89464347903039054343880729),(1471,2040009),(1472,2040054),(1473,2039991),(1476,16711753823),(1482,2040039),(1483,105565935476894),(1488,9150553435095270719608),(1489,1116958684661604383),(1490,423388948346871828),(1491,900799093062967305),(1495,3394583733124747919368),(1497,314470321470415540720478142508),(1499,16712122569),(1504,2040024),(1505,2039961),(1510,14899937487),(1512,14497276111),(1514,120411020517533),(1517,118757524684933),(1520,1135043454063018049),(1523,15973556400),(1525,10330559527381406916633),(1533,16980590780),(1550,127008023036070),(1554,138004548583588),(1555,136347764326487),(1557,130855843791021),(1558,1116962534630023233),(1559,1116998269227999352),(1560,15839338672),(1562,136347831435329),(1563,1108016912255041711),(1572,136352327770232),(1582,4612068841440090988564),(1583,16980566236),(1586,1531292598487392285),(1589,106115154436246),(1592,1112507869511753861),(1593,1540287703718486089),(1607,229253879201812),(1608,11437850623793909129269),(1616,869299739899117598),(1618,229254349103124),(1626,119860593524862),(1631,1139547059999326328),(1643,544992731664162824),(1644,7121289985950399578142),(1655,106114751381520),(1661,614085362838499057492575682680),(1666,106115624304785),(1667,38385424085766964454301704),(1673,188023401275465),(1676,18858360919),(1694,423386195876323348),(1695,62871669684270893469147278),(1697,118761148981407),(1701,1387141674270367764),(1705,972895729294188692),(1709,127557309145264),(1738,89464347903039054343864345),(1739,2040021),(1741,129757942980784),(1751,990910679573217413),(1755,1261037034869596185),(1760,3394583732575260581908),(1765,14899970193),(1773,206716306792489),(1780,995408780232728640),(1795,1315079681783144452),(1798,7932955736241568268438),(1817,589329584920792349826102902918),(1828,27716730967),(1839,18858582120),(1845,14899847325),(1857,544992735691186196),(1866,10330307299411780313096),(1870,16712007893),(1874,1130524467044843668),(1875,14765695177),(1887,136905774579814),(1898,139104060407987),(1899,954848886466486293),(1904,549710667369995835210221011076),(1912,188025011888159),(1921,9076870068535266394247),(1927,11437445230550093045801),(1933,954875284611965077),(1943,1878047778421514265),(1951,572023680109568031),(1979,14899814553),(1984,139101711081625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac295832103c1 0x59c2ff80f1116e 0x246c47e81eb1cbe 0x19fc28585510b3a) (w 0x4e411580d10182 0x59a060c1ff0036 0xd040f5830910ba 0x1f243b9891d11fe)) (q (w 0x5c43d867f008a 0xeec060872f0dc2 0x37c28c8185043a 0x8f4009801b0272) (w 0x4d2009c0f303fe 0x354c5ed84551266 0x6e40a48a3f17a2 0x7fc51981fb0dba))) (q (q (w 0xacc06c40458026 0x1a445b85091022 0x4240f58abb00b2 0x3cc06888fd1236) (w 0x4c0ff8a330456 0x23fc2d08ca480d3 0x21cc034856b0e5e 0xf5c02281390dc2)) (q (w 0x52c51982170432 0x88400980f303fe 0x4c0dc80a28183 0x2fac09c40a383f6) (w 0x376c43d87730146 0x28e11582210182 0x19e45a484e90d41 0x1a411040d98a12)))) (q (q (q (w 0xf4450283d70432 0x4e40ff80130146 0x36447f4069808a 0x1a140f881eb1172) (w 0x40c55d872f1942 0x11409c806d00d2 0xf541e88219140a 0x7fc11080c10146)) (q (w 0x4c19e80f30456 0x31c418e80be808b 0x2740a58a050012 0x282004c09b07f2) (w 0x1a62b4809b012e 0x376c4388a0d18e5 0x17140d08069013b 0x236c2b48011016a))) (q (q (w 0x1464009833d0456 0x28606889eb008a 0x1424408820307f1 0x28cc47e8797116e) (w 0x6f40c040a38296 0xd205ac55117a2 0x1fa406380c5041e 0x123c40588b300b6)) (q (w 0x28bc06684a70996 0x2d40d084350b8e 0x1e8c50688030146 0x21ec43888790ee6) (w 0x27cc4f580a10dc2 0x7fc06889ff136a 0x146400980f30456 0x2740d04035808a))))) (q (q (q (q (w 0x4403481070b8a 0x4c11588dd0ad2 0xd439789ed008a 0xfe43898ca080b7) (w 0x7fc0a58a3311fe 0xd43978013067a 0x1c3a04ec05b01e6 0x67407286b7004a)) (q (w 0x25342cb88ff0716 0x13b463985c50bda 0x68421a8a2f019a 0x27b40228519016a) (w 0x21ec3a780350e5e 0x21c45068873110e 0x3cc37088791006 0x9604e822b00b6))) (q (q (w 0x7fc012845d0025 0x144413582328027 0xf2c27e800d0ba6 0x54c0a583fb07f2) (w 0x960fd801303fe 0xdd4178882b1599 0x8f43a783f507f2 0x8ac1108ddb10f6)) (q (w 0xb940fd8bd1004a 0xd609c81ff01a2 0x8f401a83bb144d 0x946ed887b0f92) (w 0x4e417281fb17a2 0x35201ac0d10456 0x23417e82b30a12 0x2f6c33d8c6b0186)))) (q (q (q (w 0x28fc38387af02fa 0x2f4401280350292 0xb940ff801303f6 0xee201ac13901a2) (w 0x13d40068071023e 0x1a41fc83650796 0x4c0a9814b07f6 0x7fc06882e50832)) (q (w 0xbcc2ed800c808b 0xad4156838c80b7 0x16c79f891a80e3 0x10640d080450c8a) (w 0xb9401a8011016a 0x4e411580d113fe 0x2f5407f800c806b 0x1684741404597a2))) (q (q (w 0x191402288ff086e 0x8840dc8bd1004a 0x1cbc09c822b03f6 0x2abc1fc4025806a) (w 0x52c1fd80690382 0x4420c805b02a6 0x3924438409d8ad2 0x17140d0809d1bb6)) (q (w 0x146400880b5002e 0x4e401a872f004a 0x96009822b03fe 0x21ec1ba87c91921) (w 0x88427886e11312 0x52c012815f01a2 0x1e8201ac30b03fe 0x372c2cb852308c6)))))) (q (q (q (q (q (w 0x1dc440f8797116e 0xdd447e8a090f7a 0x8ac0ff83f70af6 0x940af80d109e2) (w 0x22dc2d488fc813b 0x28659081f103d6 0x182c216802d034d 0x186c0c98685005b)) (q (w 0x274050891b0147 0x194400681b10ba6 0x9401a80b30bee 0x1b6411080d113fe) (w 0x52c009815303f6 0x11dc0e0403583fe 0x260c0bb87af07f2 0x4c0a980d1006a))) (q (q (w 0x376a01ac1ff0296 0x8ac1108035040a 0x397c6db4035804a 0x1b8439381910032) (w 0x18340ff83e303ca 0x3444ff822b0026 0x940d080350a32 0x1a740ba81368033)) (q (w 0x1c8447e842f0af6 0x3444ff8025109e 0x7fc0a5801302a6 0x5d40288222813b) (w 0x2862fb81530d3a 0x1eec3de877102d5 0x15ec47e80fb1a96 0xfdc1ba809d0142)))) (q (q (q (w 0x8ac009860d07c6 0x940d0814b13fe 0x34401a80b50166 0x1a141c6409d83fe) (w 0x249448d861b0326 0x2d40d0809d0776 0x4c01a80d113fe 0x7ac55d409d83fe)) (q (w 0x23f453080fb1236 0x28cc0e0802900b2 0x2744c1817702e2 0x4c0ff81530296) (w 0x972014c0d1004a 0x644c181ff0e26 0x191401a8025016a 0x276068822b0052))) (q (q (w 0x24c1a98129013d 0x2e436286cd0d96 0x92c16d8517017a 0x1b6c46b857b0d3a) (w 0x2d1c42a409387ae 0x2c32485f70112 0xcbc45b820b0a12 0x24c47e80fb0f2e)) (q (w 0x1dcc05a83f706ea 0x260c1eb887b0e9e 0xe3435286328017 0x82c11486490bee) (w 0x2c16e80c504ce 0x260c36d809d1236 0x2d443d80190f46 0xa4322806d1bb6))))) (q (q (q (q (w 0x4c0ff80d1006a 0x23fa005c0250456 0xfdc2bd83750a76 0xdac1ff88fe8033) (w 0xeec1f0836306da 0x1cbc0ff81cb0032 0x142445c4019847a 0x19f43b880950f2e)) (q (w 0x23fc50483270f7a 0x8ac1fb857b06ea 0x52c005872f004a 0x6448e80a303fe) (w 0x6ec0d885d30a22 0x1b6408180b30bee 0x1cbc01281fb0442 0x52c00981530016))) (q (q (w 0x15ea00cc23d03fe 0x8a45a240298142 0x1ee402c874d019e 0xd618586f9078e) (w 0x752014c14b0051 0x1ac471981370096 0x4c0a9869d02ea 0x1fda04ec1ff0296)) (q (w 0xdac0e281c70a4e 0xa404e8293072e 0x1a1401a88ff0b6a 0x2cc2fb838d0c0e) (w 0x9400c8519002e 0x4c0a9800b0e5e 0x6611e81ff0296 0x3ec48e81eb104d)))) (q (q (q (w 0x23fc1058a610716 0x85451981c100b2 0x54c0a5801902ee 0x1cbc012801303fe) (w 0x33bc52b40198016 0x17e448e8091008e 0x21ec3a7819d11fe 0x7fc11e8ddb0616)) (q (w 0x1914005872f004a 0x7fa014c22b0032 0x5a2014c0291466 0x1dcc01488ff01f6) (w 0x2c3978ddb10f6 0x94115801900da 0xbfc2fb81b08017 0x75a00cc14b07f6))) (q (q (w 0x5d471981370096 0xbfc1e586bf0d3a 0x54c1fc83fb0032 0x7fc00580130296) (w 0x335c0c881e48033 0x1914009860d07c6 0x4e4115801900da 0x27fc0ff800b0036)) (q (w 0xdac3aa402581a2 0x1f5422884db07c2 0x215c1148029983a 0xfdc30d891b165a) (w 0x11744ff88fd0d76 0x42c2fb86490db2 0x3f40b440358ca2 0x8840368013006a))))))) (q (q (q (q (q (q (w 0x1b8443d87730f92 0x117411e8025016a 0x4e400c864501a2 0x8ac0ff800b0036) (w 0x23f442b839a806b 0x31445b820b029e 0xd416e8307140a 0x1b8443d87730f46)) (q (w 0x191401280b50442 0x4e4115801900da 0x3440ff800b0036 0x17dc3288028804b) (w 0x215c1a282290c92 0x1b641dd806d0396 0x2474085861a8053 0x1f2411e80130052))) (q (q (w 0x1174370887b0ee6 0x6432280250e5e 0x7fc005801b0272 0x5c33940298456) (w 0xa40d080010e96 0x23fc2c383f70776 0x21ec3b987c9047a 0x94397845d0dc2)) (q (w 0x6c09c80190c8a 0xa611581ff0016 0x2aec0f5867f1239 0x94397806d0ec2) (w 0x6c09c80190c8a 0x6a411581ff0016 0x2240878cd8806b 0x22e448e86490216)))) (q (q (q (w 0x2a842ff88b90a12 0xa401a89d7002e 0x21ec3b9806d0026 0x1914012872f0dc2) (w 0x2c00d81390032 0x23a009c22b03fe 0x4ac09381fb029a 0x82c502818f0736)) (q (w 0x21ec3d182dd018a 0x33bc048891d0dc2 0x64322801b0272 0x4c17e800b0456) (w 0xa6012872f03fe 0x7dc19880f10671 0xc64105802911fe 0x281467780c505fe))) (q (q (w 0x1e8c00982dd05e2 0x6432286e110f6 0x2c00d81390456 0x2e012872f03fe) (w 0x110c2f884c10019 0x141a009c559113e 0x3425d815b0cb6 0x227c00984430be2)) (q (w 0x2c28181fb0ab2 0x2e005804103fe 0x6609d811107bd 0x2d2a012cb431319) (w 0x1952014c3f9027a 0x2a40438573070e 0x11e16881da806b 0x11a025c31915a1))))) (q (q (q (q (w 0xc2c2774047809e 0x560918014809f 0x122a043c1511ab5 0xcbc206820b02a2) (w 0x2265488103191e 0x1b1458b80390c05 0xe632c8681143a 0x23e25483c11031)) (q (w 0x29d4048c0b513a5 0x221427e85c2813b 0x3204fc7ed053a 0x2862ec8e6b0b06) (w 0x1db41058a8b1e5d 0x28408d816d104e 0x287434083750dfa 0x15644e3806d14de))) (q (q (w 0x28646c8103013e 0x13f41cf805f010d 0x1fb414e8885152a 0x17c2ac817a80bf) (w 0x165c043c5190142 0x29d45f08a75013a 0x216204eca7513fa 0x165c04e855d013e)) (q (w 0x2e5c1da409d94ea 0x274c5908981069a 0x2d42a085431daa 0x1f404f86871526) (w 0x1242ec891913fa 0x2861f188d910b2 0x27ec3b68a910369 0x15644e985a11072)))) (q (q (q (w 0x236407d80490aa2 0x28e53a809d11f6 0x16ac3f6829d0019 0x28405180b990b2) (w 0x28e2cb8a75013a 0x29d404e80a10171 0x5ec4fd40b98b2e 0x15442ac89d30b42)) (q (w 0x27447d80a30172 0x14aa04ec59714ea 0x157404f40a3821a 0x29d404e8597013f) (w 0x29d44fe8a7517c2 0xe63448038813b 0x248205cc2311085 0x260205dc0590176))) (q (q (w 0x1d7205ec0031432 0x3b8205fc5d30bae 0x36bc29580a308f6 0x168404840a38a16) (w 0x265c05e89fb11f6 0x7c45904091813a 0x30403d89188183 0x22d44e98a331302)) (q (w 0x165c0488dcb016a 0x27f404e899711b2 0x244059807c8123 0x299a03ec09d132e) (w 0x28a048c5970ab2 0x154414e80bf0aa2 0x165c47d85a113a6 0x265c04880bd13f6)))))) (q (q (q (q (q (w 0x28cc4c040a3813a 0x27f42fc89190a3a 0x271c46c80b513a6 0x265c048807d0146) (w 0x17aa03eca75013a 0x274c2ae8597017e 0x1f401189fb0b42 0x112048c09d132e)) (q (w 0x24447d80458aba 0x1f603e8bc300fa 0x1a6436780471c19 0x2ce45f54047835e) (w 0x1622048c8d90206 0x3204ec6dd0bb2 0x28e2ac854d015a 0x1e5c45a85090129))) (q (q (w 0x1f4377870f0cfa 0x22343de87710716 0x27ec185819d0e9e 0x27f446c8997017a) (w 0x25403d88fa812b 0xcd204ac997138e 0x2a4452487a50056 0xf343e18a1300c6)) (q (w 0x27f404a891912e6 0x40c18589b100fa 0x23644e380b513a6 0x35416c86788057) (w 0x86415982b50062 0x142440883f907ae 0x2d45d789d28063 0x7dc49080fb00fa)))) (q (q (q (w 0x23ec0a58031116a 0x265c01589811466 0x4c6cd402b91b2 0x52c01585030152) (w 0x2444e9402b932e 0x271c015807d016a 0x2462fc88fa80c7 0x141a04ac0b90579)) (q (w 0x260422085030026 0x274c03289e9012a 0x2f44fd802b08b2 0x23ec031865b132e) (w 0x2c2009c0630cce 0x32fc3b684f5049a 0x1d644e9817b0112 0x271c46c80130d02))) (q (q (w 0x1cc4009402b82a2 0x2162044c9fd00c7 0x4c47d83830056 0x16ec05a817a8057) (w 0xae015801310b2 0x2d44e98b391071 0x1f447d804901f6 0xae46c802b0026)) (q (w 0x16ec05a808713a5 0x4c42c802b0026 0x182c28280a68057 0x108c0d1803b0906) (w 0x33ea01dc0a90106 0x28c05082ab0d96 0x1b742208ba1197e 0xec01585590026))))) (q (q (q (q (w 0x116409985590152 0xf041f2403b8056 0xe4c01d82dd1302 0x236422c89d30206) (w 0x27f4009804911f6 0x2244fd403b8056 0x16ec02f403b8076 0x2f8401d802b0ab2)) (q (w 0x260201dc01313fa 0xb3404786a10882 0x196c0328aa713d2 0x11644e980130726) (w 0x27f428188fb0076 0x18c4fd403b8056 0x21a01dc9fd0076 0x11644e980130b76))) (q (q (w 0x27f45f0802b0076 0x11c0f340138026 0xee1518aa48057 0x9641fd8923044d) (w 0x2f44011814b07f2 0xec48c40478aba 0x213478783cd0e4a 0x190c41587b90e9a)) (q (w 0xe2c4e38981008e 0x27a405a89d311f6 0x4c01189fb13fa 0x8e448c403b932e) (w 0x157419e809d008f 0x1774250405f8026 0x15742ec8143048e 0xf341a040638046)))) (q (q (q (w 0x1d344fe80631232 0xc2c36c882b0f72 0x274c02f89810076 0x8c4fd80b50716) (w 0x271c47d8013132e 0x27c5e88cbe8047 0x8c42c80130aba 0x2f440f688848047)) (q (w 0x8c0098561032a 0x21f416589b28077 0x1584281803b117e 0x274a011c0130046) (w 0x114011403b808e 0x55401540138026 0x182c24687fe8047 0x4943428193034e))) (q (q (w 0x29d4009402b8512 0x70412a81a68027 0x11e39889ea808b 0x17e45a89211d29) (w 0x4c031cc2713bd 0x20e017842080fb 0x6b2043c01310c5 0x6b2044c49109ea)) (q (w 0x2d3c02f408f8166 0x3ec00989c713be 0x256183803080bf 0x23ea02fc8d900be) (w 0x260402f809d9466 0x6745438b6e80bf 0xc2c07d809f8716 0x2ec4098dca8143)))))))) (q (q (q (q (q (q (q (w 0x1fcc04740a39242 0x23e00989df138e 0x3a9428480330549 0x204c44281c3122a) (w 0x2ba4078808f09fa 0x23ec2da80890146 0x271c21a88d90142 0x27f402f801313be)) (q (w 0x27a404389fb132e 0x17e185809e8067 0x1a7451383bb0af5 0x8a43b581370e9a) (w 0x2ba428a8169085e 0x17c47d85b50146 0x2144fd814b02a6 0x2604185801313be))) (q (q (w 0xf1c048405f91b2 0x260418589c700da 0xa94442408f91b2 0x16d40448e6b1b96) (w 0x204c2ea80b6813f 0x3ec47d80ef013e 0x27f204fc8d901e2 0x27ec047809f00be)) (q (w 0x17e00989df010a 0xe34318854b0f15 0x10bc32485f7138a 0x14dc10585390b8a) (w 0x2144fd88d901ca 0x1db4548801313be 0x452047c76b141a 0x281425980890086)))) (q (q (q (w 0x4c04985b5060e 0x23c0b440438db6 0x1b402188fb01f6 0x17c1eb86db0436) (w 0x23644e389970066 0x28240a58af68067 0x1f1c3de8007144e 0x27bc4d88981007e)) (q (w 0x277c46c8103132e 0x252c29b403f8026 0x1dac5248a0d0a3e 0xf5c10d8beb0eda) (w 0xcc4e98103007e 0x4c4e3899713be 0xbc20c403391b2 0x274c3078090805f))) (q (q (w 0xc2c04289fb0082 0x265c00989df1302 0x350c2a5403f8066 0x22d2021cea70aca) (w 0x1dcc618830700ce 0x2bc19388210cfa 0x4c4ef80bd13f6 0xf5c10d809d11b2)) (q (w 0xcc01f804313a6 0x73c4c04033932e 0x4c4ef80331232 0x7ac5d18d3c807f) (w 0x277c019891901f6 0x265a019c8d90026 0xcc47d803f1466 0xfe273854a8067))))) (q (q (q (q (w 0xcc021cc3500f9 0x6ac2c0818a8067 0x1eac3ba87430e82 0x186c097405f850e) (w 0x26c146809880cf 0x44c00a407d8ada 0x15a43da813102f2 0x5440164015812e)) (q (w 0xd449180150166 0xd941dc82ad056a 0x52c1fd80bd07f2 0x274a00ac9970066) (w 0x5408f807b04da 0x4c4ef8997006a 0x292a00ac0430066 0x1a44e9821b0472))) (q (q (w 0x312400a833d0066 0x564e3808713f6 0x5600a80350065 0x1fdc615803f1a7d) (w 0x22d434983070a12 0x225c02780ab0e5a 0x1f240828a910efa 0x289c5b787c30f8e)) (q (w 0x17144098919079a 0x27ec00886ef0716 0x27bc4d880bd0832 0x23ec0198569002a) (w 0x265c40a8be0805b 0x47c019802d006b 0xfe4fe80331302 0x9b415d85f9132d)))) (q (q (q (w 0x183c47d803313fa 0x274c3e589810616 0xfe00989df007e 0x271c0198239185d) (w 0x27f43e5803f067a 0x572021c01313be 0x8a445a86050c7a 0xd2410582dd060e)) (q (w 0xf5c19783f307f2 0x20844cb81410e9e 0x319439889190cfa 0x42402183270716) (w 0x277c2b489d30f96 0x271c00a80330026 0x265a027c9fd007e 0x1a5c3964069985a))) (q (q (w 0x1ff43a7888f0312 0x14a42068469100a 0xeec04680f1007a 0x26400488cb0a56) (w 0x171411c858d13a6 0x17ac48c85df09da 0x26c441e84d90be2 0x10d4027833d13de)) (q (w 0x1ac321801313be 0xfc0198015116a 0xf64e389fd13d2 0x244e981091045) (w 0x23ec4e3801313be 0x26019803f13d2 0x442a585e31359 0x246415a823913a6)))))) (q (q (q (q (q (w 0x241eb82190552 0x1ebc325803d0b2e 0xe2c3778731132e 0x4c4ef808513f6) (w 0x13c01f833d0066 0x264e388fb13fa 0x277c004809500d1 0x264fe803f0026)) (q (w 0x232c45480710cf5 0x20f401d87af0132 0xcc01f833d138e 0x152c26f89c48077) (w 0xcc01f86db0022 0x183c51089188023 0xec00889d30086 0xfc36d804f0066))) (q (q (w 0x4c4ef808513f6 0x277c04289fb185e 0x23ec00489fd0026 0x2451980348013) (w 0x274a008c033007e 0x4c4ef80110576 0xfc0048a33132e 0xf640ee400993fa)) (q (w 0x204c040865b0ce2 0x5439889971eee 0xcc08c89fb0012 0x2602008c9fd0026) (w 0x177c24d807d005a 0x27ec3988997032a 0x15cc0088f77010e 0x4c4fe80330012)))) (q (q (q (w 0x1bc09082d2805b 0x1cb430b89e910fa 0x113c57288970a7a 0x289c3e187c70f92) (w 0x28cc2ef8981079a 0x3ddc3988997032a 0x1bbc00889190b9e 0xcc0168f8113f6)) (q (w 0x277c4fe8009002a 0x2f0c46e40098026 0x2409f80da8023 0xb631a88d0802b) (w 0x2332019c13f13c1 0x1fcc4e540359786 0x2f04004403b93da 0x244e6803d8ace))) (q (q (w 0xa24022403f8026 0x2444021ca610f9a 0x28243dc874d12e6 0x278c1038b95067a) (w 0x4c004898f0296 0x52c4bc8535007e 0x245c18013131e 0x2400980330e62)) (q (w 0x25e201fc01313c6 0x27644c78b8306f2 0xfc0098009172a 0x2400980330e62) (w 0x317a01fc01313c6 0x2dba027c6e50b66 0x17e476b406994ae 0x1c8429a890f00d2))))) (q (q (q (q (w 0x2e544e784350296 0x275c0048061007e 0x5142b38b8312ee 0xe1c240406f8012) (w 0x1bc74e898c80e3 0x1a2037c009040e 0x692034c1030a6a 0x173c02e843f0052)) (q (w 0x81c5ca8043120a 0x1a400981450f96 0x2e0c01f814b0012 0x1a44c240298012) (w 0x240a580291706 0xe2411a805e8053 0x2ccc412841106fa 0x344c1ac8b2f1662))) (q (q (w 0x40c3e584351046 0x17c2021c30b046e 0x15c42818d431bd2 0x261c48380431316) (w 0x264c0048b951322 0x25bc185860f11d2 0x266a021c03f0f96 0xfc4b780430e56)) (q (w 0x245c1806f0052 0x10e0f18a1c8053 0x17637285b31461 0xa640bd80dd0f05) (w 0x2e54009868100ba 0xfc0148009040e 0x1fdc45c405d88b6 0x14ac07887bb03fa)))) (q (q (q (w 0x3afc06e88ff0b6a 0x159c37286c10e62 0xe1401f8009040e 0x1cc44eb405f8052) (w 0x17406d805f00d3 0x13a02ec0090052 0x2b3c4e5404f840e 0x1b9435f8731002e)) (q (w 0x5e0148009040e 0x5400b80690051 0x13c004401580ba 0x244c280290aaa) (w 0x245c1801512ee 0xa415d803e802b 0xf9c4c24017802a 0x54014803f002e))) (q (q (w 0x25ea00ac0091706 0x245ca899100a6 0x2cfc2d98038802f 0x4c00b87f312de) (w 0x5e00a803f0012 0x159c20c805b06bd 0xf1c4e7891311ea 0x25ec18580070e56)) (q (w 0x5c104806d13ca 0x540048b95007e 0x13b42b385ee800f 0x281c49489770b8a) (w 0x10d4321806d06fe 0x2f3400640178fe6 0x159c20c82f300b6 0xfc00b80148053))))))) (q (q (q (q (q (q (w 0x16d43fb40178012 0x7ac0f888e71146 0xa62b38029120a 0x5c014837f12ed) (w 0xfc00a80070fe6 0x2dfc4c540078012 0x1e004800700c2 0x116c02385fb0e15)) (q (w 0x5e0048b95000e 0x1f2c06d85fb12ed 0x2400b87f30e62 0x5e00a8007007e) (w 0x36c2fd8b7f1379 0x1c00b87310f96 0x27b2003c009007e 0x1c0048017972a))) (q (q (w 0xa43f989848053 0x5600a803f000e 0x5403080071335 0x1c0df40298012) (w 0xf9c4de4007802a 0xa40038b7f12ea 0x2e0c01f8009002a 0x17ec06d40078012)) (q (w 0x9c01e8008802b 0x3a45b44027800e 0xc2c2e783cd1de2 0x1f3446286ef117a) (w 0x14640158b830022 0x81c22d80270f96 0xb45ca88d3086a 0x4c10f88c70296)))) (q (q (q (w 0x2372008c0070012 0x44004821f0576 0x4c003802d004e 0x240d980548023) (w 0x440098007005a 0x460048007003a 0x2400880610c49 0x1c01680270f96)) (q (w 0x4e00388dd0026 0x4400380f90069 0x1e00580090026 0x32004c19f13c1) (w 0x17640114011816e 0x763a98a248027 0x8e22082cd0d41 0x27ea013c0070095))) (q (q (w 0xa63ac800b1512 0x1c0ac81510085 0xb600580628057 0xe7445340298052) (w 0x540144035800e 0x2342014c731002b 0x2c46c40398dce 0xfe0058996807b)) (q (w 0x175400840298052 0x6c01e40118bb6 0x2d1a014c0070052 0x27f2021c007044a) (w 0xa601480478016 0x277a025c31b00ad 0x12a027c00b016a 0x20fc0e0404b800e))))) (q (q (q (q (w 0x5440a5812d034e 0x265c00381590096 0x2c61a80148097 0x12e005804b00a7) (w 0x1ac42c7869b0019 0x29418385091b96 0x265c2c387550392 0x42c324804300a6)) (q (w 0x13c3f989e90bee 0x16d402089c70096 0x1c095800b0106 0xa4c5028050801b) (w 0x16540cc819b1366 0x1924021854b110a 0x42c30d80110bee 0x4600386c10d7a))) (q (q (w 0x22d4284810f1a09 0x173c68c8aa08087 0x15654288ea80a3 0x2214008831903a1) (w 0x1a6c17f829300ee 0x42c30d85f70d3a 0x1543b54011800e 0x27a403681f70bfe)) (q (w 0x186c00880430fe6 0x265c08580511232 0x3447d86490e62 0x1b402787f313d2) (w 0xa40258041138e 0xbc003800b002a 0x3600589fd0016 0x14c4cb800708b9)))) (q (q (q (w 0x365c006800b1302 0x77c03f8160801b 0x1f042de81de8023 0x277200ac0070b0e) (w 0x18dc0d3801500f2 0x342c3814b0676 0x56003815102b2 0x130a014c7cb0065)) (q (w 0x2c4e9402f801a 0xbe006802f0067 0xac0f484f5022d 0x1c106402b800e) (w 0x10e00383388083 0x442025c0070759 0x1c18d404f800e 0x14e003831680a3))) (q (q (w 0xbfa02ac007075d 0x1c2e64057800e 0x17600385fc80b7 0xd4202fc0070c99) (w 0x1c2584063800e 0x1be00386fa80d3 0x1e4203bc0070ecd 0x1c7034079800e)) (q (w 0x1f6003862280f7 0x1e6203fc0070fad 0x1c1d94081800e 0x21600384aa8107) (w 0x1212043c00701c5 0x1c01b4089800e 0x23600380ec806f 0x42a047c0070191)))))) (q (q (q (q (q (w 0x1c0454091800e 0x24e00385868117 0x35a04ac0070cfd 0x1c1cd4097800e) (w 0x26e00381588133 0x3a00dc0070035 0x1c117400f800e 0x27e0038146813b)) (q (w 0x62050c0070195 0x1c0694019800e 0x23c0158038800f 0xa4a051c02f0f96) (w 0xb34028804f0112 0xe4c01081f3006a 0x158c28485c2809f 0x1d341a240518aba))) (q (q (w 0xb9c03582670f36 0x271c3218051116a 0x8c41e0804f0016 0xbc3e580090ac6) (w 0x158c01f80a3011e 0xbc3e5801b0012 0x14653a803c809f 0x23c006804f0c5e)) (q (w 0x242b18046809f 0x13c01788dd0f96 0x84c2ae862a8013 0x26c04f801100ea) (w 0x60c0008c348023 0x6c10f80110072 0x460a8860d001a 0x440a8880f0079)))) (q (q (q (w 0x1fa01cc02f0012 0x446c816516fe 0x544008803911a2 0x24017800d0136) (w 0x6c0058c488023 0x1cc40e640398ac6 0x60a027c0090016 0x6c01c804f1786)) (q (w 0x144004c009001a 0x45e088d88073 0x13c3f98a36809f 0x2401c88d10002) (w 0x232000c02f0022 0x2600680911116 0x29d4004800b13d1 0x1f2c340819f006a))) (q (q (w 0x27f40178731011e 0x265c0058bc30002 0x4600d800b1786 0x18cc781873f03b1) (w 0x234c5ca803c805f 0x27ea000c0010022 0x4653a802b0016 0xae53a80470e62)) (q (w 0xa4c34180270459 0x194436c81b1071a 0x26c4f485f70122 0xe4c02d878e8073) (w 0x2eca027c0350042 0xb8c310859b0b3e 0x99c35c83110a3e 0x1d34426879f1592))))) (q (q (q (q (w 0x1db43b5876f1492 0x271c41c806d0c86 0x23ec3918049009e 0x2c4e989fb00f2) (w 0x29d4070800d0462 0xd4004404982be 0x2c4f489fb0d02 0x29d40238a750092)) (q (w 0x11c000802b0e62 0x4fc450400994ea 0x592015c00d082e 0x54404d800d00fe) (w 0x2c398802a8093 0x2dfc4fe404f8012 0x14402489fc80a3 0x40407a807280a3))) (q (q (w 0x1f0c43384791492 0xd1421784390876 0x350c65a405b923e 0x16c1df891d0422) (w 0x106c11882ef11fe 0x275c35f8ebf13ee 0x27f42b88bb7054e 0xac006865b0a06)) (q (w 0xec4f1402b80a2 0x14401589fd172a 0x384004800b009e 0xb3c02240098002) (w 0xe40a5860d0382 0x26c0a8800b132e 0x372a015ca750012 0xe62848d05012e)))) (q (q (q (w 0x7ac0b1805900e1 0x1dc433388fb0e46 0x24641188b2d0f8e 0x140c2ac816f13d2) (w 0x274c0af80650cb6 0xba201dca75001a 0x2643c483e10f66 0x82c03d82971a0a)) (q (w 0x99c209809310ae 0x1dc447d88b501ce 0x1f1c0f581f10f3e 0x72c5968d070f8a) (w 0x8c4036800d13a6 0x265c01d89c70c86 0x29d400580010012 0x25448c403b8056))) (q (q (w 0x244cb803b008b 0x2d8201dca750016 0x39ac2f889350a7e 0x9c11684fd0d16) (w 0x134c017869d0526 0x192404885f70126 0x29d44f486d90ca2 0xe458888b4804f)) (q (w 0x370448c85d90c36 0x9c47d87230b42 0x57c01d89e90122 0xc4fd80010056) (w 0x2c4e98009132e 0x2c4fe8a75001a 0x2dfc024402794ea 0x23a4108801e8057))))))))) (q (q (q (q (q (q (w 0x2e245d2401f920e 0x106c00f80fd0b42 0x140c2b88bb70d7e 0x8c43f988330a42) (w 0x60c4c780290056 0x2eba00fc00d131a 0x246402c85a103d6 0x2540d384570e46)) (q (w 0x52c00a89d3005f 0x57c04d81510056 0xee0068003082e 0x19c4b0804d03bd) (w 0x106c05288130096 0xbf404586c50102 0x24c1fb8d05140a 0x20cc02240498cb6))) (q (q (w 0x2c22d806113be 0x277c3f989c6808b 0x39c2a389108097 0x1fc3f9820b012a) (w 0x12c32c86e500c2 0x7c01d8231008a 0x24013800b001a 0x2e540c1401f8002)) (q (w 0x5401740459322 0x57c006809b0296 0x1cb412d88b4802b 0x2b943b5889515fa) (w 0xf342e78ef11c92 0x165c11f817e805f 0x1242f6803908ae 0xbc48c861b1026)))) (q (q (q (w 0x27a40488361002a 0x196c281806113be 0xc20b86ef08b6 0x2c0068599008a) (w 0x1a4c28487dc802b 0x225457e872d116a 0x3bc47248ae50ed6 0x2462017c3cd0b9e)) (q (w 0x192422b802f0fce 0x15e44e389e9023a 0x105c377815f13be 0xe00685990006) (w 0x24c33280f10081 0x47448988f50b9e 0x276404a86c300da 0x2e5432c86e500c2))) (q (q (w 0x11400a803b0006 0x2c006801f0b32 0xe0008009004e 0xec3f9806113f9) (w 0x278c000800b1336 0x601380090006 0xc000801713f9 0x156c11d40018016)) (q (w 0x2c4c040038daa 0x102004c00114ea 0x199447380f10126 0x1b0c48285cf0e6e) (w 0x184372809500da 0xac462873112de 0x260c4c086591786 0x2459f897901ee))))) (q (q (q (q (w 0x2614000800d12ee 0xa445040018002 0x1c8c62e4009882e 0x56004815f08ae) (w 0x17435f81730319 0x344ea8151162e 0x4050809b00a6 0x440058008802f)) (q (w 0x2c61a800d002e 0x5cc0e040098056 0xfa008c14b00ae 0x28436e80070006) (w 0x60a001c0090002 0x340a8802b0022 0x2400080a10136 0x3401940038006))) (q (q (w 0x2d9c4368068800f 0x258c00c855d013a 0x1b74299805300fa 0x2e02004c0350002) (w 0x4600080070dba 0x8a009c7530025 0xdc01083930cb6 0x13d40cb40178002)) (q (w 0x29bc5fd81e90d8e 0x6634080010dba 0x1a7c0438ba106a5 0x1b1437e806f05ae) (w 0x14c50e8a6f0106 0x61a00fc0010dba 0x148c0db84c9081e 0xfa400f859703d2)))) (q (q (q (w 0xb9c45a85090d5e 0x276c16e82df05c6 0x1a044d8833d0a66 0x29243bc89c711f6) (w 0x1e439188390eda 0x441f1800911b2 0xc000800f002e 0x8678d8c24803f)) (q (w 0x82c5498bfb0086 0x7c1f68d9506ea 0x1a04029800d0786 0xdc4f489c70c86) (w 0x1dc43f0876f0f3e 0x236403c87231072 0x5c00883e30012 0x7e0018001001e))) (q (q (w 0xb7400c80550025 0x40aa8003006e 0x1a454980208027 0x7414480550112) (w 0x2df46ca82290416 0x1e7c00f89190026 0x271c41c86430ede 0x5c391803511b2)) (q (w 0x27ec03c86810012 0x14c006800b13d2 0x400783e3006e 0x1cc402380030022) (w 0x2653a800b13fa 0xdc4f6800513f9 0x3401980030002 0x1cc4004802c800b)))))) (q (q (q (w 0x3c00283a2801f 0x160008b830012 0x26444cb86410049 0xfc00d803c8013) (w 0x2e9c5d7400f800a 0xc007803117ce 0x2f44fd85a10002 0x23ec0f58005132e)) (q (w 0x1dc61b82c70e46 0xd2c0ab8ba103b6 0x246404286dd00c6 0x1c005899713be) (w 0xc000803700a6 0x1e007815f000a 0x274c48c8a330029 0x1c29981830016))) (q (w 0x3c0028001001a 0x265c02f89de800f 0x72c0028001067a 0x22005c00b000e) (w 0xc0008037001a 0xe0058533000a 0x2e0c0018095000d 0x2)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h41 h44 h58 h59 h64 h80 h81 h92 h112 h114 h120 h122 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z801 u48 48),(R u37 (R u1 Z1672 1) 37),(R u114 Z2586 114)⟩,⟨⟨Z182,Z3870,Z182,Z182⟩,(R u21 Z1046 21),Z1869,(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z474,Z3963,Z474,Z474⟩,Z1225,(R u120 Z2053 120),(R u121 Z3150 121)⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,Z1511,(R u37 Z2285 37),Z3469⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z927 114),Z1753,(R Z2616 u59 59)⟩,⟨⟨Z293,Z3901,Z293,Z293⟩,(R u21 Z1083 21),(R u101 Z1901 101),(R Z2858 u127 127)⟩,⟨⟨Z499,Z3983,Z499,Z499⟩,(R Z1282 u81 81),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u64 Z3214 64)⟩,⟨⟨(R Z666 u69 69),Z4081,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1537,Z2348,Z3514⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,Z1796,Z2656⟩,⟨⟨(R Z349 u69 69),Z3922,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1939 101),(R u121 Z2937 121)⟩,⟨⟨Z544,Z4021,Z544,Z544⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2202,Z3323⟩,⟨⟨(R Z718 u80 80),Z4107,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1560,Z2375,Z3572⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,Z1005,Z1828,(R u114 Z2688 114)⟩,⟨⟨(R u65 Z437 65),Z3941,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1188,(R u101 Z1996 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z576,Z4040,Z576,Z576⟩,(R u21 Z1464 21),Z2258,Z3410⟩,⟨⟨(R Z772 u80 80),Z4131,(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z1605 u127 127),(R u112 Z2462 112),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z188,Z3875,Z188,Z188⟩,(R u85 Z1060 85),(R u37 Z1879 37),(R u120 Z2794 120)⟩,⟨⟨Z478,Z3967,Z478,Z478⟩,Z1235,(R u120 (R u112 Z2057 112) 120),(R u64 Z3162 64)⟩,⟨⟨(R Z640 u5 5),Z4066,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1518,(R u101 Z2310 101),Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R u114 Z1757 114),Z2627⟩,⟨⟨(R Z298 u69 69),Z3905,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z503,Z3993,Z503,Z503⟩,(R (R Z1311 u28 28) u58 58),(R Z2164 u122 122),Z3227⟩,⟨⟨Z671,Z4089,Z671,Z671⟩,Z1541,(R u112 Z2359 112),Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,Z979,Z1800,(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨Z375,Z3926,Z375,Z375⟩,(R u85 Z1157 85),Z1958,(R u121 Z2941 121)⟩,⟨⟨Z548,Z4027,Z548,Z548⟩,(R Z1388 u92 92),Z2219,Z3331⟩,⟨⟨(R Z723 u80 80),Z4112,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1570,Z2395,Z3579⟩⟩,⟨⟨⟨Z159,Z3835,Z159,Z159⟩,(R Z1015 u28 28),Z1841,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z447 65),Z3946,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1206 u56 56),(R u101 Z2000 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4047,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R u85 Z1482 85),(R u112 Z2262 112),Z3418⟩,⟨⟨Z776,Z4151,Z776,Z776⟩,(R u64 Z1621 64),(R u112 (R Z2483 u80 80) 112),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z906 u50 50),Z1727,Z2598⟩,⟨⟨(R Z272 u5 5),Z3881,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1068 85),(R u101 Z1889 101),(R u114 Z2798 114)⟩,⟨⟨Z488,Z3971,Z488,Z488⟩,(R u57 Z1248 57),(R u121 Z2102 121),Z3192⟩,⟨⟨Z648,Z4072,Z648,Z648⟩,Z1523,(R u101 Z2320 101),Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,Z1770,Z2641⟩,⟨⟨Z331,Z3912,Z331,Z331⟩,(R u85 Z1109 85),(R u37 Z1914 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z507,Z4006,Z507,Z507⟩,Z1331,(R Z2169 u122 122),(R u64 Z3268 64)⟩,⟨⟨Z681,Z4097,Z681,Z681⟩,Z1545,(R u112 Z2366 112),Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3789,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z983 u81 81),Z1811,(R u120 Z2678 120)⟩,⟨⟨(R Z400 u80 80),Z3930,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1167 85),(R u37 Z1971 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z555,Z4032,Z555,Z555⟩,(R Z1392 u92 92),(R u112 Z2250 112),Z3341⟩,⟨⟨Z748,Z4119,Z748,Z748⟩,Z1580,(R Z2406 u48 48),Z3602⟩⟩,⟨⟨⟨Z172,Z3858,Z172,Z172⟩,Z1034,Z1845,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,(R u120 Z1217 120),(R u112 Z2042 112),(R u57 Z3111 57)⟩,⟨⟨Z600,Z4051,Z600,Z600⟩,(R u85 Z1493 85),(R u112 Z2266 112),Z3437⟩,⟨⟨Z782,Z4157,Z782,Z782⟩,(R (R Z1653 u80 80) u92 92),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,Z1749,Z2607⟩,⟨⟨Z287,Z3895,Z287,Z287⟩,(R u21 Z1078 21),(R u101 Z1894 101),(R Z2830 u56 56)⟩,⟨⟨Z495,Z3978,Z495,Z495⟩,(R u121 Z1268 121),Z2117,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z657,Z4077,Z657,Z657⟩,Z1530,Z2335,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,(R u65 Z71 65),(R u65 Z71 65)⟩,Z959,Z1782,Z2645⟩,⟨⟨Z343,(R Z3917 u127 127),Z343,Z343⟩,Z1128,(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨⟨Z539,Z4017,Z539,Z539⟩,(R Z1339 u122 122),(R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59),Z3318⟩,⟨⟨Z702,(R Z4101 u127 127),Z702,Z702⟩,Z1551,(R u112 Z2370 112),Z3563⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,Z992,Z1817,(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨(R Z405 u80 80),Z3937,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R u121 Z3039 121)⟩,⟨⟨Z559,Z4036,Z559,Z559⟩,(R u21 Z1452 21),(R u112 Z2254 112),Z3385⟩,⟨⟨Z763,Z4126,Z763,Z763⟩,Z1587,(R u112 Z2415 112),Z3612⟩⟩,⟨⟨⟨Z177,Z3863,Z177,Z177⟩,(R Z1039 u92 92),Z1865,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z469,Z3956,Z469,Z469⟩,(R u120 Z1221 120),(R u112 Z2048 112),(R u57 Z3124 57)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4055,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1503,Z2273,Z3452⟩,⟨⟨Z789,(R Z4161 u127 127),Z789,Z789⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u114 Z2577 114),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z183,Z3871,Z183,Z183⟩,(R u21 Z1048 21),Z1870,(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z475,Z3964,Z475,Z475⟩,(R u120 Z1226 120),(R u120 (R u112 Z2054 112) 120),(R Z3155 u127 127)⟩,⟨⟨Z619,Z4063,Z619,Z619⟩,Z1512,(R u37 Z2290 37),Z3470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z928 114),(R u114 Z1754 114),(R Z2618 u59 59)⟩,⟨⟨(R Z294 u69 69),Z3902,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1084 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120)⟩,⟨⟨Z500,Z3985,Z500,Z500⟩,Z1288,(R (R Z2143 u44 44) u58 58),(R u64 Z3219 64)⟩,⟨⟨(R Z668 u69 69),Z4082,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1538,(R Z2353 u48 48),Z3515⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,Z1797,Z2657⟩,⟨⟨(R Z352 u69 69),Z3923,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1140 21),(R u101 Z1940 101),(R u121 Z2938 121)⟩,⟨⟨Z545,Z4022,Z545,Z545⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2203,Z3325⟩,⟨⟨(R Z719 u80 80),Z4108,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1563,Z2380,Z3574⟩⟩,⟨⟨⟨Z156,Z3825,Z156,Z156⟩,(R Z1011 u28 28),Z1834,(R u114 Z2689 114)⟩,⟨⟨(R u65 Z441 65),Z3943,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1193,(R u101 Z1997 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z4043,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,Z1470,Z2259,Z3412⟩,⟨⟨(R Z773 u80 80),(R Z4132 u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1606,(R u112 Z2463 112),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R u101 (R u65 Z1704 65) 101),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z189,Z3876,Z189,Z189⟩,(R u85 Z1062 85),(R u37 Z1880 37),(R u120 Z2795 120)⟩,⟨⟨Z479,Z3968,Z479,Z479⟩,(R u57 Z1239 57),(R u121 Z2093 121),Z3168⟩,⟨⟨(R Z642 u5 5),Z4067,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1519,(R u101 Z2311 101),Z3493⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,(R u114 Z1758 114),Z2630⟩,⟨⟨Z305,Z3906,Z305,Z305⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z504,Z3995,Z504,Z504⟩,(R (R Z1312 u28 28) u58 58),(R Z2166 u122 122),Z3231⟩,⟨⟨Z675,Z4090,Z675,Z675⟩,Z1542,Z2361,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,Z980,Z1801,(R u114 Z2675 114)⟩,⟨⟨Z376,Z3927,Z376,Z376⟩,(R u85 Z1158 85),(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨⟨Z550,Z4028,Z550,Z550⟩,(R Z1389 u92 92),Z2220,Z3335⟩,⟨⟨Z724,(R Z4113 u127 127),Z724,Z724⟩,Z1571,Z2399,Z3589⟩⟩,⟨⟨⟨Z160,Z3840,Z160,Z160⟩,Z1018,(R Z1842 u44 44),Z2693⟩,⟨⟨(R u65 Z449 65),Z3947,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1213,Z2009,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4048,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R u85 Z1487 85),Z2263,Z3432⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,(R u64 Z1626 64),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z908 u50 50),Z1730,Z2601⟩,⟨⟨Z284,Z3883,Z284,Z284⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1890 101),Z2806⟩,⟨⟨Z489,Z3974,Z489,Z489⟩,(R u57 Z1251 57),(R u121 Z2106 121),Z3194⟩,⟨⟨Z651,Z4073,Z651,Z651⟩,Z1524,(R u101 Z2322 101),Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,Z946,Z1771,Z2642⟩,⟨⟨Z334,Z3913,Z334,Z334⟩,(R u85 Z1110 85),(R u101 Z1932 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z508,Z4011,Z508,Z508⟩,(R (R Z1336 u92 92) u122 122),Z2170,(R u64 Z3271 64)⟩,⟨⟨Z687,Z4098,Z687,Z687⟩,Z1546,(R u112 Z2367 112),Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3791,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z985 u81 81),Z1813,(R u120 Z2679 120)⟩,⟨⟨(R Z401 u80 80),Z3933,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1168 85),(R u37 Z1972 37),(R u121 Z3027 121)⟩,⟨⟨Z556,(R Z4033 u127 127),Z556,Z556⟩,Z1393,Z2251,Z3351⟩,⟨⟨(R Z749 u11 11),Z4121,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1582,(R u112 Z2409 112),Z3603⟩⟩,⟨⟨⟨Z174,Z3859,Z174,Z174⟩,(R Z1036 u92 92),Z1855,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z462,Z3951,Z462,Z462⟩,(R u120 Z1218 120),(R u120 Z2043 120),(R u57 Z3112 57)⟩,⟨⟨Z606,Z4052,Z606,Z606⟩,Z1496,(R u112 Z2267 112),Z3439⟩,⟨⟨Z783,Z4158,Z783,Z783⟩,(R (R Z1654 u92 92) u128 128),Z2488,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z924 114),(R u114 Z1750 114),Z2610⟩,⟨⟨Z288,Z3896,Z288,Z288⟩,(R u21 Z1080 21),(R u101 Z1895 101),(R u120 Z2838 120)⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,(R u121 Z1271 121),Z2135,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z660,(R Z4078 u127 127),Z660,Z660⟩,Z1532,Z2336,Z3508⟩⟩,⟨⟨⟨Z87,Z3754,Z87,Z87⟩,Z962,Z1785,Z2646⟩,⟨⟨Z344,Z3918,Z344,Z344⟩,Z1129,(R u101 Z1936 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z541,Z4018,Z541,Z541⟩,(R (R Z1340 u92 92) u122 122),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3319⟩,⟨⟨Z703,(R Z4102 u127 127),Z703,Z703⟩,Z1553,(R u112 Z2371 112),Z3564⟩⟩,⟨⟨⟨Z149,Z3813,Z149,Z149⟩,Z993,Z1818,(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨(R u1 Z414 1),Z3938,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1180,(R u101 Z1987 101),(R u121 Z3040 121)⟩,⟨⟨Z560,Z4037,Z560,Z560⟩,(R u21 Z1456 21),(R u112 Z2255 112),Z3399⟩,⟨⟨Z767,Z4127,Z767,Z767⟩,Z1591,(R u112 Z2417 112),Z3613⟩⟩,⟨⟨⟨Z178,Z3864,Z178,Z178⟩,(R Z1040 u92 92),Z1866,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z471,Z3958,Z471,Z471⟩,Z1222,(R u120 Z2049 120),Z3129⟩,⟨⟨(R Z615 u92 92),Z4058,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1506,Z2276,Z3458⟩,⟨⟨Z791,Z4165,Z791,Z791⟩,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u114 Z2579 114),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3660,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z185,Z3872,Z185,Z185⟩,(R u21 Z1057 21),(R u37 Z1873 37),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z476,Z3965,Z476,Z476⟩,(R u120 Z1227 120),(R u112 Z2055 112),Z3158⟩,⟨⟨Z621,(R Z4064 u127 127),Z621,Z621⟩,Z1513,(R u101 Z2304 101),Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z929 114),(R u114 Z1755 114),(R Z2619 u59 59)⟩,⟨⟨(R Z296 u69 69),Z3903,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1102,Z1905,(R u120 Z2889 120)⟩,⟨⟨Z501,Z3987,Z501,Z501⟩,Z1305,Z2156,(R u64 Z3220 64)⟩,⟨⟨(R Z669 u69 69),Z4083,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1539,(R u112 Z2356 112),Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,Z971,Z1798,Z2667⟩,⟨⟨Z353,Z3924,Z353,Z353⟩,(R u21 Z1144 21),(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨⟨Z546,Z4023,Z546,Z546⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2217,Z3327⟩,⟨⟨(R Z720 u80 80),Z4109,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1565,Z2382,Z3577⟩⟩,⟨⟨⟨Z157,Z3830,Z157,Z157⟩,(R Z1013 u28 28),(R Z1839 u44 44),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z443 65),Z3944,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1194,(R u101 Z1998 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4044,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,(R u85 Z1475 85),(R u112 Z2260 112),Z3415⟩,⟨⟨(R Z774 u80 80),Z4148,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1609,(R u112 Z2472 112),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,Z1712,Z2594⟩,⟨⟨Z190,Z3879,Z190,Z190⟩,(R u85 Z1064 85),(R u37 Z1885 37),(R u114 Z2796 114)⟩,⟨⟨Z480,Z3969,Z480,Z480⟩,(R u57 Z1242 57),(R u121 Z2096 121),(R u64 Z3174 64)⟩,⟨⟨Z645,Z4068,Z645,Z645⟩,Z1520,(R u101 Z2313 101),Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1760,Z2637⟩,⟨⟨Z308,Z3907,Z308,Z308⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R u120 Z2908 120)⟩,⟨⟨Z505,Z3997,Z505,Z505⟩,(R Z1313 u58 58),(R Z2167 u122 122),(R Z3237 u59 59)⟩,⟨⟨Z677,Z4092,Z677,Z677⟩,Z1543,Z2362,Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3784,(R u65 Z125 65),(R u65 Z125 65)⟩,Z981,Z1808,(R u114 Z2676 114)⟩,⟨⟨Z377,Z3928,Z377,Z377⟩,(R u85 Z1159 85),(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,(R Z1390 u92 92),Z2221,Z3337⟩,⟨⟨Z734,Z4114,Z734,Z734⟩,Z1572,Z2400,Z3598⟩⟩,⟨⟨⟨Z161,Z3841,Z161,Z161⟩,Z1027,(R Z1843 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z450 65),Z3948,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1215 120),Z2011,Z3105⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4049 u127 127),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u85 Z1488 85),Z2264,Z3433⟩,⟨⟨Z779,(R Z4153 u127 127),Z779,Z779⟩,(R Z1627 u28 28),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3696,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z920,(R Z1735 u50 50),Z2604⟩,⟨⟨Z285,Z3885,Z285,Z285⟩,Z1076,(R u101 Z1891 101),Z2823⟩,⟨⟨Z491,Z3975,Z491,Z491⟩,Z1256,(R u121 Z2109 121),Z3204⟩,⟨⟨Z654,Z4074,Z654,Z654⟩,Z1527,Z2325,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3749,(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,Z1773,Z2643⟩,⟨⟨Z335,Z3915,Z335,Z335⟩,(R u85 Z1111 85),(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨Z510,Z4013,Z510,Z510⟩,(R (R Z1337 u92 92) u122 122),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u64 Z3277 64)⟩,⟨⟨Z692,Z4099,Z692,Z692⟩,Z1547,(R u112 Z2368 112),Z3559⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3792,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z988 u81 81),Z1814,(R u120 Z2680 120)⟩,⟨⟨(R Z403 u80 80),Z3934,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1169 85),(R u37 Z1973 37),(R u121 Z3028 121)⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,Z1447,Z2252,Z3372⟩,⟨⟨Z761,Z4122,Z761,Z761⟩,Z1584,(R u112 Z2412 112),Z3604⟩⟩,⟨⟨⟨Z175,Z3861,Z175,Z175⟩,(R Z1037 u92 92),Z1857,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z463,Z3954,Z463,Z463⟩,Z1219,(R u120 (R u112 Z2045 112) 120),(R u57 Z3117 57)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4053,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1500,(R u112 Z2268 112),Z3446⟩,⟨⟨Z785,Z4159,Z785,Z785⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z2511 u50 50),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z925 114),Z1751,Z2613⟩,⟨⟨Z289,Z3897,Z289,Z289⟩,(R u21 Z1081 21),(R u101 Z1896 101),(R u120 Z2839 120)⟩,⟨⟨Z497,(R Z3980 u127 127),Z497,Z497⟩,(R u121 Z1274 121),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨Z663,Z4079,Z663,Z663⟩,Z1533,Z2346,Z3509⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,Z967,Z1788,Z2647⟩,⟨⟨Z346,Z3919,Z346,Z346⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨⟨Z542,Z4019,Z542,Z542⟩,Z1341,(R (R (R Z2196 u11 11) u41 41) u59 59),Z3321⟩,⟨⟨Z707,Z4103,Z707,Z707⟩,Z1554,Z2372,Z3569⟩⟩,⟨⟨⟨Z150,Z3816,Z150,Z150⟩,Z995,Z1819,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨(R (R Z429 u11 11) u41 41),(R Z3939 u127 127),(R (R Z429 u11 11) u41 41),(R (R Z429 u11 11) u41 41)⟩,Z1182,(R u101 Z1988 101),(R u121 Z3041 121)⟩,⟨⟨Z564,Z4038,Z564,Z564⟩,(R u21 Z1461 21),(R u112 Z2256 112),Z3403⟩,⟨⟨Z769,Z4128,Z769,Z769⟩,Z1596,Z2421,Z3614⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,(R Z1041 u92 92),Z1867,Z2753⟩,⟨⟨Z472,Z3959,Z472,Z472⟩,(R u120 Z1223 120),(R u120 (R u112 Z2051 112) 120),(R u121 Z3137 121)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4059,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1507,(R u37 Z2278 37),Z3465⟩,⟨⟨Z794,(R Z4166 u127 127),Z794,Z794⟩,Z1659,(R u114 Z2580 114),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z187,Z3874,Z187,Z187⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u120 Z2793 120)⟩,⟨⟨Z477,Z3966,Z477,Z477⟩,(R u120 Z1228 120),(R u120 Z2056 120),(R u64 Z3161 64)⟩,⟨⟨Z622,Z4065,Z622,Z622⟩,Z1517,(R u101 Z2307 101),Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z930 u81 81),Z1756,Z2626⟩,⟨⟨(R Z297 u69 69),Z3904,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R u120 Z2901 120)⟩,⟨⟨Z502,Z3990,Z502,Z502⟩,(R (R Z1310 u28 28) u58 58),Z2158,(R u64 Z3221 64)⟩,⟨⟨(R Z670 u69 69),Z4084,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,(R u112 Z2358 112),Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,Z972,Z1799,(R (R Z2670 u50 50) u56 56)⟩,⟨⟨Z373,Z3925,Z373,Z373⟩,(R u85 Z1156 85),Z1957,(R u121 Z2940 121)⟩,⟨⟨Z547,Z4024,Z547,Z547⟩,(R (R Z1367 u11 11) u59 59),Z2218,Z3328⟩,⟨⟨(R Z721 u80 80),Z4111,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1566,Z2394,Z3578⟩⟩,⟨⟨⟨Z158,Z3833,Z158,Z158⟩,(R Z1014 u28 28),(R Z1840 u44 44),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z446 65),Z3945,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1199,(R u101 Z1999 101),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4045,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,(R u85 Z1481 85),(R u112 Z2261 112),Z3417⟩,⟨⟨(R Z775 u80 80),Z4149,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u64 Z1616 64),(R (R u112 Z2482 112) u128 128),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,Z1723,Z2595⟩,⟨⟨Z191,Z3880,Z191,Z191⟩,(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),(R u114 Z2797 114)⟩,⟨⟨Z484,Z3970,Z484,Z484⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R Z3183 u58 58)⟩,⟨⟨Z647,Z4069,Z647,Z647⟩,Z1521,(R u101 Z2317 101),Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R u65 Z66 65),(R u65 Z66 65)⟩,Z944,Z1765,Z2639⟩,⟨⟨(R Z326 u5 5),Z3908,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1108 85),(R u37 Z1913 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z506,Z4003,Z506,Z506⟩,(R (R Z1314 u28 28) u58 58),(R Z2168 u122 122),(R u64 Z3265 64)⟩,⟨⟨Z680,Z4093,Z680,Z680⟩,Z1544,Z2365,Z3531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3786,(R u65 Z126 65),(R u65 Z126 65)⟩,Z982,Z1809,(R u114 Z2677 114)⟩,⟨⟨Z398,Z3929,Z398,Z398⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u121 Z2944 121)⟩,⟨⟨Z554,Z4031,Z554,Z554⟩,(R Z1391 u92 92),Z2222,Z3339⟩,⟨⟨(R Z747 u11 11),Z4117,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1577,Z2401,Z3601⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,Z1031,(R Z1844 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z455,Z3949,Z455,Z455⟩,Z1216,(R (R Z2035 u48 48) u56 56),(R u57 Z3106 57)⟩,⟨⟨Z593,Z4050,Z593,Z593⟩,(R u85 Z1490 85),Z2265,Z3436⟩,⟨⟨Z780,Z4156,Z780,Z780⟩,Z1634,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3707,Z35,Z35⟩,(R u114 Z922 114),(R Z1737 u50 50),Z2606⟩,⟨⟨Z286,Z3886,Z286,Z286⟩,(R u21 Z1077 21),(R u101 Z1892 101),Z2824⟩,⟨⟨Z492,Z3976,Z492,Z492⟩,(R u121 Z1265 121),Z2112,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z656,Z4076,Z656,Z656⟩,Z1529,Z2329,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,Z956,Z1774,Z2644⟩,⟨⟨Z336,Z3916,Z336,Z336⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨Z511,(R Z4015 u127 127),Z511,Z511⟩,(R (R Z1338 u92 92) u122 122),(R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59),Z3317⟩,⟨⟨Z694,Z4100,Z694,Z694⟩,Z1550,(R u112 Z2369 112),Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,Z989,Z1815,Z2682⟩,⟨⟨(R Z404 u80 80),Z3935,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R u121 Z3029 121)⟩,⟨⟨Z558,Z4035,Z558,Z558⟩,(R u21 Z1449 21),Z2253,Z3384⟩,⟨⟨Z762,(R Z4123 u127 127),Z762,Z762⟩,Z1585,(R u112 Z2413 112),Z3610⟩⟩,⟨⟨⟨Z176,Z3862,Z176,Z176⟩,Z1038,Z1859,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z466,Z3955,Z466,Z466⟩,Z1220,(R u112 Z2046 112),(R u57 Z3118 57)⟩,⟨⟨(R Z613 u80 80),Z4054,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1501,Z2269,Z3449⟩,⟨⟨Z788,(R Z4160 u127 127),Z788,Z788⟩,(R (R Z1656 u80 80) u128 128),(R u121 (R u114 Z2516 114) 121),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,Z926,(R u114 Z1752 114),(R Z2615 u59 59)⟩,⟨⟨Z291,Z3900,Z291,Z291⟩,(R u21 Z1082 21),(R u101 Z1898 101),(R u120 Z2842 120)⟩,⟨⟨Z498,Z3981,Z498,Z498⟩,(R u121 Z1277 121),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z665 u69 69),Z4080,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1536,Z2347,Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3757,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,Z1791,Z2655⟩,⟨⟨(R Z348 u69 69),Z3920,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨⟨Z543,Z4020,Z543,Z543⟩,(R (R Z1363 u28 28) u59 59),Z2197,Z3322⟩,⟨⟨Z714,Z4104,Z714,Z714⟩,Z1559,Z2374,Z3570⟩⟩,⟨⟨⟨Z151,Z3821,Z151,Z151⟩,Z999,Z1822,(R u114 Z2687 114)⟩,⟨⟨(R u65 Z434 65),Z3940,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,(R u101 Z1995 101),Z3052⟩,⟨⟨Z565,Z4039,Z565,Z565⟩,(R u21 Z1462 21),Z2257,Z3408⟩,⟨⟨(R Z771 u80 80),Z4130,(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1603 u127 127),(R Z2434 u127 127),Z3615⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,(R u21 Z1044 21),Z1868,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z473,(R Z3960 u127 127),Z473,Z473⟩,(R u120 Z1224 120),(R u112 Z2052 112),(R u121 Z3138 121)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4060,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1510,(R u37 Z2284 37),Z3467⟩,⟨⟨(R Z800 u48 48),(R Z4167 u127 127),(R Z800 u48 48),(R Z800 u48 48)⟩,(R u37 (R u1 Z1666 1) 37),(R u114 Z2583 114),Z3653⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
