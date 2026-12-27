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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408231) (lf 57349) (lf 57349)) (lf 56628540203047) (lf 1630279) (lf 1908905)) (node (node (lf 110512261177481) (lf 138548666662936) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 15906513101) (lf 16712130743)) (node (node (lf 99516339626131) (lf 13087703092) (lf 99516339626131) (lf 99516339626131)) (lf 103366241173668) (lf 135804653084887) (lf 3211535)) (node (node (lf 51129237069837) (lf 14362173526) (lf 51129237069837) (lf 51129237069837)) (lf 9298010295745849426076) (lf 69825364418639) (lf 3178813))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (lf 26940786663461) (lf 118211393151111) (lf 2056427)) (node (node (lf 918828891648401540) (lf 138548935098396) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 14027448519) (lf 8523833403)) (node (node (lf 3691192339) (lf 126456051843126) (lf 3691192339) (lf 3691192339)) (lf 1531963) (lf 136903762043033) (lf 3244315)) (node (node (lf 2080595983) (lf 138555109113976) (lf 2080595983) (lf 2080595983)) (lf 96114251527134608856891438) (lf 14899970264) (lf 3260741))) (node (node (node (lf 4764803079) (lf 3342721) (lf 4764803079) (lf 4764803079)) (lf 1044931881915957384) (lf 114912455598217) (lf 13503516619794991923246)) (node (node (lf 82209907356971112272592904) (lf 138549069316126) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751766697) (lf 1712335) (lf 139105000063164)) (node (node (lf 10256777031044749737990) (lf 12885934144) (lf 10256777031044749737990) (lf 10256777031044749737990)) (lf 35738222026805) (lf 8255168603) (lf 3211559)) (node (lf 35736342749201) (lf 11806208975238779502624) (lf 1892455) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 85772107743256) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 1794253) (lf 1007667)) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (lf 92484965266054652776169490) (lf 51132995510293) (lf 3187075)) (node (node (lf 10404368998033204142098) (lf 1597566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472891) (lf 14832853205) (lf 3391789)) (node (lf 10773096719422698307588) (lf 1613893) (lf 9076870067985174806694) (lf 3178845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 47833655336967) (lf 16712016073)) (node (node (lf 7379454317793297612932) (lf 98966515908636) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449485359) (lf 15906611405) (lf 2039929)) (node (node (lf 99516339658901) (lf 126455917625396) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 1108004270019068102) (lf 3178773)) (node (node (lf 51131384569877) (lf 14362329174) (lf 51131384569877) (lf 51131384569877)) (lf 35738356211759) (lf 14967070935) (lf 3162431))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929636) (lf 8486466157489704943750) (lf 1941709)) (node (node (lf 87420906365063) (lf 98966650126366) (lf 87420906365063) (lf 87420906365063)) (lf 8781505959783715618958) (lf 14966972615) (lf 16980598971)) (node (node (lf 5838725145) (lf 138550679928886) (lf 5838725145) (lf 5838725145)) (lf 3959840795) (lf 136903762026697) (lf 3522845)) (node (lf 86441664369572614550798350) (lf 106115691372719) (lf 1859683) (lf 3227975))) (node (node (node (lf 9597689991) (lf 98965710602256) (lf 9597689991) (lf 9597689991)) (lf 876589) (lf 8560262138234951729288) (lf 16040714415)) (node (node (lf 936828446616682632) (lf 12214255651) (lf 936828446616682632) (lf 936828446616682632)) (lf 12953460909) (lf 1712333) (lf 8523833439)) (node (node (lf 1677893641) (lf 14228676692) (lf 1677893641) (lf 1677893641)) (lf 68723570860061) (lf 14967070931) (lf 3326247)) (node (lf 35736342700049) (lf 12953567420) (lf 13208364209916567371846) (lf 3342673))) (node (node (node (lf 79791760533807327459983364) (lf 98966247473176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234853) (lf 1925327) (lf 2023651)) (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 1531274456545656852) (lf 3260675)) (node (node (lf 102815008792731) (lf 13422649416) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138605) (lf 14832804045) (lf 3309875)) (node (lf 12148088997) (lf 11953868503918561476612) (lf 57731273269289) (lf 3293533)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 98531217821735768159698950) (lf 1925227)) (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 1695823) (lf 16712122584)) (node (node (lf 117110136316053) (lf 138550545711156) (lf 117110136316053) (lf 117110136316053)) (lf 4228309031) (lf 119311441764553) (lf 3227927)) (node (node (lf 85837127663781805736230924) (lf 138553901154406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956063) (lf 14966972575) (lf 3375425))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (lf 97318121824421) (lf 12101532530700077023300) (lf 15906480301)) (node (node (lf 113811198713999) (lf 13087522846) (lf 113811198713999) (lf 113811198713999)) (lf 35737416605737) (lf 14966972559) (lf 8389615709)) (node (node (lf 3691241491) (lf 109964048269376) (lf 3691241491) (lf 3691241491)) (lf 12685107355) (lf 14564270233) (lf 3244321)) (node (lf 999903581552459918) (lf 105015642808479) (lf 15906709669) (lf 3408201))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 745549) (lf 15906513073)) (node (node (lf 1204243) (lf 14227767331) (lf 1204243) (lf 1204243)) (lf 11879653521) (lf 1712273) (lf 69826438225983)) (node (node (lf 118757524668552) (lf 15436636262) (lf 118757524668552) (lf 118757524668552)) (lf 35738221912093) (lf 9224371956933029675162) (lf 3506473)) (node (lf 10625612834976674545680) (lf 1597507) (lf 131407277777063) (lf 3473749))) (node (node (node (lf 110511187370119) (lf 13087473688) (lf 110511187370119) (lf 110511187370119)) (lf 12685025453) (lf 1679437) (lf 2056403)) (node (node (lf 46730922074117) (lf 11275165736) (lf 46730922074117) (lf 46730922074117)) (lf 29140480991253) (lf 990910679573217476) (lf 3350935)) (node (node (lf 120409073901723) (lf 13422805064) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472877) (lf 14832738461) (lf 3473717)) (node (lf 12148056197) (lf 14295834821) (lf 15638257865) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (lf 819750800968704134) (lf 127008023060679) (lf 1007723)) (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 11879702671) (lf 7449731143) (lf 8523849851)) (node (node (lf 117110136283269) (lf 13087719478) (lf 117110136283269) (lf 117110136283269)) (lf 135252682399922) (lf 16711885015) (lf 3408153)) (node (node (lf 990895282651873428) (lf 16912449643) (lf 990895282651873428) (lf 990895282651873428)) (lf 69823216672815) (lf 14967087313) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 12101532530700077023240) (lf 1957999)) (node (node (lf 927837190414786694) (lf 126454441230366) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702697) (lf 44535523123217) (lf 14020088513050138345532)) (node (node (lf 5838725127) (lf 12885778496) (lf 5838725127) (lf 5838725127)) (lf 12550824091) (lf 1794139) (lf 3260709)) (node (lf 18144022470673) (lf 35738221944865) (lf 129757943185572) (lf 3162443))) (node (node (node (lf 40134925950983) (lf 15771762704) (lf 40134925950983) (lf 40134925950983)) (lf 1532079) (lf 876635) (lf 130857723101360)) (node (node (lf 10403094675) (lf 16643981347) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 14698602707) (lf 8523817025)) (node (node (lf 118757524668552) (lf 16644595832) (lf 118757524668552) (lf 118757524668552)) (lf 68723570745373) (lf 68725718556749) (lf 3244331)) (node (lf 811043) (lf 1614019) (lf 9076870068535266394278) (lf 3408215))) (node (node (node (lf 92919001325701) (lf 126454038577176) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 7315497029) (lf 1728691)) (node (node (lf 46732801122309) (lf 11275321384) (lf 46732801122309) (lf 46732801122309)) (lf 1387137825643986964) (lf 990910679573102740) (lf 3178761)) (node (node (lf 981886983818403986) (lf 136353669906516) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971869) (lf 9298154428528259072156) (lf 3408183)) (node (lf 56628003282983) (lf 117111747289221) (lf 15638257833) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (lf 88858040197222780681601030) (lf 47834058006599) (lf 16712016073)) (node (node (lf 110512261243017) (lf 10201579544) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 14832738501) (lf 16577781975)) (node (node (lf 117108525670547) (lf 109963242962996) (lf 117108525670547) (lf 117108525670547)) (lf 103366241173652) (lf 9076798002144061571270) (lf 3244303)) (node (node (lf 33537319477269) (lf 15772336214) (lf 33537319477269) (lf 33537319477269)) (lf 1564735) (lf 52232641437727) (lf 3244349))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 127008023044231) (lf 1941613)) (node (node (lf 918828892453707908) (lf 10470015004) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 14966989007) (lf 8255135803)) (node (node (lf 5838675987) (lf 12214689846) (lf 5838675987) (lf 5838675987)) (lf 4094124083) (lf 14564368585) (lf 3277083)) (node (node (lf 4228112411) (lf 16644030584) (lf 4228112411) (lf 4228112411)) (lf 96114251522628260181950494) (lf 14899970256) (lf 3293509))) (node (node (node (lf 319495) (lf 83572547584016) (lf 319495) (lf 319495)) (lf 1044931881915941000) (lf 8560262142083443769540) (lf 13503584176538449985582)) (node (node (lf 82209907429028706310520840) (lf 10604232734) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 97318390276241) (lf 14027448465) (lf 139104999932092)) (node (node (lf 10256777044239291924486) (lf 13422362691) (lf 10256777044239291924486) (lf 10256777044239291924486)) (lf 35738222026781) (lf 8255135771) (lf 3227943)) (node (lf 18143888220177) (lf 106115691421873) (lf 61029808365639) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 86871619387416) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 1925325) (lf 811059)) (node (node (lf 29138736029715) (lf 105564391079976) (lf 29138736029715) (lf 29138736029715)) (lf 12282405043) (lf 186923151433796) (lf 3195139)) (node (node (lf 10404369013426366930962) (lf 116561655005256) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916399665309) (lf 16980353243) (lf 3522861)) (node (lf 10773132750418740527108) (lf 46734412161093) (lf 1908841) (lf 3195229)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 56629748359175) (lf 16712016041)) (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (lf 3154436111) (lf 14832738445) (lf 25233924200)) (node (node (lf 117108525703317) (lf 12080472116) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 1108007568621101254) (lf 3277077)) (node (node (lf 85835946946058649289785356) (lf 15435915366) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738356211743) (lf 14967070879) (lf 3211583))) (node (node (node (lf 10000343173) (lf 3277179) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 1646665) (lf 1941677)) (node (node (lf 96216999387271) (lf 100066161770526) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 16040714439) (lf 16846119099)) (node (node (lf 3691192327) (lf 12214845494) (lf 3691192327) (lf 3691192327)) (lf 8254873627) (lf 119311307448473) (lf 3522847)) (node (lf 104464276209806) (lf 106115691372703) (lf 13060772241828601151522) (lf 3293511))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 483375) (lf 8560262142083443769480) (lf 1076488969238724782)) (node (node (lf 936845489248256140) (lf 12885426211) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879686289) (lf 14027432081) (lf 8523735135)) (node (node (lf 1261025489527668744) (lf 14362001475) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738221977645) (lf 14967070875) (lf 3375401)) (node (lf 10625612834976808796184) (lf 106115624304816) (lf 13208364209916567371814) (lf 3375445))) (node (node (node (lf 84122371432583) (lf 100065759117336) (lf 84122371432583) (lf 84122371432583)) (lf 4094009357) (lf 1794243) (lf 2023635)) (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 12282388627) (lf 1531274456545656852) (lf 3293443)) (node (node (lf 120407194837147) (lf 15772221512) (lf 120407194837147) (lf 120407194837147)) (lf 106115557138589) (lf 16980353237) (lf 3375413)) (node (lf 11342749829) (lf 117111747322053) (lf 66527500509225) (lf 3342685)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 100617059360903) (lf 118211393167559) (lf 893035)) (node (node (lf 95117487743109) (lf 109961632350236) (lf 95117487743109) (lf 95117487743109)) (lf 91277957943850287122137102) (lf 5436465223) (lf 136905708339416)) (node (node (lf 99516339626117) (lf 12080627764) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036711974) (lf 136903762043093) (lf 3277079)) (node (node (lf 86322065875085) (lf 15436071014) (lf 86322065875085) (lf 86322065875085)) (lf 34638576148511) (lf 122610245099679) (lf 3408193))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 12101424440460528091144) (lf 16980484301)) (node (node (lf 96217938911367) (lf 109961766567966) (lf 96217938911367) (lf 96217938911367)) (lf 26941055115281) (lf 16040714383) (lf 8389615677)) (node (node (lf 5838725139) (lf 116561118134336) (lf 5838725139) (lf 5838725139)) (lf 16845873339) (lf 16711884953) (lf 3178789)) (node (lf 122058542669966) (lf 864796144299262110) (lf 15637979301) (lf 3457353))) (node (node (node (lf 13356032135) (lf 109960827043856) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 876621) (lf 130857723298000)) (node (node (lf 172051) (lf 14362001443) (lf 172051) (lf 172051)) (lf 12953460881) (lf 14430150867) (lf 14093884496544365527102)) (node (node (lf 14496768148) (lf 1925187) (lf 14496768148) (lf 14496768148)) (lf 33538661785629) (lf 1810525) (lf 3522857)) (node (lf 303139) (lf 565315) (lf 128108608413863) (lf 3490133))) (node (node (node (lf 110512261111943) (lf 109961363914776) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 5436448837) (lf 2056371)) (node (node (lf 46732801155093) (lf 15771959336) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 990910679573217428) (lf 3416479)) (node (node (lf 837756402579759250) (lf 117661971955796) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472861) (lf 16980353181) (lf 3506485)) (node (lf 810742502202318980) (lf 117111478853765) (lf 15638257833) (lf 3342687)))) (node (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487942) (lf 118210990497927) (lf 1941739)) (node (node (lf 112711552868493) (lf 10469859356) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 5302181903) (lf 8389615707)) (node (node (lf 6641530511650192507012) (lf 109963377180726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 135252212596902) (lf 14564384921) (lf 3473689)) (node (node (lf 990895282651824268) (lf 16913358972) (lf 990895282651824268) (lf 990895282651824268)) (lf 69823216672799) (lf 14832836817) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957412) (lf 12101532530700077006856) (lf 69826438291535)) (node (node (lf 927837191354310790) (lf 10604077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783057) (lf 1513254010252525584) (lf 139105067049149)) (node (node (lf 5838921759) (lf 15772155968) (lf 5838921759) (lf 5838921759)) (lf 16845856923) (lf 6376104027) (lf 3309861)) (node (lf 35736342749213) (lf 4362575921) (lf 127558517031076) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 136349106503696) (lf 22541666164741) (lf 22541666164741)) (lf 1925295) (lf 12175328519692063703106) (lf 130857454665904)) (node (node (lf 14161191059) (lf 16912449571) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 14430134419) (lf 8389599297)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 95509714830349899919622172) (lf 51132995575837) (lf 3260715)) (node (lf 1351717) (lf 1630403) (lf 8781695141208057757862) (lf 3473751))) (node (node (node (lf 110511187370117) (lf 10201423896) (lf 110511187370117) (lf 110511187370117)) (lf 12684992653) (lf 5167947789) (lf 1126035161941164210)) (node (node (lf 83417800140907063963435012) (lf 100067638165556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 1761367) (lf 3326217)) (node (node (lf 981886983952621714) (lf 138552693194836) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905906333) (lf 1826911) (lf 3473719)) (node (lf 30239321546759) (lf 13758931077) (lf 136904835915945) (lf 3309923))))) (node (node (node (node (node (lf 548869) (lf 3506535) (lf 548869) (lf 548869)) (lf 88859811120685952352403462) (lf 56630151028807) (lf 16712016041)) (node (node (lf 6198790635083801870468) (lf 10469269532) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 15906480325) (lf 16577781943)) (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (lf 99517749035156) (lf 999917878962176198) (lf 3326223)) (node (node (lf 51129505521685) (lf 136353804124246) (lf 51129505521685) (lf 51129505521685)) (lf 35738356244535) (lf 69825364418591) (lf 3277117))) (node (node (node (lf 4630683653) (lf 3162491) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 7896134315035445444742) (lf 1639370194860736556)) (node (node (lf 9961593105863934074886) (lf 10603487262) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 16040730831) (lf 114248139091603012690067514)) (node (node (lf 2080579591) (lf 15772074038) (lf 2080579591) (lf 2080579591)) (lf 8254890043) (lf 16711885013) (lf 3391773)) (node (node (lf 4228112399) (lf 16912466044) (lf 4228112399) (lf 4228112399)) (lf 106115691405495) (lf 14899937488) (lf 3342661))) (node (node (node (lf 581639) (lf 86871082516496) (lf 581639) (lf 581639)) (lf 385069) (lf 7969930299079227113608) (lf 16040911055)) (node (node (lf 82209907429036952849072140) (lf 11274616867) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686313) (lf 14027432137) (lf 1139548160517701820)) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (lf 33539064504349) (lf 14967087323) (lf 3260711)) (node (lf 35736342732825) (lf 106115624304816) (lf 61029808365607) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 10200834072) (lf 40134926016521) (lf 40134926016521)) (lf 4094009381) (lf 1695939) (lf 203417839222834)) (node (node (lf 46730922074131) (lf 11274838056) (lf 46730922074131) (lf 46730922074131)) (lf 12550840499) (lf 186923151433748) (lf 3227907)) (node (node (lf 10404369013426501148690) (lf 117661166649416) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100906021045) (lf 14832853149) (lf 3522863)) (node (lf 99517413531813) (lf 46734143692805) (lf 66527500755017) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 56630687948871) (lf 15638012073)) (node (node (lf 9887797121270329483268) (lf 105563585773596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 15906480269) (lf 136905708339416)) (node (node (lf 99516071190661) (lf 15772057652) (lf 99516071190661) (lf 99516071190661)) (lf 4228309043) (lf 1108007568553951430) (lf 3293461)) (node (node (lf 85837127663781805736280084) (lf 15772467302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956087) (lf 14967038159) (lf 3244351))) (node (node (node (lf 11074084997) (lf 3309947) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 44535120453701) (lf 16980484301)) (node (node (lf 96217938927759) (lf 105563719991326) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622121) (lf 13893165199) (lf 1135045110511911098)) (node (node (lf 5838675975) (lf 12885450816) (lf 5838675975) (lf 5838675975)) (lf 94905178124558541550665754) (lf 136903762026649) (lf 3178785)) (node (lf 122056462254222) (lf 106115691307167) (lf 1892579) (lf 3342663))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 876591) (lf 8560262142083443753096) (lf 16040960209)) (node (node (lf 936845489248256136) (lf 1597475) (lf 936845489248256136) (lf 936845489248256136)) (lf 106114751733905) (lf 1712329) (lf 8523735103)) (node (node (lf 119307280490633) (lf 14362894422) (lf 119307280490633) (lf 119307280490633)) (lf 35738221977629) (lf 14698569883) (lf 3408169)) (node (lf 10625612834976808796176) (lf 12953567408) (lf 13208337187768711561254) (lf 3391829))) (node (node (node (lf 110510650499207) (lf 105563317338136) (lf 110510650499207) (lf 110510650499207)) (lf 90673421238059478307602444) (lf 1925339) (lf 2023603)) (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 121510599237781) (lf 3318163)) (node (node (lf 120409073885339) (lf 136352864600136) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472885) (lf 14832803997) (lf 3391797)) (node (lf 99517413499013) (lf 13758963909) (lf 1908967) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 127007486189767) (lf 909419)) (node (node (lf 112709673787525) (lf 116558702215196) (lf 112709673787525) (lf 112709673787525)) (lf 11879702695) (lf 6376005711) (lf 16712007896)) (node (node (lf 117108525670533) (lf 105565330604086) (lf 117108525670533) (lf 117108525670533)) (lf 104465887019174) (lf 119311441764505) (lf 3293463)) (node (node (lf 103914386137229) (lf 16643981419) (lf 103914386137229) (lf 103914386137229)) (lf 69823216705591) (lf 1004422578034032798) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 128104984289447) (lf 99135754491495030974873608) (lf 16980484269)) (node (node (lf 113810124955783) (lf 116558836432926) (lf 113810124955783) (lf 113810124955783)) (lf 35737416572945) (lf 8781650092566125265038) (lf 68727731888189)) (node (node (lf 5838921747) (lf 117660629778496) (lf 5838921747) (lf 5838921747)) (lf 12819325083) (lf 136903761928345) (lf 3195173)) (node (lf 999903581552459918) (lf 860289795624386718) (lf 15906414757) (lf 3490121))) (node (node (node (lf 891803995215036551) (lf 116557896908816) (lf 891803995215036551) (lf 891803995215036551)) (lf 1532077) (lf 745551) (lf 130857723297968)) (node (node (lf 3422724115) (lf 15435874339) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 14698586323) (lf 8523849849)) (node (node (lf 118757524668552) (lf 1597547) (lf 118757524668552) (lf 118757524668552)) (lf 68723570810925) (lf 68725718605909) (lf 3162411)) (node (lf 319523) (lf 581699) (lf 131407143297191) (lf 3539285))) (node (node (node (lf 84122371432581) (lf 116558433779736) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 6241787981) (lf 1859795)) (node (node (lf 46731190509573) (lf 136350717116456) (lf 46731190509573) (lf 46731190509573)) (lf 1387141674136125476) (lf 972894631594852500) (lf 3547567)) (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996946589) (lf 139103053717661) (lf 3522869)) (node (lf 1368103) (lf 13490495621) (lf 16712016103) (lf 3514795)))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (lf 1035927981531652230) (lf 127007083520135) (lf 1958123)) (node (node (lf 112711552966797) (lf 15771861020) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 7449862223) (lf 8389615675)) (node (node (lf 7822122132367603810436) (lf 116560447045686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 135252682399910) (lf 136903762043081) (lf 3490073)) (node (node (lf 1302559) (lf 1032299) (lf 1302559) (lf 1302559)) (lf 69823216607263) (lf 122060556402896) (lf 3178821))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 114912455614661) (lf 69826438291503)) (node (node (lf 26939175837705) (lf 15771877406) (lf 26939175837705) (lf 26939175837705)) (lf 12953460911) (lf 14027448521) (lf 139104127525053)) (node (node (lf 5838921735) (lf 136352327729216) (lf 5838921735) (lf 5838921735)) (lf 9224227824150620029082) (lf 8255152219) (lf 3326245)) (node (lf 18144022437905) (lf 4362575905) (lf 129757540286628) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 138548129792016) (lf 40133852209157) (lf 40133852209157)) (lf 128655344124076) (lf 1695949) (lf 129757943038128)) (node (node (lf 14161240211) (lf 1032227) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 8043744303020015894674) (lf 211114689265728)) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187765) (lf 68725718556701) (lf 3309867)) (node (lf 29140078370853) (lf 1728707) (lf 9076843046387410583718) (lf 3490135))) (node (node (node (lf 110512261111941) (lf 15771828248) (lf 110512261111941) (lf 110512261111941)) (lf 15906349229) (lf 14027432133) (lf 16712130791)) (node (node (lf 99516071190675) (lf 105565196386356) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136010772) (lf 6376054855) (lf 3178765)) (node (node (lf 1286173) (lf 14228111444) (lf 1286173) (lf 1286173)) (lf 7084401006900703232156) (lf 69825364451415) (lf 3522871)) (node (lf 56628540153895) (lf 14295801989) (lf 2040041) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3539303) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 56630687899719) (lf 15638012073)) (node (node (lf 7379454313395251101828) (lf 92369446043676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 13758931085) (lf 16577650871)) (node (node (lf 86321931657349) (lf 117659824472116) (lf 86321931657349) (lf 86321931657349)) (lf 846776247694688404) (lf 1108007568621101266) (lf 3522833)) (node (node (lf 51131384602653) (lf 138552827412566) (lf 51131384602653) (lf 51131384602653)) (lf 35738356244511) (lf 12913288357382577569822) (lf 3309885))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 8486430125394151096454) (lf 2072813)) (node (node (lf 9961593105864873598982) (lf 92369580261406) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040452239) (lf 14027448463) (lf 16980599003)) (node (node (lf 3691241497) (lf 136351656640566) (lf 3691241497) (lf 3691241497)) (lf 8254906427) (lf 14564368537) (lf 3440925)) (node (lf 6375596047) (lf 106115691405471) (lf 14765719760) (lf 3162439))) (node (node (node (lf 4765048839) (lf 9663963152) (lf 4765048839) (lf 4765048839)) (lf 483373) (lf 8560226109437932765320) (lf 16040911023)) (node (node (lf 114910844559497) (lf 12080021539) (lf 114910844559497) (lf 114910844559497)) (lf 106114751766673) (lf 14027432137) (lf 139104060407996)) (node (node (lf 2214797333) (lf 14227767363) (lf 2214797333) (lf 2214797333)) (lf 68723570860085) (lf 14832853147) (lf 3309863)) (node (lf 35736342732817) (lf 106115624304816) (lf 56631493189671) (lf 3211601))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 3020201997) (lf 1794255) (lf 2056439)) (node (node (lf 46731190509587) (lf 13087604776) (lf 46731190509587) (lf 46731190509587)) (lf 12148170899) (lf 186922681532436) (lf 3252619)) (node (node (lf 87421711769747) (lf 126457259802696) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021021) (lf 139103053766869) (lf 3277107)) (node (lf 11611218085) (lf 11953832472922519257092) (lf 66527500754985) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 98531217785703672605851654) (lf 136904835670185)) (node (node (lf 9887797121271134789636) (lf 10469531676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228243471) (lf 8707854109071898083468) (lf 16712122600)) (node (node (lf 117108257235077) (lf 136351522422836) (lf 117108257235077) (lf 117108257235077)) (lf 3691405351) (lf 14564384981) (lf 3211543)) (node (node (lf 85837127663781805736280076) (lf 136354877866086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738356146207) (lf 14967038111) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3342715) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 40136939708425) (lf 16980484269)) (node (node (lf 113810124972175) (lf 10603749406) (lf 113810124972175) (lf 113810124972175)) (lf 26941189333009) (lf 16040845519) (lf 2072701)) (node (node (lf 5838921753) (lf 13087801408) (lf 5838921753) (lf 5838921753)) (lf 12819341499) (lf 16711885001) (lf 3211553)) (node (lf 122058542669978) (lf 105015911309471) (lf 15906709701) (lf 3375433))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (lf 876603) (lf 647245) (lf 16040960177)) (node (node (lf 936845489248239752) (lf 13422362659) (lf 936845489248239752) (lf 936845489248239752)) (lf 12953460905) (lf 14027399313) (lf 69827243532351)) (node (node (lf 10268868744) (lf 15435874371) (lf 10268868744) (lf 10268868744)) (lf 68723839311925) (lf 16846119067) (lf 3457321)) (node (lf 10625612834976808763408) (lf 12953551024) (lf 13208364209916567142438) (lf 3424597))) (node (node (node (lf 92919001325703) (lf 10201096216) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 1053962173398220994) (lf 2056419)) (node (node (lf 29138736029701) (lf 126455112319016) (lf 29138736029701) (lf 29138736029701)) (lf 33538661834773) (lf 119311307415701) (lf 3326211)) (node (node (lf 102815008776339) (lf 138551887888456) (lf 102815008776339) (lf 102815008776339)) (lf 106115557073053) (lf 16980353229) (lf 3424565)) (node (lf 12148121765) (lf 112713432342661) (lf 16712016103) (lf 3277151)))) (node (node (node (node (lf 106662426886276) (lf 3252619) (lf 106662426886276) (lf 106662426886276)) (lf 127005875298439) (lf 113812943986823) (lf 876643)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 6375989319) (lf 2056315)) (node (node (lf 117110136348821) (lf 12214362166) (lf 117110136348821) (lf 117110136348821)) (lf 1107989974220161190) (lf 14564384969) (lf 3375385)) (node (node (lf 990878240020267148) (lf 16644923512) (lf 990878240020267148) (lf 990878240020267148)) (lf 34638307647519) (lf 14967087321) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 12101532526851584983048) (lf 15906480301)) (node (node (lf 113811198828687) (lf 117658348077086) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783081) (lf 1712209) (lf 8389369917)) (node (node (lf 3691241479) (lf 126456722931776) (lf 3691241479) (lf 3691241479)) (lf 16845889723) (lf 9150562459341049888920) (lf 3227941)) (node (lf 18144022470681) (lf 1581121) (lf 129757943185604) (lf 3539273))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 876623) (lf 1071986469257216176)) (node (node (lf 417811) (lf 1925155) (lf 417811) (lf 417811)) (lf 3691421747) (lf 14295916691) (lf 8523849793)) (node (node (lf 14496768136) (lf 16643981379) (lf 14496768136) (lf 14496768136)) (lf 68723570810909) (lf 51133398294557) (lf 3195179)) (node (lf 417827) (lf 811075) (lf 9076870068535266394310) (lf 3359063))) (node (node (node (lf 92918464454789) (lf 117657945423896) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 6241755205) (lf 1859763)) (node (node (lf 46732801187861) (lf 138549740404776) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136125460) (lf 990909030104334484) (lf 3383707)) (node (node (lf 981886983952629915) (lf 15772319828) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905971885) (lf 139103053652125) (lf 3359031)) (node (lf 30239724216359) (lf 14295867589) (lf 15638257865) (lf 3162467)))) (node (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 127008023109831) (lf 1925347)) (node (node (lf 774704907479523460) (lf 136349911810076) (lf 774704907479523460) (lf 774704907479523460)) (lf 11745419407) (lf 6375989263) (lf 8523833435)) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1107989974220161190) (lf 119311441666201) (lf 3522841)) (node (node (lf 6375612447) (lf 1925246) (lf 6375612447) (lf 6375612447)) (lf 96111964126363120197550110) (lf 122060556402896) (lf 3227973))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (lf 1044928033423917192) (lf 119311039013061) (lf 13503584176538450182222)) (node (node (lf 44533509529617) (lf 136350046027806) (lf 44533509529617) (lf 44533509529617)) (lf 11879702673) (lf 14027448521) (lf 139105000063196)) (node (node (lf 10256632915856673882118) (lf 138551351017536) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 1548349) (lf 6241869851) (lf 3162407)) (node (lf 35736342749209) (lf 4362477601) (lf 129757942939812) (lf 3260747))) (node (node (node (lf 40134925950981) (lf 9664708624) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 1679555) (lf 1007715)) (node (node (lf 945853788618653843) (lf 98967321215016) (lf 945853788618653843) (lf 945853788618653843)) (lf 3691405331) (lf 1744981) (lf 3162371)) (node (node (lf 50029859676187) (lf 1032259) (lf 50029859676187) (lf 50029859676187)) (lf 106115557187741) (lf 12839492372788972978204) (lf 3326251)) (node (lf 29139809902597) (lf 1859779) (lf 9076870068535266164902) (lf 3539287))) (node (node (node (lf 110511187435657) (lf 136349643374616) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 14832771277) (lf 16712130775)) (node (node (lf 117108257235091) (lf 12080144436) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 188022797295686) (lf 3244301)) (node (node (lf 51129237069845) (lf 126458199326806) (lf 51129237069845) (lf 51129237069845)) (lf 9298023808194401632412) (lf 52232909938719) (lf 3359035)) (node (lf 56627600613383) (lf 7822338331541218279556) (lf 1908937) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc72352c6190d49 0xc2218ac3150cda 0x7b608981ed06ea 0xbda18ec2e30631) (w 0x26a616b89a781e6 0x1f5a4d5c36b0605 0x26be3d789ad9076 0x20c23bbc83b0eed)) (q (w 0x7dc18948319066 0x1d640f082510732 0x1b9437086e70e66 0x17624d8c0090dbe) (w 0x1afa4d9c66d0cee 0x26de35389b58c4e 0x65c0cd833102f5 0x20e641d88389373))) (q (q (w 0x1416282866b0a15 0x13d2285c58d0826 0xbda4ddc11907e6 0xba40bc49bd81d6) (w 0x20343a249bf85d6 0x270631389108e8b 0x9724e1c6670d7d 0x25b21d3c3a7075a)) (q (w 0x21ca1d6c5330a62 0x27161d6887f0a5e 0x13ca392c8330e49 0x20ec3e549c78222) (w 0x20cc3c947d78fae 0x272630489708f27 0x139a4e5c4cd0b39 0x19923ebc4ff0fae)))) (q (q (q (w 0x1a5237bc6f71026 0x20743b7460f8c1e 0x200c40887da8edf 0x27363bb876a9027) (w 0x20cc3e649cf8626 0x238c302893c93a3 0x21cc301887e93a7 0x275e30385b693ab)) (q (w 0x1db24ecc4190bb9 0x5923c9c3c10f26 0xc62195c5430656 0x1db417c45438d0e) (w 0x106428446f38de6 0x1f3e40e87ce93b7 0x13a60c884e90e4e 0x13c2393c58f0a0d))) (q (q (w 0x14c449843eb87d6 0x27762988970903b 0x4fa4efc41b0a09 0x1ddc3c849e18e1e) (w 0x182630486948f23 0xc4a4f1c2c104b9 0xf3a147c28f0516 0x13342d349e5859e)) (q (w 0x27a616b82f893cf 0x25e24f5c67f1311 0x1b1a4f6c90f0222 0x1bb438a49ef8c4e) (w 0x244c088897c8ddb 0x1d743f887c08e2b 0x1a424f8c25108b6 0x83418d49f38cfe))))) (q (q (q (q (w 0x27de340869093eb 0x1b0a4fcc2e70605 0x1bc43af49fb86da 0x273c4f4475f84a2) (w 0x1db4419881a939f 0x273e16b89ce93fb 0x1b0a4ffc20d0629 0x1aa412e4a0186f2)) (q (w 0x1c4640b87109407 0x112a502c57509e5 0x972503c44908fa 0x20cc3b64a0984de) (w 0x25664ac80169417 0x15dc506c62d0d8d 0x1f4c3fa8772941f 0x284e27382f91423))) (q (q (w 0xde41814a1585ae 0x1f4e3fa87d2942f 0x28660f482cf0485 0x286e27389d11035) (w 0x141250ec58913bd 0x20ec3ff4a1f8b1e 0x288631386528fff 0x288e33586790635)) (q (w 0x1952512c56f0b39 0x1d741284a278c4e 0x28062b98a008ebb 0x11ba514c4ab0c95) (w 0x169c25485450906 0x15cc4304a2b8b4a 0x28be16783cc945b 0x28c631782c50cb9)))) (q (q (q (w 0xc6a458c8b1002d 0xb8c50b4a338d0e 0x28d61b983ce942f 0x13d23b7c76f1069) (w 0x1fc0a84a3787e2 0x28e61c6831280ff 0x28ee3b688330e99 0x19ea51ec3f10b75)) (q (w 0x1944214a3f8d56 0x290e40b86e49483 0x972522c0090eb2 0x1ef2523c36506ee) (w 0x290e22d80091486 0x1ec2524c2d705e9 0x16da3e6c7cd1066 0xcfc1814a4b8c66))) (q (q (w 0x293e16b8312949b 0x29461b3837b04b9 0x37a377c6f10ddd 0x9d412e46f185ce) (w 0xc741828303075e 0xba433d4a5385c6 0x1f763fa87dc94ab 0x295e370879d07cd)) (q (w 0x27e252cc45b0f72 0xba412e49f98202 0x29761c68a4e94b7 0x16ea52fc21514a1) (w 0x19f43474a6183b6 0xf22532c5d314c7 0x18a42db4a67874a 0x1ed63fa87b494d3)))))) (q (q (q (q (q (w 0xe9a38fc6f50e3d 0x29ae1e783cd06de 0x20d2536c0ed1111 0x1b9400447cf8f9e) (w 0xa541e346e58dce 0x5a40d746e7853a 0x28fe26c8a3e906b 0x296e10a8a5b0631)) (q (w 0x1d4a537c2e30601 0x29c611687538dea 0x9723bec6f50ef9 0x3cc4f44a738416) (w 0x1bd637a877494eb 0x29ba3baca4504a1 0x1d641284a4583de 0x29de33183128eb3))) (q (q (w 0x116a53cc067086d 0xd7412e47bd8f7a 0xdd41b1825c94f7 0x29fe31385b894fb) (w 0x1db63b688330e31 0xc0a540c0ed1125 0x3cc17c4a8384ea 0x1ece40887b2950b)) (q (w 0x139a536c0f314d9 0x18d42dc4a878f9a 0x2a2e4e887189513 0x1b8637086df0011) (w 0x1b7a3a7c8110e9d 0x139236fc00914ae 0x75c5424a579516 0xf842714a8b83a6)))) (q (q (q (w 0x2a3e174833c951b 0x16ea548c1291155 0x3bc0a54a9387fa 0x2a5e04b80ca952b) (w 0x2a660c687250e31 0x13e2165c2cb0195 0xfc42264a9b87fa 0x2a7e1f884f0953b)) (q (w 0x2a86081816701bd 0x141a551c0e102a5 0xce433d4aa589a6 0x15c0a7433b8676) (w 0x2aa614f80b8954f 0x29ea555c08302b1 0x9d41bf4a7b86d2 0x2abe0f88304955b))) (q (q (w 0x8b2558c52f0d29 0x14bc3044ab380ce 0x172432f86d2956b 0x2ae62fe868e956f) (w 0xaec53d4abb8d02 0x222a55ec3cd0792 0x15742724abf81da 0xc02561c0ed1583)) (q (w 0x199c33686c10b62 0x27ca2d8c6950d22 0x9bc18049f38a32 0x2b1613986c10ce6) (w 0xf32563c1ef074d 0x57c4f84ac9857a 0x1494348415f82ba 0x19f42fa868e9597))))) (q (q (q (q (w 0x94c12a83b2959b 0xf3413883c8959f 0x1f363e6843a95a3 0x2b4e26c85890a05) (w 0x197256ac4db0a11 0x268a2e8c6590ba2 0x1844294ad78b0a 0x266c53d485380ce)) (q (w 0xdbc12e4ad986da 0xb241e7435f86be 0x2b6e029831a86df 0x2b7631d863d13e1) (w 0x10da56fc4cd0899 0x16b42ec49af935e 0x2b8e025815695c3 0x14cc572c5fd0d29))) (q (q (w 0xf3c1d4835e95cf 0xd7c5334ae9879a 0x2ba416482bd04ba 0x2ba615e8a7a94cf) (w 0x169a1b7c36906dd 0x1ae2575c56f098a 0xb241d347cf8f9e 0x200a576c3c9079e)) (q (w 0x13042d248039022 0x2bbe2c785a49023 0x2bc6260858d0b49 0x1624579c5650b41) (w 0x2bde2d984f495eb 0x169a57ccae710f1 0x16144604afb896e 0x1a5257ec987134a)))) (q (q (q (w 0xac0a94aff8bde 0xcbc5564b0182ae 0xf32556c3050606 0xb1c1d34b03852a) (w 0xc0a582c3c9079e 0x154c07086c30ce6 0x972583c4e309ce 0xf3c1d283a90592)) (q (w 0x1b544404b098792 0x2c361d2825c9617 0xc72587c50f1549 0x2c2c4414b118d0a) (w 0x17ac2f389669627 0x2c5e31386c0962b 0x25ea58cc51b02ad 0x17b432a4b1b8daa))) (q (q (w 0x24a436a892a963b 0x282614b8a08963f 0xc0c18482e5079e 0x424560889e9643) (w 0x1342ee4b2381c2 0x2c9e05981b2964b 0x13d2594c57b0365 0x19dc1804b2b8222)) (q (w 0x2cbe33b8304965b 0x169a598c29b0799 0x1bbc0044b338902 0x2cd62c485048ddf) (w 0xaf41e682a50cb1 0x17b434185dc966f 0x19421d4b398b5a 0xf341d48a7a9677))))))) (q (q (q (q (q (q (w 0x1b544cd4b3d879e 0x6ca5a0c99f167f 0xcbc1d94b43815a 0x2d1e36b893c968b) (w 0x2d2626685ff0cb9 0xc6a5a5c6d71345 0x2d36171831d053a 0x2d3e33386a904ba)) (q (w 0x2d1618e8b4d1689 0xc125a8c6d5127d 0x2a1c21b4a839506 0x2d560868aae96a7) (w 0x6ca3ccc79b0f31 0x2d5e1d88315053e 0x2d125acc2950629 0xb8c1818b4d14a6))) (q (q (w 0x2d6e5a389a2968b 0x112a5aec407086d 0xf325afc4cd0bee 0x2c08e4b61874e) (w 0x14cc4fb411d8022 0x2d962b584f296c7 0x9745b3c3a91591 0x240a5b4c37106c2)) (q (w 0x1b544894b6b8a62 0xdc41b0825c96db 0x2dc636a891096df 0xe025b9c0f71581) (w 0x175a5bac25304b2 0xaf45b74b778b5a 0x56401784f496f3 0x13fa5bdc66b021e)))) (q (q (q (w 0xeac18a4b7d880e 0x1cae3cd872a96ff 0x24a25afc41d16bd 0x2c225c0c8c10276) (w 0x16f2574cb3d15d2 0x2e0e35f8b3d8cde 0x2c84339861b0d81 0x2c861b683c90606)) (q (w 0x2e1645c813b1241 0x1ab2554c04f1551 0x187432546ad8c42 0x10a61ed84288c97) (w 0x1092213c3db084d 0xf7426e442587b6 0xffe1ec83fe89bb 0x28a2285c5170a15))) (q (q (w 0x1a0418e4a298c3a 0x2e26340868e970f 0x18924d5c1091355 0x75410146258c26) (w 0x8160ea82048407 0xfa2170c1d705c1 0xf4c1f343e987a6 0x10461ea841087cf)) (q (w 0x190a207c3d5081d 0x185431f46438c2a 0x190630a86408c7f 0x7822d5c6170b55) (w 0x74c0f141e183a6 0x2b161bb8ac483c7 0x296a515c3d91455 0x185456e4a5b8d0a))))) (q (q (q (q (w 0x294e5a68a5295bb 0x224d8c1d31361 0x1b8c00446eb8dd6 0x2637480088dc7) (w 0x942374c75504a1 0x1d6c12847558eae 0x1d5e3b0826c84a3 0xa4a136c76304d9)) (q (w 0x1d9c17042938eca 0xb863b482e08eb7 0x116a196c77f0659 0x1eec22d47618f72) (w 0x1d963df845a8ec7 0x116a3b3c7c108b5 0x1fe42d5445b8f86 0x1dfe3fe85aa8ed3))) (q (q (w 0x16aa3dcc7fb0b55 0x205433245ab8fee 0x1eee41586a48ccb 0x1a923dfc82f0d49) (w 0x209435247c1905a 0xcb641d832c8d4b 0x19923abc8330ead 0x1fd438e46659066)) (q (w 0x1ca63cd87288e3b 0x9b2383c79b0e0d 0x1e6c149426d8f36 0x1e2641387888527) (w 0x1e9a39fc8270e7d 0x209c374479b904e 0x1d8641387608dd3 0x1a922d5c8270b55)))) (q (q (q (w 0x20a439a46a5904e 0x1e9e41487e28e6b 0x1d52371c8290dc5 0x20a43b147559052) (w 0x1cde40b87368ec7 0x1e7a3a1c8170e85 0x205c3d4479f902e 0x1da640b87688f53)) (q (w 0x1e8239cc80d0e71 0x203400447a1901a 0x94640682508013 0x1c323b2c80d0ec9) (w 0x1fc43d1470d8fe2 0x1eae3f887aa8f47 0x1baa3e1c7f10fd1 0x1fc43b346eb8fe2))) (q (q (w 0x1c163c787048ecf 0x1d2239ec78f0e79 0x1e3c37d47498f1e 0x119623280168df7) (w 0x5a1eec3dd002d 0x233400b43d987b2 0x1f8e4aa80168f1f 0x5a1e8c3d1002d)) (q (w 0xf7c00b43db87b6 0x117e22f801687bf 0x5a235c46b002d 0x251400b47e991ce) (w 0x1fd64a480168fe3 0x5a3fbc92f002d 0x258400b47f992ba 0x1ff64a680168ff7)))))) (q (q (q (q (q (w 0x5a406c919002d 0x21c400b481592a2 0x20964808016902f 0x5a413c851002d) (w 0x5423740179122 0x3e007846e802b 0x1dfa009c01308dd 0x7643dc446f83b2)) (q (w 0x16ae0ec85aa8eff 0xc523b4c1d90ed1 0x1c45af47b994b6 0xb6c16c87749053) (w 0x20ae17e82f703be 0x1334416c5ff1539 0x4c00a8958905f 0x1132419c997001e))) (q (q (w 0x20ee2ff84cd07ea 0x83c428c6850bb9 0x1aa4162837c90e3 0x189c36386bf0cba) (w 0x27f417b48918c02 0x239e50d868a919b 0x2406266860d0895 0xe2e1c8838b1255)) (q (w 0x246636d86d91349 0x2c32497c4c10b39 0xf3c1e482bb058e 0x25261d483cc928b) (w 0x139a4a6c0370601 0x9cc501495193a2 0x1a424aac6c70d86 0x1dd2289c67f0a26)))) (q (q (q (w 0x9720ffc1f903fe 0x1b92163c2c70576 0x19c4284495d8242 0x7540e9822892c3) (w 0x212c49282c69407 0x50c00487129437 0xb8c1d583188287 0x2a763a7881e94b7)) (q (w 0x13aa586c2050451 0xeac4614b5f804e 0x27442724b8b9256 0x76c02b822e971b) (w 0x2e4635486c2971f 0x1fda5c9c1fd0b99 0x2e560078013002a 0x267c00780130ff5))) (q (q (w 0x2e662a984e4972f 0x25725cdc3ab0789 0xf4c271495d8256 0x2e7e1d383ca973b) (w 0x8aa210c4210025 0x1d843e24ba183b6 0xb741ca83128f8b 0x2e9617183029747)) (q (w 0x2e9e30e82a1148d 0x8aa5d4c6630b99 0x17325d5c1d503a6 0xdb41834bad808a) (w 0x16c078814a975f 0xdb41b588a09763 0x2e921e3c3c71767 0x10c5d64bb586da))))) (q (q (q (q (w 0x2ede38f8822975b 0xc1c5dcc6730d85 0x19c21c4bbb86da 0x2efe01d83d8977b) (w 0x8aa5e0c0670295 0x1a1c18e4bc38046 0x46608c87f8978b 0x2e525e3c7b51041)) (q (w 0xb4c42f4b959276 0x1a2c401881e9793 0x2f3600a83da9797 0x2f3e15682b10eb9) (w 0x2f4632382150bb1 0x5400780130ff9 0x1a1c2834bd39306 0xdac08b8ba497ab))) (q (q (w 0x2f660fe822a97af 0xf2a5edc6a71065 0xa8412e4bdd85a6 0x19bc35485dd0bae) (w 0x2f7e36386c30c5e 0x1b025f0ca0f1065 0x191c2ef4be38d52 0x291c31786c097cb)) (q (w 0x4c5df4be784ba 0x267c00a8b9697d3 0xb2415e825c972f 0x104c20d8bcc97d7) (w 0x112c0178442979b 0x2fbe08284f497db 0xf724a6c94d0605 0x1c7c4034bf189b6)))) (q (q (q (w 0xafc05680ca97e7 0x45c53e830297eb 0x2fe609388b697ef 0x20225fdcb9d128d) (w 0x80418948098f46 0x25743ac4bfd8712 0x2a404887f692bb 0x17625ffc0cd019e)) (q (w 0x1a42532c5d714ca 0x4fa290c67f0a42 0x1822600c0090e26 0xa405145298a52) (w 0x1692601c0cb019a 0x2e2602c591097a 0x162c0d781ad0546 0x12a42144c0788ce))) (q (q (w 0x3f403887e89813 0x562605c15302ae 0x2ba2606c07b021a 0x440434c0f91e6) (w 0x54c0ab8c11823e 0x2da45844c139602 0x3056299869496d3 0x109a60bc6d511ed)) (q (w 0x141c284858d009a 0x1c9e28d87269833 0x1324009800f010d 0x12c5924c1b89a2) (w 0x3076314865c964b 0x1a4a109c2130629 0x288c28445f58bea 0x307e03883dc9447)))))))) (q (q (q (q (q (q (q (w 0x141c610c4a9084d 0x17944774c238a12 0x2cbc2dd48ef91d2 0xa7c342821a984b) (w 0x30a633485ba984f 0x16e2615c0b90365 0x13da616c62b03de 0x19cc33c86c50b6a)) (q (w 0x2a9a2dac3090606 0x139c21d86c581c2 0x30c62d685b8985f 0x13e2080c1010fd1) (w 0x16b45324c3387e2 0x1bba61ac67d0bde 0x30de22d8123025a 0x30e631389c31571))) (q (q (w 0x1a4a61dc4d309e1 0x2a7a28ec6030a3a 0x149457246938a46 0x29bc1d28a08953f) (w 0x30fe2b586c6987b 0x2912620c4cd0cb9 0x44c080437586ea 0x163425e859c8203)) (q (w 0x310e26685a48b3b 0x14ec2724c458a2e 0x7540eb8312988f 0x10cc031884e9893) (w 0xf4c1ea84b709a2 0xf2419a8a089897 0x1ddc40c4c4d879e 0x13c401c84f2989f)))) (q (q (q (w 0x151c2a585a098a3 0x2efa62ac51918a7 0x315e184830305ce 0x31662d184b70865) (w 0x252a62dc5e30d1d 0x14bc4e54c5d825e 0x3174299886e98bf 0x314e629891718aa)) (q (w 0x2e7262ac12f10dd 0x284417b4c618aba 0x13fc364895e98c7 0xf5c1ea89ad0dee) (w 0x3196070814e8d93 0x1f2c21986c509cd 0x168c25b86c90f5e 0x14c44a589471286))) (q (q (w 0xb5c2d0851b0a4e 0x152c2a383d307aa 0x286447246c5922e 0x10cc2f185eb00ae) (w 0x10ce1e983d50862 0x5ac4ad8c61111d 0x4ec07088af1642 0x10cc3d889d109ce)) (q (w 0x14c44a589471286 0x168425b851b0a4e 0x151c2a583d30b46 0x1b2629389c68867) (w 0x255c362843311fd 0x257a219c91718a6 0x271e4ad86c58daa 0x153c36289fb12b5))))) (q (q (q (q (w 0x20643454a198a8e 0x314c362895698c3 0x26a419f86c28d8b 0x3cc27387d50dea) (w 0xe408d4c6787a6 0x153427984f101b2 0x143c62e4c698a8e 0x1b0c1b98c6918d7)) (q (w 0x1b144ad8c67128e 0x286447f85470a9e 0x255c48b843310de 0x153c4da443398a6) (w 0x28664ad86c58a8e 0x250a633c4d10b45 0x1b6c50c4c69899a 0x314c4ab8433125a))) (q (q (w 0x286620a85d68867 0xc22629c0b70365 0x1b644af4c6d83d2 0xf42638c92d18df) (w 0x1304639c015001e 0x169425381b298eb 0x31e658b895a98ef 0xbda626cc4d0611)) (q (w 0xdac0bc4c7b81ee 0x17ac21b4c7d8662 0x142263fc3d307aa 0x9e40f94c818d06) (w 0x32161b986c69907 0x15c62c4c878c4e 0x252c27f857b029e 0x20644d683d307aa)))) (q (q (q (w 0x31664a188210f6a 0x3162644c2cf1469 0x139c07085310a36 0x206c4e883d3128e) (w 0x1a0c4ed4c598a4e 0xf5c1ea8b9293b7 0x31d62648c749917 0xb941738a0102f1)) (q (w 0xdb421983070ce6 0xe9c2c88c52991b 0x1aa40bb801504ba 0x1b1c36085730ade) (w 0x7bc1e8862712a6 0x10cc1b68c8d03e2 0xce44a64c53938e 0xf4463e811302f2))) (q (q (w 0x44e2198c5301b2 0x251c37b87cb1739 0x1b0461f85530d2e 0xce631383d713de) (w 0xdc45f58b6102ed 0x256c19c833106e6 0xb5c4a9895f0daa 0x10cc08988ff122e)) (q (w 0xce66258c688227 0x169a089c11318e1 0x1a5c37b44338992 0xa40a84b9d87ae) (w 0x3172014c1070336 0x19cc50041078a32 0x314e26185a49897 0x1422634c6050d29)))))) (q (q (q (q (q (w 0x54a63ec5070952 0x14cc62a4c8d8a66 0x1bdc3b582f698ab 0x28362b78a0c991f) (w 0x3246279848309e9 0x31d2649c52d0d21 0x1ecc21b4c7592a6 0x325e1c183cc992b)) (q (w 0x32660898ae712ad 0x19c40287b5086d 0x182c4a788e51916 0x250c083869515fe) (w 0x21bc1e983d5156a 0x245c08989571932 0x1a3433f894a900b 0x20142f18107025e))) (q (q (w 0x21bc0898957122e 0x19fc34741079932 0xf4c07984e68227 0x252c62a8ae4900b) (w 0x2fea62ac91713e6 0xb5c17b4c998aa6 0x327603782409937 0x254c1d38b2704b9)) (q (w 0x1aa42a78178964f 0x328625f844c993f 0x53a651c5eb0d15 0x274464c4ca580de) (w 0xcc436281789933 0x442b58c9f0d86 0x2d40d946c5820e 0x329e0bc8013066a)))) (q (q (q (w 0x22bc4da85470ade 0xf543eb857b0276 0x4464f83d312a6 0x23fc1b68c4c915f) (w 0x254c45780e101ee 0x1b144a38c71111e 0x245c62a8957020e 0x315463789568d8b)) (q (w 0x22bc643892c915f 0x321a362c6c50ae6 0x19c436148af8ae6 0x14342408420990f) (w 0x153c0bd858f0b46 0x4433386710d52 0x15cc1b986c70d86 0x163c0ba417b92a6))) (q (q (w 0xcc436144218a96 0x32a664f81790a97 0x5c459383710d85 0x2c9c2a58172964f) (w 0x442108c9f1952 0x15bc653817482e7 0x5ec21081730a8e 0x252c638801112a6)) (q (w 0x41c62a89570d8a 0x199c3388506820f 0x5d62b985a082e7 0x19920bdcb330d8d) (w 0x2f1c63f442185ae 0x11122a5c5eb0d16 0x271a362c4c507da 0x41e62a8957020e))))) (q (q (q (q (w 0x662593c4cd0b45 0x145c62e4b3386d6 0x2ccc4474bc7922e 0x154c07080ed11fe) (w 0xf4c5fd84e7100a 0xb3c32e4805928e 0x178c2f588e50c4e 0x1ecc40d83390d16)) (q (w 0xce64a187d113a2 0x41c19c8c6b1009 0x31bc4968bc7122e 0xdb44f74339938e) (w 0x206c64c8c58900b 0x2cce1b689e4925b 0xf3c1e682a516dd 0x239431382cf0caa))) (q (q (w 0x254c34585e30bd6 0x149c49685311286 0xce44378c71138e 0x152e032854a8673) (w 0x1324260801318e9 0x189c35f85a70d4e 0x444619486f92a6 0xce443789c6925b)) (q (w 0x142c50e801290df 0x2f1e5e58c8a943b 0x256a5e5c4d709e5 0x30ce3548bfb8daa) (w 0x29ec6198b1717f5 0x257c4a98beb057a 0x12bc0098c7297f7 0x254c32e865b0912)))) (q (q (q (w 0x2f1c4724c338a8a 0x178c2f68601129e 0x16645fd8c32929f 0x2f1e48b886f129e) (w 0xae411d829d0799 0x7a44f28a7b17f7 0x250c427854b11ca 0x2f1c2d284cd09a2)) (q (w 0x245c4a7833912a6 0x152e3138be28673 0x20ea19cc33918e1 0x1b1450e483b80f6) (w 0x542362c0710836 0x135c51b484f81c2 0x253e2d685ba9287 0x31e250ec5910b3d))) (q (q (w 0xbdc34b833f0d66 0x1f543e586f50dee 0xf5c1e980e109ce 0x2f1e4a388ff05ae) (w 0x3dc44785730331 0x1f2c5ce8b169867 0x41c1e98c3309ce 0x2f1c4a388ff05ae)) (q (w 0x139a083c9170672 0x2f1e1e98b9d98c6 0x3dc447837318e1 0xb5c083833f178e) (w 0x251c19c88ff122e 0x15ac4e34107938e 0x110a083c10710de 0xfc42214339882a))))))) (q (q (q (q (q (q (w 0x13c433886be90df 0x23fe23e8481111f 0x255a48bc6050d19 0x2a22083c10718aa) (w 0x19fc28e494784de 0x2f1e1c181ae8a3b 0x54a619c4db13b5 0xde44f74c558212)) (q (w 0x317619f8b1698b3 0x104c25f85ff10dd 0x31ae324865490df 0xdac637c10918d9) (w 0x31d6084819898e7 0x30ea496c52b1259 0x7d41164c3b87e2 0x31fe26c850698f3))) (q (q (w 0x16da645c56909e1 0x320e33a85bb1906 0x41c4a98b69138d 0x3fc4a149c798e2) (w 0x31c603881569287 0x1a2a64cc05702ad 0x329e4e88c9f9036 0x41a654c687063d)) (q (w 0x271e4e389571576 0x13c2655c6790631 0x83c18d4cad8ad6 0x32c60888304995f) (w 0x1a1c025804d1445 0x2a963438aa49447 0xc12659c2e30609 0x55a65ac1e901fa)))) (q (q (q (w 0x32e62988cb78106 0x32ca65dc27703e5 0x2de432a4cbd83d2 0x1fd25bcc627162e) (w 0x25dc009800f002a 0x3f408687f4997f 0x141c2118bf09983 0x1dd25f8c6830a0a)) (q (w 0xc4c5fe838501a6 0x7a417283008eeb 0x278e15b89e297fb 0x294432382b90ca9) (w 0xae41204cc38d8e 0x1a1418b4cc58416 0x176c3418424998f 0x1a1452a4cc98bb2))) (q (q (w 0x332e01d81f294ab 0x16e4666c5b704ea 0x33461bc888c999f 0xbfc1218295047d) (w 0xa341014cd3948e 0x21c266ac5c90b9a 0x3e43774cd78b5a 0x5440b4cd981d2)) (q (w 0x336e43e800f0026 0x4a66ec33502f1 0x97266fc4bd098a 0x1afc13e8ce1865e) (w 0x2aa418a4ce38d86 0xdc015823899cb 0x337666e81ac99cf 0xb5c16d80271801))))) (q (q (q (q (w 0x300627082f705fa 0x1b0266bc5f319ad 0xfaa674c66f06e6 0x4f437543eb8ad2) (w 0x124c2074ceb8eba 0x14cc097886499db 0x33c6302868e99df 0x1732301c603119d)) (q (w 0x33ce0ec81d5080e 0x2cae65885b31655 0x2ba2658c6d511b1 0x235c5b44cf591ae) (w 0x33e636c88dc99ef 0x232c55d8cfb91b2 0x4343c74cf599ea 0x2edc0a54cfd81fa))) (q (q (w 0x2b8610a8ae0976f 0x139267fc4d10199 0x288c0ab4d01994e 0x97419b8b169447) (w 0xf3c1e48ac5052e 0x2362681c8d706da 0x189c6184d058a42 0x178c2f288d503d2)) (q (w 0x342667c88ca9a0f 0x28e446e4d039a06 0x3182685c1d703aa 0x342e6858d0d8eee) (w 0x180a682cd031a09 0x232a301c5e319e6 0x1df42d8836d1472 0x237446a8603100e)))) (q (q (q (w 0x75434886950cfa 0x232468288d303ae 0x15c5d5460399ea 0x1a2c41181570ea6) (w 0x178c3008d05918a 0x2362687c60311b2 0x54a682c6031a0a 0x34140ab806f19fa)) (q (w 0xf3c5fe89e29a0b 0x334a688c8cb06da 0x233c5978b2d0106 0x235c3138d070b72) (w 0x343c30188d903d2 0x291c62b4b2f9a0a 0x194c67e85b70c8e 0x13342d688290c4e))) (q (q (w 0x17ac2f388cf11aa 0x343c6828b2f118a 0x180e30188d911ae 0x2cbe00980150f1d) (w 0x2a467f4c57801e 0xaac0a7884719fa 0x2eac501805700ca 0x4ec41188a50ea6)) (q (w 0x33d446485eb0d16 0x341c6858d10908f 0x232446b8847118a 0x233c29988d919ea) (w 0x180c28d88d30a62 0x211e09788d28c07 0x234a669c627187d 0x33be4f9869519de)))))) (q (q (q (q (q (w 0x232267ec667162d 0x211a677ccf519de 0x219467a88c913e6 0x180e68188d90c06) (w 0x2c5a423c1ef1511 0x12141ff4cff86da 0x341636b88dc9a07 0x280c1c182ab0799)) (q (w 0x201c3be87531892 0x178c3058cf3118a 0x2b3446788d519de 0x234c67a88c9156a) (w 0x3414465480793e6 0x201e30188db100e 0x236c624c6d511b9 0x180e40388d90c06))) (q (q (w 0x2f92403c4af0025 0x312446c4be58416 0x176c2508cc899df 0x33d60e1814a9993) (w 0x1b12682c2ab0789 0x12ac21246c58a3e 0x1a045654d078bb2 0x21c668388709a17)) (q (w 0x1992683c5250d29 0xbd2687c1d903ae 0x231c0e981d70d66 0x343e5058d0f0c06) (w 0x233c6798acd11a9 0x236468788010a52 0x2322294c8d11892 0x312446c812f1712)))) (q (q (q (w 0x1a52679c5290bc6 0x178c67988650a5a 0x234462488d90a52 0x31265738cee8a53) (w 0x3052677c2e9062d 0x1ac42724cf38c0a 0x1dac3b986f70fa6 0x312443280f31516)) (q (w 0x231c0ec81d70a52 0x26d446d45298c06 0x312627285530d2e 0x75c37b852901e6) (w 0x343e30188c703b2 0x1afc2db85531519 0x179c46a86270b5a 0x28d44424a8d8bc6))) (q (q (w 0xaac1dd80f71196 0x1bd450182f505f2 0x2a3434588230ea6 0x1a5c29488db03a6) (w 0x231c0ec81d70dee 0x317417a4a8d8c06 0x1a2c41186f518bb 0x14a446d81d303ae)) (q (w 0x279a688c603118e 0x34564678d138a62 0x179446a86271985 0x22142b98d13119e) (w 0x34442f18c4901ee 0x236c46b8a8d118a 0x75c37b86970a52 0x219430188c703b2))))) (q (q (q (q (w 0x3dc4424a8d9a1e 0x231c2a9857309ca 0x14c45554c498c06 0x2a3654688d89557) (w 0x278a687c5eb1a29 0x231451a83c9066a 0x235c62481991a1e 0x221467c80e11196)) (q (w 0x1a2c43280f7067e 0x206454582f905ea 0x74c0eb8a8d0ed6 0x180c463852911b6) (w 0x75c62e4a8d91b2 0x1a5c30188c703a6 0x1f543e586f50dee 0x236c0ec81d7151a))) (q (q (w 0x1a046784a8d8a52 0x31762b986c29893 0xbd407b833f110a 0x231c0e981d705f2) (w 0x2b9c5464cf98c06 0x2322687c12f10ca 0x2a365468d0f1576 0x17f45468d0711a1)) (q (w 0x1bce379874c9a0f 0xaac17a8a3b1405 0x75c1e483cd067e 0x280e30188c703a6) (w 0x23fc2c8858b18ad 0x149c2b585a70b42 0x234409d88a511ae 0x219429488db151a)))) (q (q (q (w 0x15ac6438b64914b 0x128c2d34a3b8a4e 0x121400984a38b42 0x19c4353878f195a) (w 0x30fc361810f01fe 0x149c46b833f1476 0x33dc6844a3b8ad6 0x341c46c852911b6)) (q (w 0x1992452c8a51192 0xec40d94a8d8d3e 0x1b6446c40ab8156 0x148c2d34c879a0e) (w 0x2da44644d07899a 0x14a446d88d7025e 0xcfc4f74529914a 0x321c29488ca914b))) (q (q (w 0x2b863428ae08a53 0x1392294c52911b9 0x44c4694c879422 0x2cba684c5fd0a52) (w 0x235c2b985890052 0x562597c52911a6 0x235c62b4d0f80f2 0xfd403d844898af)) (q (w 0x281c26c88069a23 0x1e3c59289db0a0a 0x10642eb8d111866 0x234c46b86830b5a) (w 0x5ec59748078a52 0x221428385730b1a 0x33e407b86670ce2 0x14a44698a3b11a2))))))))) (q (q (q (q (q (q (q (q (w 0x74c17a833f05f2 0x276e0eb8603118e 0x195432e84a50c95 0x17ac40388ce894b) (w 0x280a403cd0911b2 0x15c1154a038706 0x1dec0aa874f140f 0x280c4e78a4f01c2)) (q (w 0x180c46381d303aa 0x1dee67b88c9100e 0x2fc428484a90029 0x13cc64885670f1e) (w 0x2344037807909a6 0x273c07080f702aa 0xb3c51a8885192e 0x754341877b118a))) (q (q (w 0x180c46381d311ae 0x33dc464852911a6 0x2a8c64b89ce8ef7 0x231c0e981d5059e) (w 0x1e3e67b88c90c06 0x1ffc2e586cd11b9 0x75417c89cf0ed6 0x231c0ec81d303ae)) (q (w 0x1b342e548078c06 0x15c5d5874b0ffe 0x179c0ec81d502a2 0x38446e8d0911b2) (w 0x342446c85e7100e 0x1de450589da83b3 0x1e3c46281d9149e 0x33dc464877b11aa)))) (q (q (q (w 0x75630188c703aa 0x7544658d0919f5 0x75629488d30a36 0x315a0ecc03b07fd) (w 0x195432e864908fa 0x16dc01d81f30572 0x1a9c1bd8a510b72 0x189c4da89ef0cde)) (q (w 0x1dee2b9860311ae 0x1e3e31684c90cb9 0x196c317864904b9 0x1e3c62b84c10cba) (w 0x235c36c88cb17d6 0x1a9c3548d0911b2 0x234a462c9b5100f 0x2de2464c52915e2))) (q (q (w 0x233c2f288d50c8a 0x158c62b88c90a2e 0x1b6446588c50ade 0x234c46b88070d16) (w 0xbe4505881b0a52 0x21943bd888501d6 0x75c68488d903aa 0x23740e98603118e)) (q (w 0x1dee1558a3483ab 0x16920bdc56f02f5 0x158c62b480789a2 0x146c2d08af10ade) (w 0x2d92442c52911a6 0x38446884d30a1e 0x74c0eb82f91516 0x231c0e9c52911a6))))) (q (q (q (q (w 0x74c43241d78c06 0x74e30188c7110a 0x74c301ca0b193d 0x7542f18d0911b2) (w 0x236430181d683a7 0x7560ea85e31a12 0x10ca0ebc373141d 0x162462b88858ade)) (q (w 0x754432851b0b1a 0x14a446988db03a6 0x74c6848cb083a7 0xf5c3bf41d391ba) (w 0x14a61eb876883ab 0x16aa237c3d708dd 0x44466043d787ae 0x1da62888c3a8b57))) (q (q (w 0x30ca3bfc52b1285 0x148c41748658a3e 0x20a62988828905f 0x23fa462c67d14c9) (w 0x14c441d48c788fe 0x232634389f49077 0x31d2465c5f91989 0x144443748cf86d6)) (q (w 0x23462fc8be490df 0x16722b3c567136d 0x130460d459d8a2e 0x23562fc8cc291a7) (w 0x176e2ed86690bbd 0x234a2efc2e71969 0x1cc4ac48d3899a 0x15cc62c48d791ea)))) (q (q (q (w 0xde42ba85b491b3 0x545f44575822e 0x236e58a88ee8b6b 0x214e4298a4110e5) (w 0x138a466c8cd0d15 0x74c36f47cd8f9a 0x237650882fc8dbf 0x1b042a9833f09ca)) (q (w 0x15cc44648ef8d7e 0x250e24286c691ff 0x1a44335866d1655 0x4bc48a49cf8a5a) (w 0x21b42fe8b8913b7 0x280e566893693eb 0x17f44fa81131269 0x284624181d893eb))) (q (q (w 0x189c61c85b70b72 0x19a429685351477 0x17f44fa868f0d2a 0x168c266853693eb) (w 0x29dc2e54a418b42 0x29de144828714cb 0x1b1a545c4070b91 0x47a551c62f06ee)) (q (w 0x290a595c0110016 0x74c27f8123081a 0x1d8c3f685869487 0x2de64af899d165f) (w 0x2eae22d855509c5 0x74c370870901f5 0x13fc24a84388e13 0x9840f14be58806)))))) (q (q (q (q (q (w 0x306e15984ba97d3 0x562619c0fd02a5 0x82411c4c3b8a4e 0x31660f4823898af) (w 0x4c0078015104d 0x4f4384482790b2 0x168a63ac12f026a 0x32b264bc4c90ae2)) (q (w 0x9ec6704c9f8a1e 0x6b40cb81990546 0x13428242a3835e 0x1a0c20c8ad29963) (w 0x32d63d6840e95a7 0x74c2be858113e1 0x269e16c89a69983 0x330e26584c3001d))) (q (q (w 0x57a662c67509ed 0x74c56e415f83a6 0x20ae0e9882a95bb 0x1b820ffc1d303fd) (w 0x74c00446e183a6 0x1b8e0e986e28013 0x1b92377c1d30ddd 0x74c37546e583a6)) (q (w 0x1d760e9875c8dd7 0x1d623afc1d30ebd 0x74c374475983a6 0x1d560e987548dd3) (w 0x50a128c1d304a1 0x74c4f8414383a6 0x2f3e0e98bce93e3 0x30da4aec1d312b9)))) (q (q (q (w 0x74c3ba4c3783a6 0x30060e98c008eeb 0x33aa66cc1d319b1 0x2940d441d383a6) (w 0x33ae2f985d899c3 0x97267bc64b0cad 0x19cc354831b040e 0x9bc32b4cf98cce)) (q (w 0x1b8437c4cfb84f2 0x784375873a8df3 0x34465c4892a9a13 0x194a68ac67d1325) (w 0x116a68bc62d098e 0x180432a4d198dde 0x347626d8bd49a37 0x133468fc6270cb9))) (q (q (w 0x348e36a88811a43 0x1afa4a1c4831285 0x3ac44a4d258ce6 0x34a64668d2781e6) (w 0x66a695c51b0b4d 0x176a696c27f04fa 0x15340bc4a7394e6 0x19ac18c4d2f81ba)) (q (w 0x109c2824d318cf2 0x100c27f4d3397e2 0x33642374d358b02 0x278269bc4070812) (w 0x108c2ee49e18dc6 0x1c2269cc6830422 0xd3463d4d3b81a6 0x34fe1f18d189a7b))))) (q (q (q (q (w 0x2b0427180f501ce 0x32ba6a0c4090806 0x19dc19e4caf8d0a 0x187461a4d438cde) (w 0x35165c6881a986b 0x194a6a3c2cf11e5 0x352630d861d099a 0x352e30d86210d81)) (q (w 0x118c2db81d90b71 0x351a6a6c61f0c36 0x1342124d4f8bd6 0xf0e1e18d4a9aa3) (w 0x103a6a9c11102a5 0x1ef26aac7bd0f52 0x2a741164d578a52 0x34341894a9d8d16))) (q (q (w 0x293a686c2d703fa 0x179c6a34d5983fa 0xf0e1e18b409a8f 0x16dc21f85251a99) (w 0x10fe2fe86530d2a 0x186c30e83c3132e 0x187421f43c38c3e 0x10ea21fc61f0c36)) (q (w 0x19411787510f6a 0xb4c41382ab12d6 0xf84231846d08d2 0x187c2dc81db0b6e) (w 0x187430d8653096e 0x24923a8c8f31a92 0x8b40fa81fd062a 0x19434588230ea6)))) (q (q (q (w 0xaac3a885ff12d6 0xb4c41388f30786 0x351c231846d08d2 0x8b21e1c43f132e) (w 0x43c61d475183fa 0xf0e16783c29683 0x96c4cd8ad91a95 0x7d420085da84b7)) (q (w 0x30ee3778cb49337 0x25aa65ac03907fd 0x1a2c2f18d4f1a92 0x352e29986909a8f) (w 0x351c4cb85ef1189 0xf0c4c6861f0c3a 0x8b44cd8438918b 0x12dc4b58d4f00ca))) (q (q (w 0x23cc2f686531a92 0x265c16982cf104e 0x118c30e82ab186a 0x263430d846d08d2) (w 0x1ed441187530786 0x16da1e1c8c51042 0x54a231c5b91996 0x15e42d0446981fe)) (q (w 0x23162b685a288db 0x266e30d86210d7d 0xf0c49d86d9133d 0x327e2698c9e986b) (w 0x35326a3c6d9132d 0x30d44cb85250a5e 0x30d661a89970d2a 0x1a21d9c3b3063d))))))) (q (q (q (q (q (q (w 0x17f461a46f98df2 0x2ea65d48312986b 0x20646a4c77d0ffe 0x35360fe868b1046) (w 0x351a427c84f09c9 0x267c1e1893b186a 0x30d6033822e8787 0x8a26a7c6d91275)) (q (w 0x14c2844d5b83fe 0x190c3af880e9abb 0x186c30e86549abf 0x76c17e4d618786) (w 0x359607989509ac7 0x109a6b3cb0117e1 0x187458e405180a2 0x346a58ec3c30c36))) (q (q (w 0x35a61e1861b0c3a 0x7f411581db0b79 0x263430f8d6911e6 0x10ec1f088230ea6) (w 0x265c34588210f6a 0x216403184b7087e 0x25ac32a85e309a2 0x186c30e8659099a)) (q (w 0x1b5412d48f38786 0x35ae21f8997133e 0x13d46b6c03703e5 0x95c28784d30b7a) (w 0xbda12bc61f0c36 0xeac16d83cb067e 0x52c0de88bd0286 0x95c4bb80f307ca)))) (q (q (q (w 0x101c1f089831ad2 0x1ed421c843b0816 0x208c410871f0dea 0x24946b5890d0d16) (w 0x25ac42c806311e6 0x2c744c684cd09a2 0x195432c85e3096e 0xf0c4a9861b0c3a)) (q (w 0x10fc4cb887d1276 0x95e0ff85cc8287 0x2a82205c7c50975 0x351a30ec4d705d6) (w 0x50e0a1899f087e 0x2e6a3e2c0f311cd 0x7ec372485986d6 0x4b4377487d8eb2))) (q (q (w 0x15ac4cd48f38246 0x154c19f86c69277 0x32f24b5c4e505ee 0xeac1e6498d81c2) (w 0x265c12d8d4e9337 0x10fc4cb86d5087e 0x2a860ef89b084b7 0x20aa58ec0a10335)) (q (w 0xbc27c4d4783ba 0x10fc6a789969ad3 0x1bbc24c845a9a9f 0x9c23b85570da6) (w 0xbf427284ff0cc2 0x27444d6883905ee 0x254409c81330dea 0x1a2c411881b1032))))) (q (q (q (q (w 0x265c4a986110b0a 0x19ea308c0f7087e 0x54c08f84db05d6 0x260c28d86871602) (w 0x227419f88bd0c22 0x28d41e783830756 0xf0c30f8621079a 0x25dc0a1825b121a)) (q (w 0x15cc64241439276 0x1bd44e8896a8787 0x186c34588231036 0x3dc16b843f132e) (w 0x50c49283c3113a 0x243430d893b12ee 0x45454d414384b6 0x353c0a18b3e822b))) (q (q (w 0x1f320a1c43f132e 0x20c480425b896e 0x18462688658887f 0x35820a1c143133d) (w 0x172a0a1c1430bc6 0x19421c461b8cbe 0x188609e86e48c3f 0x8b23e6c02f07fd)) (q (w 0x11e2078041008e 0x26b427f80451a75 0x22764e3868b1032 0x138a45ec6df09c5) (w 0x1e9422d83e70a76 0x93c3ad86f69203 0xf9c5d5490d8c32 0x14f437b49258f4a)))) (q (q (q (w 0x1d943f3855e9277 0x311c3f5855e92a7 0x20644d684ff11e6 0x1394273847707a6) (w 0x111a4b5c81b13a2 0x11542af4977899a 0x1eb43f580471307 0x243630b890c808f)) (q (w 0xeac18a82ab18f1 0x24fc4608bb31736 0x16445ca49979252 0x33424cfca41141e) (w 0x2c444954a9b86da 0x2cfe4a08b8b1326 0x24fc460868514b5 0x81252dc9911252))) (q (q (w 0x2eae115822f050a 0x24aa642c4cf0b45 0x353e54d8cd1974a 0x25ac3f084970ec1) (w 0x139c23b8c470abe 0x25ae40d89d109ca 0x2cfa6b0c5811281 0x353a6b5c5810b06)) (q (w 0x2a6c1844d4f8afa 0x222c62583069adf 0x23da625cbb51536 0x14e44cf4d7193f6) (w 0x154c4a984fb0d12 0x267e44686af1272 0x1b63fb806d17fd 0x51426f840d133d)))))) (q (q (q (q (q (w 0x20644d684ff07aa 0x274427284e708ee 0x4a4456868b1036 0x78c12382e0933f) (w 0x14f45d586f717ff 0x100c61b87410e76 0x1b8c375846f00ce 0x48c09788f30dbe)) (q (w 0x26b427f83d5025a 0x7d42ee4d7388ee 0x9c498822b0be2 0x16b46b983e5003e) (w 0x13fc20089370d0a 0x4bc48a8939135a 0x35d454d899e9aeb 0x206c4e884e509ce))) (q (q (w 0x1a2c40c88230ea6 0x17fc68f499f85da 0x70c42684cf1a3f 0x1c7c5d88931133e) (w 0x7c013822f0556 0x1d4c6ba84070dbe 0x4b409182ed1046 0x13fc1ea84e508ee)) (q (w 0x27442738819135a 0x25045a8868b1036 0x35d646c88a2933f 0x9c5d883bf045d) (w 0x101c36f8d77803e 0x24346b94d7987aa 0x4b4091812f0012 0x35ce4d684ff07aa)))) (q (q (q (w 0x35ca6bcc4771af1 0x139c4cf8d791aee 0x1d4c38f82ed09ca 0x13fc40d89d11046) (w 0x48c3458819135a 0x154c4f7499f825a 0x6640b3806c9aef 0x3044268573099e)) (q (w 0x138c36f847308f6 0xaac49880a71aee 0x8bc0fc8407081a 0x76c0f8822b1756) (w 0x1c1c3a98d6f1536 0x1c0440d89d11046 0x13fc1ea86e30e82 0x22b43458819135a))) (q (q (w 0x1b544a0406d911a 0x8b412282049af3 0x35ee5d58be903c6 0x1b46bccd79127d) (w 0x9941d183c080db 0x2fa40f18247048a 0x35d436d89a48747 0x51c0a4806d0db2)) (q (w 0x267c07080ed01e2 0x4a40968123025e 0x267e1b683ce80db 0x13946bec36d1aed) (w 0x35fe345881b13a2 0x48c6b984070dbd 0x26b427f83d5025a 0xdac1e54d7388ee))))) (q (q (q (q (w 0x1b546c0c8a31716 0x23026c1c3b7132e 0x360a6c2c92916fe 0x7d41558d851582) (w 0x7c013822b045e 0x13942738d7f1ae6 0x2744411875305da 0x2064094812f1036)) (q (w 0x22bc4454d7f8d16 0x76c1844d83976a 0x361c682822e9b0f 0x361e4518b8b06d6) (w 0x5246c189970daa 0xedc6bf80e101da 0x1d4c097812900da 0x116a036c68b1046))) (q (q (w 0x1b7c4868bbd092a 0x4bc1e988f30012 0x1d826bfc4fd0246 0x1f841df89391ac2) (w 0xefc6bc86af0abe 0x24c4642884c9b07 0x15ec6c181c50386 0x8bc1f283d30aa6)) (q (w 0x2ec400f8753004e 0x311c09684771afe 0x206441087b509ce 0x1394411871f05da) (w 0x1b4345881b13a2 0x1fbc36a8586990b 0x216445d47ef8eca 0x16043f789231136)))) (q (q (q (w 0x7d44cf8d851b02 0x1d4c11782ab0456 0x361242cc68b1046 0x321442c8ac1133e) (w 0x8ac11781f50556 0x4a46bf801f004e 0x1d4c40c82ed025e 0x1b462388210f6a)) (q (w 0x11dc1e98823025a 0x206c4e884e509ce 0x1b6c4a048598d16 0x24042af8581190b) (w 0x1bbc076881b13a2 0x2448686e10fc2 0x4b407880e51032 0x10dc29d82ed025e))) (q (q (w 0x1a2c41087b509c2 0x2826c1c4fd0292 0x5a43fb825d0156 0x664019827702ce) (w 0x24fc1bc819b1ade 0x50c48a88ad111a 0x15642c386d90157 0x14ec6c1844f08e2)) (q (w 0x384036857b0aa6 0x1b8c3f6812901da 0x4b442c80f101ca 0xad425d4d6f825e) (w 0x2ef44a083a3045e 0x35fc36f84550afa 0x1f1c3c584fd0252 0x4b437186eb0e76)))))))) (q (q (q (q (q (q (q (w 0x24fa6c1c2ed025e 0x1b6444680ab0ae6 0x3842bd85870daa 0x4b437187ed0252) (w 0x113c2288471025e 0x20646b784e31b06 0x274441187530f32 0x1a2c41087b51036)) (q (w 0x39407880ed00da 0x2ae42c8149028e 0x14ec22d85811b0d 0x9a413286b8828f) (w 0x3604155822f03c6 0x15042be8d4f132e 0xbb40a384e31afe 0xedc094812d025e))) (q (q (w 0x8bc1d38d04828f 0x312c45581db03de 0xedc5d98997176a 0x1d4c2c386d50286) (w 0x1144227868b1046 0x1cec48680ab028e 0x1bac00486ef0fda 0x1d4c40c82ed0dc6)) (q (w 0x206c41889d11046 0x1b434588210f6a 0x39407880ed01c2 0x524094812d025e) (w 0x24e2036c9c710b2 0xde445140ab8db6 0x1a24520414793de 0x265e3e086f690b3)))) (q (q (q (w 0x216627d84df10b1 0x1bac3a0873b1af5 0xf8c61d4bb58dc6 0x8aa682c45b1897) (w 0x353e0fe875117d2 0x35be3758c3b0e76 0x25da6bfcd751349 0x12dc2cf49778bfe)) (q (w 0x2fa41164d818a6e 0xdac6684d838456 0x1b6447c4cd19146 0x1b7a6c4c06d1b0f) (w 0x6aa6c5c01f085e 0xa54027825d02d2 0x2e6c18a83750202 0x23844538ba50756))) (q (q (w 0x50c1b5812f0252 0x2b043338d708203 0x4041d58887063a 0x4bc09488e1114e) (w 0x13942a98d8911c6 0x1b4345881b13a2 0x361e6c388e29ae3 0x35c407688870202)) (q (w 0xa34116406d80da 0x24fc5288d768203 0x264a146c1430506 0x2e0a6b8c31b0d0a) (w 0x35c44948d778c4e 0x2f3c55981f50db2 0xb5416c875d051a 0x157c22c853d0dee))))) (q (q (q (q (w 0x23cc3f583e10aa6 0x76c37581d502fa 0x1b7c2038bab03ba 0x48c6c586e30e82) (w 0x26b427f83d5025a 0x13946b9812f08ee 0x1d4c40d89d109ce 0xa3634588191046)) (q (w 0xa342aa80ab186d 0x4b409186df0806 0x20644d684ff07aa 0x274427284e708ee) (w 0x228a055c68b1036 0x35c6446828d8db2 0x155c0e28939186d 0x35c427f840307aa))) (q (q (w 0x2ac6c586df0296 0x4b409188230e3e 0x20644d684ff07aa 0x274427284e708ee) (w 0x1e12055c68b1036 0xb64131835b04a2 0x24e447e8a8505fa 0x1e160c382fc84a3)) (q (w 0x1bd41df88fd04a2 0x206c4e884e51046 0xbf2128c2850d16 0x362647e8d718d6e) (w 0xee436a82fd1225 0x8ac11782511b12 0x2ac00f80271762 0x1d4c38f84e509ce)))) (q (q (q (w 0x206c4e888230dea 0x1b6448940ab8d16 0x362607988fd04a3 0x2092055c06d0156) (w 0xa2c0614d8d802a 0xb643ae82af045a 0x73422c853d0dee 0x2672145c55f011e)) (q (w 0x93430a839f0da6 0x61c61b89a70c32 0x2eac0ee828b0aae 0x101c216840303aa) (w 0x35cc6c586df0296 0x1c1c37a87530e3e 0x4a409788391046 0x23cc3f586eb076e))) (q (q (w 0x1b8c3c587410e5e 0xf5409186e10dfa 0x4b440c89ad09fe 0x274427284e708ee) (w 0x2672126c68b1036 0x1b7c2018c370daa 0x139c23b824d0aaa 0x48c40d89d109ca)) (q (w 0x26b427f83d5025a 0xf0a126c68b1032 0x29b45b689111382 0x3632126c24d01e6) (w 0x168c25880a90b16 0x212431984cf1806 0x22240f981c31706 0xeac1e5837306e2)))))) (q (q (q (q (q (w 0x23ec45489031222 0x11642af428b8286 0x1e1c37487c3085b 0x61c131835b0f02) (w 0xa2c54282fd05b2 0x61e1558553076e 0xa140c38d7116d9 0xf94013822b045e)) (q (w 0x139427383e108ee 0x64078805b1762 0x4bc09480ab049a 0x208c37a87530e3e) (w 0x1b4345881b13a2 0x10ac6c08bbc8157 0x13ec09184fd0dbe 0xf4c096857b028a))) (q (q (w 0x139c23b855309be 0x1604489418789ca 0x206c4e88186849b 0x1a2434588210f6a) (w 0x1bac17041878156 0x1e2e4e086be8f0f 0x1f0e0c3806d1b11 0x12f4267800f0141)) (q (w 0x9fc31986a70a6e 0x1b0c2d1819b0b42 0x50c2b983c306e6 0x269e5b689109093) (w 0x15ec0708a6d1092 0x51405584df09f6 0x61c07987c30d12 0xefc47e418780da)))) (q (q (q (w 0xa2c12687ee8f87 0x1400c890b0f86 0x2ec40cf812f188e 0x11dc1f085530156) (w 0xaac38f83e509ca 0x3c42738027045e 0x208c3a9881b13a2 0x61c02d806d0d16)) (q (w 0x250449c8cc0849b 0x1d042e48baa8517 0xa144f88755093a 0x262a3e1c22b045e) (w 0x22ec2e483ab198e 0xa2c3e186151246 0x198c16c83b904c6 0x93454282fd05aa))) (q (q (w 0x8ac11781f5050a 0x67c23b802709fa 0x13942738c47025e 0x4078805b1762) (w 0x1c7c0558187000a 0x274441186f50ea6 0x1a2c40c87ff1036 0x1b7c201845a800b)) (q (w 0xf54096812311e6 0x61e0028d868157 0x155444388af11ed 0x11dc47880ab0aae) (w 0x2554373831e8157 0x50c36183cb0cce 0x93435b88f6849b 0x2a1417e82d5067e))))) (q (q (q (q (w 0x61c1d580ab004e 0x4bc09488e1114e 0x26b441186f509fe 0x139427385531032) (w 0x206c4e888df01e6 0x2ae002806d0d16 0x137c055857b1481 0x3cc272855309f6)) (q (w 0x206c4e8800511be 0x1a240a2806d0d16 0x303463887f680db 0x133422140ab81a2) (w 0x228a0c3c5f701a3 0xa2e4b8853118aa 0x35ea1dccd131261 0x1d843de87330e86))) (q (q (w 0x1fbe36c88828f87 0x1d2437781351af5 0x2c2a542c45b0e7a 0x220c4348553100a) (w 0x274427287ef10da 0x2aa5b6c68b1036 0x2ae36f8931103a 0x360a5d8c109142d)) (q (w 0x1cec62ac6f7061e 0x4d437786eb08de 0x155c4468bb1122a 0x101c54288fd0a7a) (w 0x24fc0558403085e 0x2ae022847711fa 0x11bc39987491af5 0x1b64055474987ae)))) (q (q (q (w 0x13fc4118753138e 0x2a163458819135a 0xb8c18d86671369 0x1b641dc4d7183ea) (w 0x1b542a98a8507ca 0x171c64c8d82950b 0x103452c853d0dee 0x11dc1f387a50e7a)) (q (w 0x2c3264cc9710a62 0x71c35283a30496 0x1a437b828b056a 0x103c6bd81d508aa) (w 0x244c3d180d71932 0x11436f81350266 0x1e6c39f8789138e 0x1e9437d873d0f3a))) (q (q (w 0x1f0a034c47707ce 0x35c3a486f70a7a 0x14f462a43a3976a 0x116c352c46f0e76) (w 0xe8c09a86ef0dd6 0x1a4201842f080e 0x11423b89c70156 0x2ae2ab8d7e80d3)) (q (w 0x6ec0af83870351 0x1c142af813f014a 0x116c4f887e10e22 0x2964e387610f7a) (w 0x6ec1c3815d0351 0x1d54376855f027e 0x2eac3a087470f4e 0x2ac052849b081a))))))) (q (q (q (q (q (q (w 0xad41158285008a 0x752052c22f0562 0x14f420786f70f56 0x27740c340ab88aa) (w 0x25ba207c99312e2 0x7f420746fb9a26 0x8ac4a08913014a 0xc1f2801f004e)) (q (w 0x1cac3a9879900d2 0x100423b83e11046 0x1a2c40c89ad09fe 0x9c1154069950a) (w 0x362c20381fd0dbe 0xf942018d18814b 0x1c16298807e881f 0x139c5428c8500d1))) (q (q (w 0x1a2c40d89d109ca 0x360a034c06d16da 0x1e9437b873d0b8e 0x29641f380d70a7a) (w 0x1c4602284770dbe 0xf1c3a4cd131205 0x14f42ab86d30706 0x2d9c49443c78aa6)) (q (w 0x1d241e7836d15b2 0x1d56013822f0556 0x154c41187530e22 0x26b427f840d080e) (w 0xe7a388c68b1032 0x8a40f18247048a 0x170c1e386d30556 0x1bdc3c4873d0b8e)))) (q (q (q (w 0x4cc29e879d0f4a 0x362c52c83e701ae 0x101c2068711003e 0x11dc41c88230ea6) (w 0x20644d684ff008a 0x35ea1cfc3b70d16 0x1e743d2873f0e7a 0xe8a1e3c75507ce)) (q (w 0x20641e383e50806 0x154c34588230ea6 0x296a1d1c04508ee 0x55a1e3c3b713f6) (w 0x1a5c1e389030a62 0x4cc3ce83d70dee 0x10bc6c583e701ae 0xe7c1d18057003e))) (q (q (w 0x13fc02284770aa6 0xe7e3458819135a 0x1b4c34b89fb0df5 0xc3c0558d550932) (w 0x1b7c013822b0622 0x2946c585531072 0x2ae23b8045026a 0x103c37786eb0d49)) (q (w 0x4d40528d8b07ca 0x1d221d1c477008a 0x1d4c1cf83a30156 0x26b427f85531046) (w 0x27ea055c68b1032 0xb8c18d89a50cce 0x2cfa1cfc9131256 0x4cc1f38913080e))))) (q (q (q (q (w 0x1ccc39d86e10f46 0x8b4115802717d2 0x2cfa1e3c045138e 0x35c09989131932) (w 0xf1c00f842f1b16 0x154c4e3839f03ea 0xf1e1db804508ee 0x170e489899f1349)) (q (w 0x1b7c013822f0556 0xf1c09a83a31b16 0x208c3a989c70156 0x26b427f804508ee) (w 0x3132055c68b1032 0x228c08488cf06d6 0x244a1d1c9130286 0x1b541d1428b8516))) (q (q (w 0x2ac56080ab0aa6 0x139c0368b6d00d2 0x1a2c40d89d109ca 0x2ae36c899c80d3) (w 0xc041e486a91411 0xf1e1b689fb133e 0x26ac44d8ac11332 0x1bdc16a80ab1272)) (q (w 0x186430b887b1216 0x13942a9806d00d2 0x1a2c40c881b13a2 0x2ec448a40698286) (w 0x27c2352c93f111a 0x1bda388c40d03f2 0x1a94436473f864a 0x1d560a18b4e8d4b)))) (q (q (q (w 0x9723c4c2170bb9 0x50c18c83a50752 0x7bc3aa8b168f37 0x156c68c47a794de) (w 0x100c3d5c0f50aae 0x296e00d8bc28f87 0x2a1600d8023045d 0x344c54d87c31261)) (q (w 0x13842a989c7160e 0x206c4e8806901a6 0x20644d684ff008a 0x1b443689390d16) (w 0x10ea3e1c6d916a2 0x25c2583c4030816 0x155458389dd00fe 0x26744d2885f0ab2))) (q (q (w 0x186430b86f680ff 0x35d403f8882960f 0x227400d8a85056a 0x1d4c27080e1138e) (w 0x13fc41087b51046 0x1fe3458819135a 0x100c586cd1312e1 0x2cfe2a9899d0f56)) (q (w 0x1bdc3d5840d08dd 0xe1418687c1160e 0x155c0c481850782 0x3d437586ef0aba) (w 0x220a0c4c04501a6 0x13fc02280d3167e 0x271c3458819135a 0x1b43e1894100fe)))))) (q (q (q (q (q (w 0x2e94494407f80d2 0x1a407086d51766 0x2b1c1e2430d85da 0x1b545d98b810612) (w 0xaac402830d0616 0x384036889d150a 0xbb403f80690aa6 0x50c34588230ea6)) (q (w 0x100c298896e861b 0x22044cc87ab02a6 0x114186855d1afa 0x206406989ad09fe) (w 0x1b44e3868b00fe 0xc36176806901c2 0x281a3e0c6d910d9 0x101c40e81551ae2))) (q (q (w 0xc1434281db126e 0x50c48a82e3168a 0x2d5403887f68f87 0x1bc4498881d02aa) (w 0xd9449b8177080e 0x158c181866b0d0a 0x24543e182e3168a 0x1144f0819d0db2)) (q (w 0x5f44e389ad09fe 0x207442741558286 0x27442718057085e 0x20644d684ff1036) (w 0x1bdc34f840e82ef 0xee4187846f07c6 0x1d4c5f4822b03fa 0x206c4e884e31046)))) (q (q (q (w 0x114375873b0dde 0x26b40bb893909fe 0x1b4a1dcc68b1032 0x1f0e22a869f0c82) (w 0x1bbc3d2840f07cd 0x2744271802501a6 0x1144e3830d1036 0x1a2c40c89ad09fe)) (q (w 0x281e49c82ed00d2 0x1f0c503844f1895 0x8b43a881f70622 0x1bbc40781770772) (w 0x34ec41c87c102aa 0x944e384ff008a 0xc3440d89d109c6 0x38406988230ea6))) (q (q (w 0x26b403682ed00d2 0x360a1dcc68b1032 0x116a503c6eb0e76 0x1f0c6824ac787c6) (w 0x281c0fb831103fa 0x158c0bb8b950922 0x1b6449c83b90ade 0x203c3a980e102aa)) (q (w 0x34ec06987c10dde 0x206c4e884e3004a 0x13fc02289c7061a 0x208c40c8839135a) (w 0x1b417680690d16 0x5de36c8b5082ab 0xabc3ac415582aa 0xc4c0bc8bc6855f))))) (q (q (q (w 0xc1c16a82e505ce 0x5520bcc22903b6 0xbb403480e11642 0xee636a896e82ab) (w 0x360c1108bab080e 0x54c0a7853100ae 0x13fc02288230ea6 0x8863458819135a)) (q (w 0x76c36a8cb31701 0x1d4c0a78057045e 0x674110868b1046 0x1b8c3a082ed13c2) (w 0x11458586eb0e76 0x20644e389ad09fe 0xc443e142218d16 0x101c6c1840f03ee))) (w 0x20e4411875307c6 0x1bac39d86ef101e 0x20644d684ff008a 0xee61dc8a078d16)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,50779349004302458756079641),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(20,8117540273316345094277),(35,4549754935427825069846881310641578529901584412),(40,1035941177416278159),(52,3407744426338527382975780057587732),(54,6198651001501764984857),(63,261366934986429800000023557140816377315369),(82,3300651863962746538902743577775959869596254214),(85,8121049153),(104,1044953874296258756),(128,89464606297067675128766472),(131,1491011),(137,16712007895),(138,990910679572783237),(140,76170185763930494244798588),(142,954848893111279751),(161,235),(163,1139531664151527452),(170,42040506898822466492170661458095022121),(175,2150128559605231334346751075393563),(185,138003609223383),(186,139103120851101),(187,138551351042169),(188,231996580133131007382659262664608509044050620888457254),(189,139102718107836),(195,1040450274668888260),(196,37728579304353463444219352477218390757153448370197),(233,2150150839503328814783444000325636),(234,27112816739),(235,139101979811997),(236,954875284611965093),(240,1315075283132653572),(241,1315079681447600132),(246,99517413433477),(255,2150190453584585897409895756611588),(257,10846928735012546469894),(258,10847144912193109417990),(265,104465886994567),(272,23020669206870453149160082990575465797314928590852),(294,76472675527316921807986866),(296,98964167204916),(299,3991977687542609296293890848450006720660520964),(301,63170211412009605826904072),(310,130870204740245898366582796),(325,689120017052499996),(326,85770027671580),(327,1396146124410445839),(329,130870278536229392593764366),(337,70730351792703873494499476),(343,119687567112827634096349201),(355,1053948428160475281),(357,936843839980814476),(368,14905230450026009223186),(390,30077191163920478926955947063660683305),(394,12752183462),(398,135252682399925),(405,1270082716897075218),(406,124826092160020613624643610),(412,70126220906302428560302276),(413,1108009767241474203),(431,1053948428361777309),(439,12953493677),(442,100617462063261),(453,100059920719903),(463,66498041269683872193757236),(465,8117436671281380884508),(467,1053948428495978655),(470,119307280253000),(473,609124534630761649470730191006),(476,103676831252610886737900773936001524960758709308582101056307134468),(481,139104060186781),(483,9335106464569070362802),(488,80273342496835),(491,26106183779),(492,108311694327940),(493,109411205955716),(494,116008275722372),(495,124804368744580),(499,1459208065542299652),(500,1459212463857246212),(501,972894631594926281),(511,954875284611965060),(517,32039854998555396720312336),(519,144294679154210597108698960016868626284550),(520,12027736550504854511622),(528,1878068121399910453),(530,963883583378350214),(531,1035941177416278150),(532,1035945575865442438),(534,12839492380485755699228),(537,14765719757),(543,972888033719558297),(557,15053020595190753755202),(559,112709740839044),(561,8707908162161353261224),(562,113809252466820),(564,118761551241363),(565,120406322233476),(566,76170517971993845298725020),(567,27381252195),(593,14765719759),(594,1062977070844739758),(622,981902380739747986),(628,227806659411204209047674978316),(642,122060287959238),(645,14430101705),(649,16711868629),(654,16711868617),(656,16711868569),(660,26643054691),(673,118210252169394),(677,16980082875),(691,16980336853),(698,139102516584605),(718,120960709157065),(725,815235655193903188),(728,1139547609419448501),(730,8634058124478226407589),(737,869291493562482740),(744,1062976519612530855),(749,1071984270166769830),(751,99517144965267),(762,136905708331224),(769,20737630312),(772,16711876809),(775,136903694819497),(776,130857722839185),(781,13208422760010325221414),(782,959367336615452819),(783,99135754491495030974652433),(784,14647106643980540067844),(786,200118431744044),(799,1648386740300070990),(800,1648378493358686254),(801,1648386740299874350),(805,131407076245678),(818,229256362475570),(841,120960574963913),(850,58035117621338425033719832),(854,138555311210682),(866,1053960523794817159),(868,990909030104211609),(879,22972247214609227875139588),(880,1751936540138848260),(881,1769950938648330244),(882,1787965337157812228),(883,106115489980583),(884,1751958533056086060),(885,1823994134176776196),(886,3318039),(887,1842008532686258180),(888,945855437886095507),(889,1337598229742911508),(890,3547445),(891,227057339220018),(892,178283313818643190094904737796),(893,1135028062645092424),(898,110511187460241),(899,3547409),(900,163423802254450952530827460612),(902,3318037),(904,144296839210555928168030771995941166981159),(906,689132665060360244),(910,3514649),(911,3547417),(914,3416349),(915,1108003719927292057),(916,3547421),(917,3547423),(922,3219749),(923,3252517),(924,3285285),(926,3350821),(927,1860040526267899954),(929,3252519),(930,3285287),(932,990890884336255028),(935,3481897),(936,89464348038150891925479432),(937,3547433),(938,1139548706716426412),(939,126034501461787381667758092),(940,1783483730447679532),(941,14757656497436332810258),(942,1819512527466643500),(943,1842030525603495980),(944,14352044320389790793794),(945,14499618272979467206722),(946,14794766178158820032578),(947,14942340130748496445506),(948,120960709206217),(950,2531609),(951,3121461),(954,3456759802610970310560007358970267057571020804),(955,3383607),(957,139101174210609),(958,3547447),(959,117111478493331),(962,93090719443434730103742484),(963,163425616602537183589726994436),(964,74357498236005667501957255),(965,9335178522162235408436),(967,139103791849648),(968,2629943),(969,11400380605617169367072),(972,3547457),(973,1107991623487602860),(975,3252549),(976,3285317),(977,3318085),(979,139100838879413),(980,3252551),(981,2150165700526935801809428260470790),(985,3481929),(986,3514697),(988,1053969319149887660),(989,14757962780698666025018),(990,14610298737421724516418),(991,15053110685878018850874),(992,864774699862663192),(993,945896811412457682159788343342),(994,4464580486932766040089),(998,954875284611965065),(999,12581242475300793319484),(1001,3514709),(1003,3468379745758919294996),(1006,3514711),(1009,80273342496875),(1012,756685010740740136),(1015,83571004416024),(1016,900800198816596040),(1018,954843394345042004),(1019,864771401797632064),(1020,1134987379439861884),(1021,80273342496894),(1022,963850593599782998),(1023,3383655),(1025,3481959),(1026,139102986444981),(1027,14899937425),(1028,2990405),(1030,819735405523927094),(1032,14899937487),(1033,2941271),(1034,1035908187637710950),(1035,684627416702812184),(1038,977386682523910208),(1042,810728206269186100),(1043,981897982155816976),(1044,127007083143303),(1045,51177427936563469212387987541813526534),(1046,972894631460675720),(1047,14295834760),(1048,3416445),(1049,1117012568181407864),(1050,999903583431549085),(1052,3383679),(1053,13490135173),(1059,1139538264241643693),(1060,5132063715086637315819705837224084),(1063,12544758831763774210133),(1064,8560329705973257527462),(1065,900803498021822473),(1068,8191345244216067022933),(1074,1040449724912705683),(1079,118211795869897),(1080,40878466961410820634091620507504132230),(1086,17613609726801645310645872814238875652),(1090,16980312269),(1095,9335115471769868869828),(1096,76472675594872015193186460),(1102,2454429081982990209009982887862276),(1106,16980344893),(1111,16980123805),(1112,711649014467035166),(1118,6896247071901274350318178952855556),(1122,122060086575261),(1123,1139529467276435661),(1124,968374537145360519),(1125,127005338443912),(1126,4464580473187864035348),(1127,8117436686676624883865),(1128,1108012515215138985),(1129,1053962173599252617),(1130,76473266007797407371567261),(1131,74960817064825511073480744),(1132,16980025501),(1133,1035937876733272169),(1134,1535760461839237140),(1139,544992735221284884),(1143,76473782525558394936655892),(1145,1842020080779730948),(1151,1139532214645030940),(1152,67797524066767954539052582949081333764),(1158,15238812103562534223890),(1163,136905708208297),(1164,16912425025),(1170,67797524113813000577900973625478496260),(1174,990909029500231833),(1175,122060556402895),(1181,1860040528415645746),(1185,139101979844796),(1186,1053948428294742161),(1187,1139538264241610925),(1188,106115154444463),(1190,103366241173637),(1191,127558852575396),(1192,229253879201812),(1193,307041169708493860410606764060),(1194,9335106464568734785710),(1196,1116972980930379896),(1198,262463237744594295481530785796),(1200,1130538760897487046),(1205,513166414500880521990613024570865698897924),(1211,110514207752328),(1217,12839492372788234780700),(1222,100617462030357),(1227,1022660578606643191424032915506),(1229,106115154444447),(1231,139101174407344),(1235,138550545686580),(1236,11363577188362450542617),(1237,869294245831483545),(1238,3383639),(1239,12654934849062871531528),(1240,3456788386828252150479121184780894575161032708),(1241,1071984270166614182),(1242,16980590812),(1243,16980345051),(1244,66498963570875804693971084),(1245,7969952822025367494789),(1246,11363464594523139842073),(1247,981885336094474395),(1248,130304208502836),(1249,139104798736604),(1250,119305065267224),(1251,67),(1252,136904835055688),(1253,122060556402889),(1254,2548021),(1255,1121524414615560345),(1256,3416405),(1257,1049444274347180072),(1258,1049422284114690072),(1259,1062973770363863209),(1260,74357498236005668642955430),(1261,864791189852258329),(1262,119307280302152),(1263,999917878962102407),(1264,19949268407122526182883332),(1265,1053948428160475305),(1266,12953551017),(1267,14765719753),(1268,1387138925356941332),(1269,136905774579798),(1270,9150274193224595308596),(1271,16980345020),(1272,262470492037476332793191841836),(1273,2040023),(1274,139104932593728),(1275,16711876791),(1276,103366241001619),(1277,1139548159443738805),(1278,3088693),(1279,104465886945415),(1280,139104999612573),(1281,136902083395648),(1282,9335025395928627650708),(1283,6378277170322764416383478258814853229932093987639688735817732),(1284,1053947328648847525),(1285,3416373),(1286,16980222140),(1287,139101979771037),(1288,995412079304810661),(1289,3136252766445698842644),(1290,3136252767545411797012),(1291,1139511323186667668),(1292,74357719601440902302261449),(1293,7121280982050014674960),(1294,990910679237648543),(1295,118761685827743),(1296,139104194724048),(1297,972895729294188679),(1298,1139532766012637389),(1299,139104194724016),(1300,131407076188334),(1301,1053961074020769989),(1302,1139532211960381464),(1303,12953567401),(1304,1139538263033618601),(1305,118209782366374),(1306,139101174366365),(1307,972894631594893460),(1308,11437553318590417354790),(1309,9335174025162765533384),(1310,1044959372659728548),(1311,9076816018191838306482),(1312,9150584980637855940760),(1313,465523892308108917260761160676294680166404),(1314,103366375415981),(1315,1139539361270243502),(1316,1387141674270367780),(1317,1139538264241840324),(1318,99517748903997),(1319,1396149973036736550),(1320,1139539361270186141),(1321,9076852027195366039700),(1322,9224412492627606724791),(1323,154487558414356),(1324,262470492037476336092465086468),(1325,10920940888539839766533),(1326,11437553318590417379366),(1327,76473192207287221424021661),(1328,127558517030949),(1329,16712007911),(1330,886458763938104537795170590758),(1331,128655813959837),(1332,127558517104836),(1333,1053948427489239197),(1334,810733700538114069),(1335,103366375415972),(1336,15975348768584749072392),(1337,589330189420618157237992784041),(1338,11363577185613537116185),(1339,886458763716739078921877053478),(1340,99135754459968184181399577),(1341,1053948428361834670),(1342,1053946228801650845),(1343,139103792021668),(1344,7379400237759766667285),(1345,99517749108884),(1346,10920940892388331790341),(1347,180875367579668),(1348,1139538264241578148),(1349,108202919607636519910301769),(1350,1878070870179274802),(1351,9224227824150620070042),(1352,819741999438938137),(1353,1044959372659425413),(1354,10330415389651463372805),(1355,7674638263315883761806),(1356,84930433299070833855250452),(1357,1139514621720789020),(1358,4464580466589988864008),(1359,2040021),(1360,28318010464897041616724961652640845537419431395334),(1361,139102986346669),(1362,999917878962200759),(1363,10268868617),(1364,113260906021007),(1365,110512261243028),(1366,76169411045732989051043988),(1367,99517748904069),(1368,16712007881),(1369,89464347903039054343880729),(1370,2040009),(1371,7748766872050519959116362566647870),(1372,2040054),(1373,2039991),(1374,1053948428428943505),(1375,6715317451105014849557),(1376,1531292598487195668),(1377,1531292598487195673),(1378,139100369068205),(1379,1010191111911886874112713859138),(1380,12953567407),(1381,16712122581),(1382,2040039),(1383,105565935476894),(1384,12953567405),(1385,1040451924943102153),(1386,1108004270018969747),(1387,1116958684661604383),(1388,869298644079460476),(1389,1107994922022486151),(1390,314470321470415540720478142508),(1391,1044953874296242312),(1392,1071984270166646959),(1393,118758464233607),(1394,2040024),(1395,2039961),(1396,128655813959861),(1397,139102718107849),(1398,128655814000799),(1399,118761685909663),(1400,14497276111),(1401,122060489293981),(1402,120411020517533),(1403,8597155632980245651604),(1404,136904633532440),(1405,14765719633),(1406,1135024764445753439),(1407,16711999704),(1408,14496768133),(1409,106115624198311),(1410,1053948428294545553),(1411,27716837426),(1412,128655814000823),(1413,1134990677504892952),(1414,120956547743816),(1415,135254830145749),(1416,127006345191605),(1417,138548666638360),(1418,1035937873579024425),(1419,16980590780),(1420,14429659272),(1421,1135023662853726292),(1422,544755279439118144215819878532),(1423,138550679904310),(1424,139101174407316),(1425,841874186793285181288087486549),(1426,9076843046387410083975),(1427,14899970249),(1428,104464276111455),(1429,954862087519248519),(1430,124807187701924),(1431,311992929939422357805041467422),(1432,131404593086639),(1433,139101174407337),(1434,120411020517574),(1435,129756332302511),(1436,127008023036070),(1437,99135754491495030840434705),(1438,138004548583588),(1440,117108257128581),(1441,999903582626242705),(1442,9076852032143302762644),(1443,1116998269227999352),(1444,15839338672),(1445,136347831435329),(1446,135252212621487),(1449,31435207585274149434720264),(1450,99517748945029),(1451,122058073039007),(1452,104465887010991),(1453,136352327770232),(1454,99135754595085519187116040),(1455,12544200348019940556805),(1456,1053948427489345695),(1457,16711606425),(1458,1139529467276443796),(1459,12953510063),(1460,139103925969079),(1461,977380085454143540),(1463,1139539361538744494),(1464,1135006070667681844),(1465,1531292598487392285),(1466,1135011022027219100),(1467,1108016365787996358),(1468,4649007398022665568286),(1469,1112507869511753861),(1470,1540287703718486089),(1471,106115154362527),(1473,1139540462862368932),(1474,1035927980457377879),(1475,136901949841589),(1476,16712007863),(1477,869299739899117598),(1478,229254349103124),(1479,10921215660898096906281),(1480,139102986404027),(1481,108202698242201285109932073),(1482,981897982156210240),(1483,119860593524862),(1484,186931808477204),(1485,869298094457880735),(1486,3136252770294190981140),(1487,8633945524590058242207),(1488,10921215642751927107592),(1489,1396185707433091110),(1490,103366375415956),(1491,1139542110049312935),(1492,886458763716739087169086742566),(1493,6004321182859828938078344638955526),(1494,1612345848116297735),(1495,9334921795542864658580),(1496,1139511323186667673),(1497,869298644079050780),(1498,402911604467305548627056548968544038076420),(1499,1697874653382606856),(1500,139102986404019),(1501,9335043399330074755220),(1502,99135754491495030974652441),(1503,108312969494662),(1504,10330505466592283009044),(1506,118210252169397),(1508,106114751381520),(1509,990910679572709523),(1510,70730204196258027646017668),(1511,14905446628855839596585),(1512,9076843046387410460847),(1513,981902380337037398),(1514,999917878962176183),(1515,959372835784401053),(1516,89464348038150891455676424),(1517,9335183041156771053688),(1518,106115624304785),(1519,626472017450429907411179978940),(1520,76473708657583836319948920),(1521,139104060145851),(1522,103375259109585343207776264),(1523,9335178529859219923118),(1524,1315079681783144452),(1525,128655813984433),(1526,8560262142083443769477),(1527,7969952822025031950483),(1528,1040453574210543748),(1529,2941209),(1530,936844940431990924),(1531,8634035592734449189021),(1532,963857187447693337),(1533,1044941228167471268),(1534,103366643851433),(1535,1000343805319901705229530447876),(1536,51177164312283063796289460847652306950),(1537,62871669684270893469147278),(1538,118761148981407),(1539,986375739904491654),(1540,1035950524204638342),(1541,65289410665551508473413672),(1542,972888032578576517),(1543,869295345544527912),(1544,4300366066397728973297321344311428),(1545,534854177419232223888875397264),(1546,16712007833),(1547,1134999473597915176),(1548,74357424381469331744686217),(1549,101552757571491347288137769),(1550,127557309145264),(1551,7785431306752970793092),(1552,1035950523265114246),(1553,74357424381469331744686214),(1554,1044942877837525140),(1555,9113515823514512384134),(1556,135805256892580),(1557,67102983902949884914958470),(1558,127558516908205),(1559,841898364276439094174713192516),(1560,129757943226532),(1561,118759403757715),(1562,89464347903039054343864345),(1563,262470492369526738817313349636),(1564,16980582620),(1565,252563344724350999821138575364),(1566,70729281750959153810415793),(1567,139104060350652),(1568,129757942980784),(1569,14899937481),(1570,14899929289),(1571,1531276106215890964),(1572,16711606441),(1575,3088695),(1576,990910679573217413),(1577,122060287893649),(1579,6494042136800291520647),(1580,815248300920062088),(1581,16712122473),(1582,139104999669917),(1583,136904097628361),(1584,27649843304),(1585,1535760461839351828),(1586,10268770325),(1587,14899970193),(1588,16711876777),(1589,1062977069301235887),(1590,103366241099924),(1591,846776247090651289),(1592,118760745934983),(1593,869294245227503769),(1594,26296571794562482897592324),(1595,999917878425141407),(1596,10921224649951651635208),(1597,11363577188362316300317),(1598,1108004270019068111),(1599,1108007568822436055),(1600,1040450275608510662),(1601,8560239617486827618436),(1602,105561573007481),(1603,169880721203220),(1604,139101174309021),(1605,972894631594926276),(1606,16711360660),(1607,4501446939737518915604),(1608,972894631594926228),(1609,136905708183705),(1610,15680200877151237996552),(1611,14899847325),(1613,1387141674270367764),(1614,8560081976655523029127),(1615,139102651064516),(1616,8560262141533687939208),(1617,206716306792489),(1618,92919001415815),(1619,22885113960),(1620,968378385771675814),(1621,135254091743415),(1622,1139529467276443844),(1623,127005875388585),(1624,999917878961578119),(1625,100617461989524),(1626,954875284611965077),(1627,118760746066073),(1628,13490266265),(1629,810740302977540228),(1630,100617462030484),(1631,981901280825409620),(1632,2576128491667288936085707345477676),(1633,1053962173599064197),(1634,1022438075987951764),(1635,1040435979809603750),(1636,589329584920792349826102902918),(1637,887308094182588581),(1638,71335183664430754255143077),(1639,8707908162161957306536),(1640,7121258445356757598236),(1641,16980287676),(1642,7261830578286269596025549368918022),(1643,127006882062505),(1644,15089819494550180372486),(1645,981897982155882520),(1646,67103426629303007033049230),(1647,1053962173599522951),(1648,389327891109150983242244042177918917541894),(1649,9335178529861501706414),(1650,927845989125062799),(1651,792726454291046533),(1652,1139540463332106397),(1653,9076870067985174569126),(1654,12027736547755672788998),(1655,1107989974488637606),(1656,16712122537),(1657,16711491737),(1658,10330307299411780313096),(1659,71335183682455599869984942),(1660,9335183033458645893289),(1661,1071984268623061157),(1662,16980566204),(1663,139104999710901),(1664,544992735691186196),(1665,1067469673342738564),(1667,14765695177),(1668,19948899517284195091136516),(1669,16711852215),(1670,36573843430014714292641833),(1671,972870438513442949),(1672,136904767946806),(1673,14765596825),(1674,136905774579814),(1675,1139541563179376841),(1676,262470492037476332790507159556),(1677,130857722839209),(1678,999917878961954963),(1679,139102181204144),(1680,139103791816880),(1681,70125113921483229197443096),(1682,139104060407987),(1683,954848886466486293),(1684,524933729228546680282906247193),(1685,120960709165209),(1686,1067474069576982676),(1687,116010960257179),(1688,14161526967),(1689,67103352950438944727679108),(1690,1540300897388191817),(1691,245138425051357206955090681877),(1692,8560329705974398263431),(1693,19949194611139032291262468),(1694,11363577191111095369757),(1695,17614096571487847391846150224063021060),(1696,462804790350073675779050220645598882185245),(1697,1022421581635739802),(1698,207264116547604),(1699,51177427936563469212387985892277649414),(1700,1072180899449401205105204060198),(1701,16712122521),(1702,36573843430019112808931369),(1703,6004316231099708694555039738429444),(1704,963883583378350217),(1705,118761551470745),(1707,32040297801484556246286402),(1708,11437445230550093045801),(1709,3300654586388159899674493626128887334977028100),(1710,9076770979996205637767),(1711,38085258972469627871150124),(1712,864743361096572992),(1713,1387199398966370324),(1714,1878047778421514265),(1715,1040453574210543769),(1716,8117540287059636330629),(1717,54707656901242805562114102),(1718,810742502202318997),(1719,27038940035552090550680900675133361399526603145220),(1722,139100368650268),(1723,139102986469540),(1724,138551350992960),(1727,99514259046428),(1729,732948758678933967724783665156),(1730,9298028299145483567134),(1733,22972210321121080456060934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee259fc6d51331 0x54c0a7853100ae 0x206c59f89d109c6 0x55458582210d16) (w 0x34c4e884e3004a 0x1b44e3868b1036 0xc34176806901c2 0x7741a582fc82ab)) (q (w 0xc3603687c08443 0xee60aa86d911f9 0x1f060ee826305f9 0x189c5d581db1705) (w 0xf84498842f080e 0x2d3c21583e6969f 0x154c41187530db2 0x274427284e708ee))) (q (q (w 0x1d0437787a51036 0x26b427f80450dc6 0x24e25a7c68b1032 0x271c5a74b518db2) (w 0xb6c45282f6969f 0x208c37a8b4f16db 0x206c4e884e50aa6 0xe543e14b4f8d16)) (q (w 0x2944d8840f0496 0x1bbc0ee880f0dbe 0x1df416b813513d2 0x20e441186f50ea6) (w 0x20644d684ff008a 0x274427284e708ee 0x2d3c052c68b1036 0xbf23e1cb51138e)))) (q (q (q (w 0x1f0c5a7c1df114a 0x208c37a84e50aa6 0x1f0e345881b13a2 0x17b44f78a5f0bb9) (w 0x101c49b86850b5a 0x15cc2008d131262 0x20644d684ff0286 0x3dc44689150d16)) (q (w 0x1bda446c7c30db2 0xf8c2078d370d3e 0x34dc37b4a5f81d2 0x11d42af853d1703) (w 0x15c52f84e30876 0x3840a9814f103a 0x1b6466c87eb01ee 0x206c4e889c705ae))) (q (q (w 0x13fc02288210f6a 0x1a2c40c8b51135a 0x1f0c4468b518772 0xc36357830d0772) (w 0x2a121dcc0251769 0x1eac44e88890ef6 0x100c20383b909c6 0x53c29880571206)) (q (w 0x208c3a989c702a6 0x13fc022881b13a2 0x21a43458819135a 0x1dee06980e11216) (w 0x1b4c0fe84990c81 0xe5416e86a10626 0x17fc221424b8496 0x281a320c531099a))))) (q (q (q (q (w 0x20644d684ff085e 0x15c6b747c38d16 0xf9c298844f109e 0x1bbc3d287c31206) (w 0x1d4c4e384e1004a 0x11440d89d11046 0x1a2c40c89ad09fe 0x21a43bd80d31216)) (q (w 0x1b40aa830d00d2 0x1eac20187488f87 0x13fc02289c71a76 0x21a43458819135a) (w 0x1d262a980d31216 0xdcc1e58d2d074d 0x2a1444482ab0786 0x138c2a9874901ea))) (q (q (w 0x1dec09d88a90f86 0x554036806901c2 0x206c4e888230ea6 0x1d260a1830d0d16) (w 0x103c1b9855710c1 0x1bbc3d283e713de 0x26b427f8045138e 0x11dc2a9887b1032)) (q (w 0x206c4e884e509ce 0x2ee412647c38d16 0xbdc431833f0756 0x1f0a126c2db0266) (w 0x1bd4435824d169e 0x274427285531046 0x292126c68b1036 0x1f0e4f480a583be)))) (q (q (q (w 0x208c37a89c7049a 0x2182126c87b0d16 0x1b412680f7115e 0x1b4c1448100849b) (w 0x1bdc16c8759073a 0x2eac237853d03ba 0x1b7c6c58407081e 0x11dc41c88230ea6)) (q (w 0x206c4e884e509ce 0x1b8c3a086ef0dca 0x20644d684ff008a 0x2da449141018d16) (w 0x4044f0484f8286 0x26b427f8045138e 0xf22080c68b1032 0x2db4080488d8756))) (q (q (w 0x13942a988230dea 0x1a2c427881b13a2 0x154c41186f5169e 0x1a2c40d89d109ca) (w 0x27a458380a4940f 0x20644e38a0705ae 0x29634588230dea 0x22be45786411125)) (q (w 0x3dc20083e114be 0x3494333879a940f 0xdc44458627136a 0x154c5a7c9ef06e6) (w 0xbc45038b6d89c6 0x213c07b881b13a2 0x20644d684ff008a 0x101c5d5484f8d16)))))) (q (q (q (q (q (w 0x22bc5dcc42f140f 0x1004411875307c2 0x3e4371874101ee 0x26b427f804501d2) (w 0x213c5b6868b1032 0x1a2c07b881b13a2 0x1be2427c9c7014a 0x2db611788af818a)) (q (w 0x9ae4e3826304d6 0xd6c1ca86a10da5 0x30ec24c849b04d6 0x271c372878319da) (w 0x77413582f48933 0xe641ca8759014e 0x113c2398c3b1ab2 0x33643d28a5f07ce))) (q (q (w 0x3a407c86e50e06 0x2f0e16b8b07138e 0x2f1e16b81dd1361 0x11bc37b86970d85) (w 0xd6c131822903fa 0x92c5e382f5067e 0x2c1c5e184e30aa6 0x213c09d82d70396)) (q (w 0x1b9440787310f06 0x3dc07c80e919b2 0x1b44e3824d014a 0x1c1c37a87530efa) (w 0x20e440d89d11046 0x20644d684ff008a 0xc341db86af0d16 0x18d42de40a58e92)))) (q (q (q (w 0xc36377846e849b 0x556052815516e1 0x1b54494888d1181 0xb6c09982f7067e) (w 0x213e2ab835a8e93 0x1e045d587110daa 0x1f043ac86e90e86 0x8ac11782d9050a)) (q (w 0x77c00f82f905fa 0x11441186f50ea6 0x11dc40c89ad09fe 0x206c4e884e509ce) (w 0x1d24080488d8d16 0x271c0bb83b7111a 0x1a2c59f88230dea 0x11d434f87bc8203))) (q (q (w 0x34dc271843b0dee 0x15c4b7840314be 0x22040a9814f0a62 0x3e407486e501c2) (w 0x274417886d5138e 0x11459f88210f6a 0x20644d684ff0202 0x25ba3a4c68b1036)) (q (w 0x53c2988057140e 0x1b54446c88102a6 0x3a437187410e92 0x271c08080e101f2) (w 0x13fc02288230ea6 0x4063458819135a 0x1a2c41186f50f85 0x1d245a888808e93))))) (q (q (q (q (w 0x5540528b3f0202 0x1523e1c06d138e 0x59c04887f90152 0x21742a981990336) (w 0x1264217806509c6 0x8a402b81f503fa 0x72c1ad8263045e 0x230445087c3076e)) (q (w 0x2f1c17a833f0daa 0x203c39887830496 0x3e466c86e50f5a 0x4d43a480e101ee) (w 0x2cfc080813b05ae 0x100402280a502aa 0x27444d6883909fe 0x1df43a986f50e0e))) (q (q (w 0x1a2c411881b1032 0x23f202ac06d138e 0x1d0c5d540918d4a 0x29611587590e22) (w 0xc441ad82630451 0xf846bb4101871a 0x1b7c2078555134a 0x55623b855303b6)) (q (w 0x1d040aa8bb90dbd 0x208c3a989c70dc6 0x274427284e708ee 0x26b427f80451036) (w 0x2e20aac68b1032 0x130426884c90026 0x92e0a185a30366 0xcfc35b89ef1349)))) (q (q (q (w 0x12662a982db05ee 0x1ba40528781109d 0x1adc3e082850776 0xbf4115822f05b2) (w 0x5540ef801f05f2 0x12640228477138e 0x139c40c89ad09fe 0x1bd440d89d109ca)) (q (w 0x267434588230ea6 0x1e8420183e6814b 0x157c3f087e70ec2 0x101c6ab415588ee) (w 0x10341eb44998806 0x12641f38a590f3a 0x11dc0aa86b50dee 0x12643b3899682ab))) (q (q (w 0x29403446a58806 0x7041e040a580aa 0x1d64116838f0df2 0x271c37586e5179e) (w 0xe3c1c3832c871f 0x1bdc69b81d50b8e 0x3a4375853d0a7e 0xbc40ee80f9138e)) (q (w 0x26d44d2438785e6 0x34dc37b86970a7f 0x7fc1c745c78db6 0x2774251438f938e) (w 0x26d43538883172e 0x1ba437d88808dd3 0xe1c2af84710b8e 0x1e6440c80f705e2))))))) (q (q (q (q (q (q (w 0x278434588230ea6 0x33643f580e901f2 0x1b6c2a989c7008a 0x1aa41d9892a870f) (w 0x26941db89b50cce 0x8a40fa82050506 0x1b6c16a82d9179e 0xd0429e87be840b)) (q (w 0x34dc10282f50dee 0x1bd43a98819080e 0x1bac66c868b1046 0x3a407c86e30e82) (w 0x24aa102c6db0aa6 0x26944da8667063e 0x7d40e083c10706 0x2f3c11782290df2))) (q (q (w 0x1e6416a82d905de 0x1b6c4e386eb0ea6 0x30ec22780468767 0xd2c1a0822903fe) (w 0x8141d982f50776 0x1d4c07480f901ee 0x336434588230dea 0x1b6c2a9819d138e)) (q (w 0x3a407c89e1070e 0x10b2023c9c7008a 0x3dc36d804708a6 0x271c0228cd90fd6) (w 0x1bdc35886dc808f 0x81617888411a6e 0x249437b840d03a9 0x54a1c3c5590d62)))) (q (q (q (w 0x1b721d9c88313ba 0x15543de4387870e 0x100c36e842d8ab2 0x3e466c88410dca) (w 0xacc15745c781d2 0x271c2e383b2855f 0x114023899d01c2 0x16b45288898808f)) (q (w 0x50c3138b170b7a 0x1d6414189a507c2 0x1ef437b86970d46 0x100c2038d3707c6) (w 0x1b6c345881901ee 0x171e17881dd03b6 0x16fa37dc5731125 0x1bec388c6270bfe))) (q (q (w 0x25ba374c1db0dd2 0x11c437488810c82 0x100407b85c70dbe 0x11407c80e90dca) (w 0x11c27183e1138e 0x1b6c345881b13a2 0x2f3c3ab838e8b8f 0x271c37582d905de)) (q (w 0xd2c1a08d5a85df 0x30ec17782f50776 0x1b7c227847908f6 0x1d4c3cc85c71772) (w 0x1d044f088230dea 0x3a407c80450dc6 0x274402384e3138e 0x13fc4ce868b1036))))) (q (q (q (q (w 0xbbe3458819135a 0x1ef437b869b0db9 0xbc42018d3707c6 0xe3e0a7887285e3) (w 0x26b427f840112ed 0x274427183e11032 0x15c1c780571036 0x7fc2e58289045a)) (q (w 0x1ae434e865f0eb2 0x20c441187530dba 0x11e44ce86e50ffe 0x138c36f844f1876) (w 0x271c022881b13a2 0x1a2c40c89ad09fe 0x77417982f10513 0x3e407486e501c2))) (q (q (w 0x271c0228cd91082 0x26b427f804709c6 0x1a2c40d89d11032 0x7fa1c7c2ef133a) (w 0x30ec4ce8289068e 0x274427186df089e 0x13fc4e380451036 0x1b743458819135a)) (q (w 0x171c1aa826c8b8f 0x1b7c23d84790452 0x1d4c37187411772 0x26b427f80451046) (w 0x274427189c71032 0x1ba636e868b1036 0xd1c11582af0df1 0x267437282890b8e)))) (q (q (q (w 0x271c37187411772 0x11440d89d109c6 0x1d4c40c89ad09fe 0x1ba436e868b1046) (w 0xe840e88ce08513 0x91c12282b302c6 0x278439586e90512 0x1cc439087030f1a)) (q (w 0x1b7c228844f0dca 0x1d4c37187411772 0x26b427f80451046 0x206c4e884e31032) (w 0x3841c789c70d16 0x3e40228cd91082 0x13fc02389c701d2 0xbbc3458819135a))) (q (q (w 0x1be4115404781ee 0x1b943ac82af050a 0x1b40234163938e 0x244a023c0a500aa) (w 0x63a03fc05500fe 0xd4413383c10346 0x68e0dd81e317d2 0xf041a8834303fd)) (q (w 0x8a437c80c5034a 0x6960dd89c7045e 0xeec5e7815d031d 0x11cc23d8c3b034a) (w 0x68c5dc86df089e 0x6ec3a0873b121a 0x278437186eb0012 0x1fc27180251a76)))))) (q (q (q (q (q (w 0xedc023806d138e 0x1d4c3cc80a501a6 0x274441187070e52 0x26b427f80451036) (w 0x6a20aec68b1032 0x6140bf87ab0936 0x1a6c6a083b282ff 0x1bbc42086dd0d72)) (q (w 0x10bc1dc4185938e 0x5fc0c241a3880e 0x91413282690742 0x1cec48681e3048e) (w 0x1b9437580090f1a 0x271c0118d3b13c2 0x208c39580d301c2 0x11440d883113a2))) (q (q (w 0x1a2c40c89ad09fe 0x154c1d1888282ff 0x1dea0e8c941034b 0x1b8c3a0888d1642) (w 0x25040e880f50aba 0x1d4c06980e1138e 0x26b427f80451046 0x7460bf868b1032)) (q (w 0xa1637788410db9 0x27440e884e3004a 0x13fc4e380451036 0x34c3458819135a) (w 0xd641a487588513 0x6e406281a1031e 0x8bc11486f903f2 0x1ae20d0c9c70dca)))) (q (q (q (w 0x612177c69d0692 0x271c372875906b2 0x9140b1418585de 0xa240d082ef030a) (w 0x11cc23c847b1876 0x2436f890d089e 0x940d18d3b13c2 0x271c0bf81d109c6)) (q (w 0x1ca43a980d301c2 0x20c44e888230e0e 0x26b427f80451036 0x154036868b1032) (w 0x11e0ae8047014a 0x8b2052c44f1305 0x58c114415d915e 0x5720bfc9c703fe))) (q (q (w 0x75449d415d938e 0x13942738477081e 0x61620382d7160e 0x11d452782230875) (w 0x14f43df855f070a 0x1fac16b8d370dee 0x7dc3ac41a189c2 0xd2c1a081a38452)) (q (w 0x74616b82f50776 0xe240fb828f0525 0x103c35181d3179e 0x34dc27186f707c6) (w 0x101c31f81850342 0x206c4e8877d0806 0x206458388210f6a 0x34f4377880f0dd6))))) (q (q (q (q (w 0xb5c34588230dea 0x11dc36f41a183ba 0x1dd2144c4e509ce 0x29445e428f83fa) (w 0xa3c61d8343889e 0x7440ee81a10512 0x1d4c3be86db1a7a 0x206c4e888230dea)) (q (w 0x1a2c40c82d7160e 0x68637787eb0dca 0x14f40e8c3250f7d 0x10b410282f51702) (w 0x2c1c41186f5138e 0x100c345881905ae 0x98c1928758840b 0x8bc17a86f703ee))) (q (q (w 0x10bc17881d50456 0x101c0c2820509c6 0x274441186f50ea6 0x206416b8b071036) (w 0x210437586e50d16 0x8164e381a10dde 0x206416b8b07070d 0x68437788410dd6)) (q (w 0x1a2c40d89d1040a 0x1af42de42f1938e 0xd464e382848693 0x1a742e5829103a5) (w 0x35641a886b90cbe 0x113c23c8c3b03fa 0xbcc17884e30dbe 0x1ffc418877d03ba)))) (q (q (q (w 0x68440c82d7160e 0x206c4e882050512 0x4d409e868b1046 0x5fc0ea42f1938e) (w 0x1acc1a383550dee 0x1bac16b8b07050a 0x81417882f5138e 0x4d403689c70342)) (q (w 0x208c37a8753027a 0x5fe345881905ae 0x68607c81df13d1 0xd2c1a08bcf0345) (w 0x293a0d1c2d705ea 0x2b1c27142058446 0x1bbc3f58342850b 0xd0e4e38b6c85e3))) (q (q (w 0x208c37a81a102fd 0x16b41a4417f8d16 0x14fc4d28993162e 0x8b418786f70d2e) (w 0x1eac27183e1085e 0x76c0f18be90492 0x274441187531032 0x100c39d868b1036)) (q (w 0x4f409a86eb03aa 0x2c1c3d54249880e 0x8a4217830f09c6 0xcac37b4349845e) (w 0x8ac046830f031e 0x1fc271842f07c6 0xedc1dd82b5077e 0x1c8437f87290276)))))))) (q (q (q (q (q (q (q (w 0x101c37581d50dca 0x227420182490692 0x13fc02a817f00d2 0x1d4c40d89d1135a) (w 0x206409a813d1046 0x1b44e380470d16 0x15437788410dba 0x271c0238135027a)) (q (w 0xd4415886dc86a3 0x208c3a982490692 0x1a444e881b13a2 0x1bbc420805502fe) (w 0x4d403689c7027a 0x20644d684ff0806 0x3502124c0470d16 0xc3c58386f70d36))) (q (q (w 0x1574271842f1b06 0x208c3a981d50492 0x1a444e881b13a2 0x1bac39d805502fe) (w 0x4f403689c7026a 0x20644d684ff080e 0x1b72124c0470d16 0x113c36f84e30312)) (q (w 0x78c11481fd1876 0x1bac39d86ef1082 0x63a1a4c13d026a 0x35bc0b286f9038e) (w 0x138c36f844f08a2 0x1e6409d88190312 0x274441187290ea6 0x1b94390868b1036)))) (q (q (q (w 0x1b744e3813d026a 0x1bbc420826504ce 0xd241238135027a 0x27444d684ff113a) (w 0x208c3cc87531036 0x6264e3868b1032 0x75422a87bf0ded 0x8a40fe830f1876)) (q (w 0x1e641a482470312 0x206c4e888230ea6 0x1a2c40c89ad09fe 0x4d437586ef113a) (w 0x1b720c4c13d138e 0xedc03f4247856a 0x26b427f817f00ff 0x154023868b1032))) (q (q (w 0xd462e189408693 0x113c36f84e30692 0xaac12386f91ade 0x274441187530312) (w 0x13fc0bf80691036 0x1543458819135a 0x271c09a86ef1082 0x924023813d00da)) (q (w 0x1ae4321861a8313 0x8a40f18265048a 0xbbc0fe86f9055e 0x114c23c8c3b1ade) (w 0x157427186df089e 0x274441187530312 0x22743ff881b1062 0x26b427f817f00d2))))) (q (q (q (q (w 0x1b9402a868b1032 0x1bac39d86ef101e 0x4f403689c7026a 0x63a0c4c249008e) (w 0x1fc2714247839e 0x5fc0348189004a 0x15440c89ad09fe 0x11c345881b13a2)) (q (w 0x1d4c54282ab06a2 0x5fc03481891046 0x15440c89ad09fe 0x1d7a03fc0470d16) (w 0x1bdc3e3869d1836 0x1554294845b0ec6 0x10ec23a807f085a 0x20843da89c70806))) (q (q (w 0x274401284e3150a 0x2c1c0fe81f71036 0x1d4c00d822b061e 0x1a40c480231046) (w 0x1544d684ff02fe 0x1fe023868b1032 0x1fc124c28b1105 0x1a40c480f500da)) (q (w 0x20644d684ff02fe 0x11e023868b00aa 0xb6c352873f05ed 0x24c202ac499081e) (w 0x299c49540698e22 0x28203fc1431146 0x12dc30f417f8016 0x344c2d1885d12de)))) (q (q (q (w 0x102402a418998ce 0x358c5c1405592de 0xa2e31389ef067e 0x139c2a983e1134a) (w 0x274441186f509ca 0x226a1a4c68b1036 0x102420743518ae6 0x14c4621435987c6)) (q (w 0x13043538b96870f 0x15cc64b85a30d7e 0x26941c4c8a30c4e 0x11c2bd834901ee) (w 0xe3e2b98d128693 0xe86021803f0455 0x1a9c260800f03e5 0x2e0c4da85a306f6))) (q (q (w 0x1bec449862713de 0x2c9a1d1c143070e 0xe8c43088730ae6 0xe8e1f0847107c6) (w 0x6221a4c6d90691 0x2664440838700aa 0x11dc1f089c70516 0x13942738c470aa6)) (q (w 0x1fc4a040558af6 0x15602a80f70773 0x13442608ce50365 0x24a446085a30756) (w 0x154c1f0828b127e 0x2e52207c4e509ce 0x132426086a7169e 0x2262229c5a3136a)))))) (q (q (q (q (q (w 0x16a42d68ce9175a 0x33641d081db0b7a 0x23fc1a8862708b6 0xf8407b89c708a6) (w 0x114c2a984e30746 0x22821a8c0f705da 0xd4449f892914ce 0x15f42c0840f01ee)) (q (w 0x1ffc2bd80550b0a 0x11c03683490286 0x274441186f50ea6 0x20843da88191036) (w 0xcc65d40558d16 0xd4602c84388693 0xd4e0ee835305f9 0x1b821d1c2db0ddd))) (q (q (w 0x11dc2af87e1026a 0x12742e781d4881f 0x61422d81f70dee 0x1bbc5e381d30f76) (w 0x4d400486eb0512 0x6843ff877d068a 0x311c09e8819160e 0x139c23b82d705ee)) (q (w 0x77440d89d109ca 0x1a2c41186f513d2 0x13942738c47081e 0x1bd40d0881b13a2) (w 0x616345813d1046 0xbc41c282050871 0x161c3df8497092a 0x1bdc36c85410fe6)))) (q (q (q (w 0x68c0ee828f08de 0x27443a9877d0276 0x2c1c41087b51036 0x1bac66c80f71032) (w 0x4f40c280e90dca 0x1bd40d089c705ae 0x190a0d1c68b1046 0x7f46ac85cf0522)) (q (w 0x240437b8d3703aa 0x1ffc22a84510a82 0x81640782d7160e 0x1efa148c14f10d9) (w 0x173c23786f7064e 0xc9e16b87ff149e 0x11bc17a81d10ded 0x10e419381fd0446))) (q (q (w 0x125c24a849d05e2 0x7463f982d70b0e 0x1bac66c80f7040a 0xcb2178c13b01d2) (w 0xbcc4d883950d42 0x173a193c2d703ba 0xcb60fe8d590da2 0xd6c12280a704d5)) (q (w 0xcb423786f7064a 0x11cc19382f5048b 0x16040b0845b07c6 0x72c1788bc30afa) (w 0xb5c58387ff0276 0x1e043968cd901ee 0x1c0400487230dc2 0x9ae4e380e90dc6))))) (q (q (q (q (w 0x336407b813b03a1 0x10c412241d181d2 0x58419382f509fa 0x11d40e885850396) (w 0x138c29d855f014a 0x1d4c3be81a304d6 0x1ffc40d89d10e0e 0x206458388210f6a)) (q (w 0x1cb466c87eb01ee 0x2439186e10f02 0x61407486e30e02 0x208c37a81a1008e) (w 0x15434582d7027a 0x173a02ac06d138e 0x4cc0fc858715ba 0x27c437785290fda))) (q (q (w 0x58622d87bd0ec6 0xf9c2e782230871 0x20643ff87a508de 0x24c20c2c8210f6a) (w 0xee20d1c86d070e 0x27445b986d50db6 0xee20e8c68b1036 0x152122c9d116e6)) (q (w 0x160c09f41d183a2 0x3364004845b0e26 0x9ae07480f9138e 0xbc62048059086d) (w 0x125424e86ef0309 0x55437b8161026a 0x15640ee83470d6a 0x139c4f48c4705ee)))) (q (q (q (w 0x27445b987ff09ca 0x208c37a81a11036 0xb5c09e8819160e 0x7f42e741618d16) (w 0x293c143815c830b 0x77404781d303ee 0x23e4e386e10dfa 0x1a7404786b505e9)) (q (w 0x72c0c2846f0dee 0x12742c184310db6 0x10b424b8495093e 0x1d4c3be84e10ab2) (w 0x20843da87ff0e0e 0x2c1c40d89d116e6 0x1cb43728cd91032 0x4f40b080e90dc2))) (q (q (w 0x1bd40d089c705ae 0x812047c68b1046 0x3a437589d10efa 0x1b5441186f50342) (w 0x206409e816119b2 0x161a0aec68b1036 0xd7c1e541cb8fe6 0xe0c0a188a31792)) (q (w 0x88c0e982930506 0x271c17a81dd044e 0x127424f82d70dea 0x293c143822883a7) (w 0xbcc1aa875d03ee 0xa4437b869d03a6 0x61402b806508de 0x125424e83e70872))))))) (q (q (q (q (q (q (w 0x5740e5844f092e 0x23c27186db0276 0x336437587a50daa 0x271c0b080e101d2) (w 0x1d4c3be804700da 0x2dcc41087b50ffe 0x68440d89d100aa 0x206458388230dea)) (q (w 0x74434582d7027a 0x23e06b86ee80ab 0x4fa0aec39f1281 0x62c1df815d0b0a) (w 0x1d8c38785530abe 0x271c11787650fce 0xca4191822b03ea 0x9c00f802105c2))) (q (q (w 0x1d9c22d808f0006 0x208c3948753138e 0x13942738477188e 0x23e345881b13a2) (w 0x9c00f87451755 0x35c09f89e10e26 0x125c24e85830b92 0x1ffc33189c7011e)) (q (w 0x274427388230ea6 0x2ffa047c68b1036 0x12541a840d78e76 0x1e8c3b383e7092e) (w 0x1c00083a101ae 0x139c6238477011e 0x1d4c4e887b509ca 0x1a2c411881b1042)))) (q (q (q (w 0x154023806d138e 0xddc3aa86be811f 0x154c0b0c9ef0c4e 0x248c40d89d109ca) (w 0x154485868b1332 0x6840478c608343 0x26d43aa892a811f 0x244c4d281a19546)) (q (w 0x139402a86d90aa6 0x72e345881b13a2 0x360c1f387a30e75 0x125401f80430872) (w 0x360a0e8c001092e 0x296439d80590086 0x74e00081d10ece 0x7c11581f502b9))) (q (q (w 0x161c09986ef004e 0x199c18c415d938e 0x23f435f83ab1a4a 0x81647d89c11152) (w 0x8140b088051229 0x1d8c3f6815d0b0a 0x1ed423b81d308b6 0x154c4e38819160e)) (q (w 0x27442738c4709ca 0x208441187531036 0x13c61341618d16 0x6cc6c2831d040b) (w 0x24a4460893f0756 0x5742c281611222 0x15ec3b1845b0fda 0x11dc0e981cb0aa6))))) (q (q (q (q (w 0x27442738c4709ca 0x2c1c41087b51036 0x208c3a98819011e 0x271c02380550d16) (w 0x173c0fa839e811f 0x16044898d6b1ac2 0x72c0478497093a 0x27443ff84e50aa6)) (q (w 0x11c345881b1032 0x684489408f80aa 0x74c68c415d8aa6 0x272a0b0c57f0b06) (w 0x220c0d0c97113ba 0x35fc073816107c6 0x15ec4ce8025138e 0x9406981608397))) (q (q (w 0x2e5c255865282c3 0x189c2ff84cd0c82 0xf8c44189710ac6 0x26740e5816108e2) (w 0x244c1f089a5138e 0x20843da88230ea6 0x27444d2815d09c6 0x27820e5c68b1036)) (q (w 0xe84113c025138e 0x3844958cb303b6 0xa1e4898d7f01ce 0x24ac6598b8f029d) (w 0x72c14342919106 0x208c3a9815d09c6 0x2694345881b13a2 0x72e069822682bb)))) (q (q (q (w 0x89e4e383e303a6 0xa1e01289c714b2 0xa4e65981db0741 0x93c58380d50f0e) (w 0x16da127c0e1138e 0x39c3d542e18cde 0xc8e36c815c85e7 0x242c1138b6b02a5)) (q (w 0x54a192c0e110d2 0x21b449c8227103a 0xc9607083251642 0xf3406384a71551) (w 0x53c2d183150366 0x23ec45488fd0756 0xa4c17940c790d2 0x2c8404889151272))) (q (q (w 0xc942718553018e 0x3842bd89c70646 0x206c4e888230ea6 0x161434588210f6a) (w 0x2460ae85810afa 0x1a141138b5d1321 0x15c2988a5312de 0x24a4460814f02a6)) (q (w 0x2444cc89111102 0x1ed40ae85850afa 0x1a2c41188210ea6 0x11c036814301c2) (w 0x1bba047c08f00aa 0x160422d8091826a 0x14c448183e51226 0x21a448581d30b42)))))) (q (q (q (q (q (w 0x208c3a9857b138e 0x154c62388210f6a 0x274427284e708ee 0x16da063c68b1036) (w 0x16b4313815d8bda 0x12740c282279326 0xc8e5bc8293892e 0xf8440c87ff0db2)) (q (w 0x7c187822a864b 0x4d437b86ef004e 0x7c11541d583aa 0xc9e09a86ef004e) (w 0x7f40ea86971369 0x74c3b3845b064e 0xf1a194c581138e 0xca4583893905aa))) (q (q (w 0x1d4c06383250646 0x1ed440c87ff1046 0xf842a98c471042 0x274427284e708ee) (w 0x50c09d868b1036 0x2cbc24b8188818f 0x266441087b50af6 0xacc0e7818a8313)) (q (w 0x7c010822f04c6 0x1b643778cc1004e 0x75409a86a10656 0x1c8c19381f703fa) (w 0x1d8c3b2845b0e5e 0x6242c089530ece 0x31c4cc888103a6 0x311c2a984770276)))) (q (q (q (w 0x1d4c4e384e509ce 0x206c4e888230e52 0x1a2c41087b51032 0x31e00d843a8043) (w 0x74e4898b211281 0x9420eac13d0dc5 0x2b452342b380aa 0xe0c15881b302f2)) (q (w 0x194189828f10be 0x7f42e68d830cc6 0x230c113814301c2 0x1b8436f817d0e66) (w 0x13f4069813d18ea 0x271c22c84510a72 0x1df402a80470af6 0x20643ff88230ea6))) (q (q (w 0x5e601283e10d16 0x161c3f6813503a9 0x9402389c702f2 0x20643ff83e10526) (w 0x23c09d80210d16 0xacc036804700aa 0x2de42ad8d7e82f3 0x35d2113c53b092e)) (q (w 0x161c3f681d501ea 0x274427180d30a76 0x1a2c4e3813b1036 0x2c34441428f8042) (w 0x89c14784950862 0x27440bc84e30aa6 0x1a2c41087b51036 0x11c02a808f0276))))) (q (q (q (q (w 0x1b644d282b300da 0x5762d6815c82f3 0x972113c9091382 0x50c515425d8286) (w 0xa4e0a183a6851f 0x294a159c1430f71 0x50c53543238286 0xca60a18a50864b)) (q (w 0x29ea1a8c14314f9 0x50c1af435b8286 0xe160a18aec86bf 0x28221cfc14315d1) (w 0x50c58443a78286 0xf1e0a18b04877f 0x2dba207c14316c1 0x50c52344558286))) (q (q (w 0x127e0a18b448933 0x3a253c1431579 0x50c4a2400f8286 0x14fe0a189548a7b) (w 0x4a163c143058d 0x50c00a40138286 0x15fe0a18bde802b 0x2fda2e1c14317cd)) (q (w 0x50c46945c78286 0x187e0a18bea8c37 0x299a31fc14316d1 0x50c5e646438286) (w 0x1a5e0a186c48cbf 0x338a34ec1431879 0x50c4f146a38286 0x1ace0a188d48d4b)))) (q (q (q (w 0x330a35ac14319bd 0x50c15146c58286 0x1b760a18b9e8547 0x29ca2dac1430b69) (w 0x50c67c46e98286 0x1bee59089388287 0x84070817903a5 0x11c02a86af011e)) (q (w 0x31a37ec21f000a 0x254c63a890308ea 0x242c2d087ab0a62 0x154c35789c710d2) (w 0x27ba063c13d01a6 0x31c37d87ab1536 0x15ec4e380d3027a 0x3840bc88210f6a))) (q (q (w 0x15f400280550042 0x154c02386fd0b02 0x1a2c40d89d109c6 0x31e10f86af011e) (w 0x1be41128ba3055d 0x91a112c9c70dca 0xcac0b182af04c6 0x360c18786f70d42)) (q (w 0x1c8c3728be9044a 0x271c37087330012 0xd0c0c1826c82c7 0x7dc11180a70eba) (w 0x1bdc35086cf0626 0x1bac38387530efa 0x2ebc0344183938e 0xb54187822903b6))))))))) (q (q (q (q (q (q (q (q (w 0x63c06181ce8447 0x26c40fb8265014e 0x1a84195822f045a 0x58c11186f70306) (w 0x11cc1f1847908f6 0x1d4c3be86fb08b6 0xf8407087070e52 0x2439186ef09c2)) (q (w 0x89c4e3802501a6 0x1bbc380872f08de 0x34c09e8c7503aa 0x271c06383e1004a) (w 0x8434588191046 0x1402a808f0276 0x16042be86af02f2 0x29e10f80470dfa))) (q (q (w 0x13f418986d10309 0x1a41b6830705aa 0xf8c112822903b6 0x3840bc86fb08b6) (w 0xf8437e85810afa 0x1b843998d83064e 0x271c40c87ff027a 0x29c0fe877d026a)) (q (w 0x11c02a8021004a 0x1a2c4118753000a 0x1a610f86af011e 0x116c1f183871205) (w 0xc9c03488691216 0x1543a9857b138e 0x1bf42c0857d000a 0x7f409e8823008e)))) (q (q (q (w 0x1abc047868b014e 0x1bec4854069843e 0x138c52d870905e6 0x7f409a813d00d2) (w 0x38437e8581014e 0x154023802102f2 0x208c3a98005138e 0x23c345881b13a2)) (q (w 0x1cfa034c21f0d5e 0x9404840a785ba 0x1894177875a8187 0x1c3440586f701f6) (w 0x1cf439c826107ae 0x360c11687330e76 0xe8400380590086 0xf5c06b86f6818f))) (q (q (w 0x31c1f3879d0f46 0x31e1d08007004a 0x31c30c8541050d 0x154023800503a2) (w 0x208c3a9821f011e 0x1ed440c881b1062 0x31e270868b1042 0x31c10f80050395)) (q (w 0x271c06989e0818f 0x242c127892281af 0x10c01f8d8282c7 0x1fb439a80d70307) (w 0x113c22886d50b0e 0x1540238005018e 0x208c3a9821f011e 0x312063c0250d16))))) (q (q (q (q (w 0x1b9417786f9055e 0x67c0d38d3b176a 0x11ec09c89c701a6 0x58423983e308f2) (w 0x13840128163018e 0x1d4c0478047138e 0x206c41888230e0e 0x1a2c41087b51032)) (q (w 0x31610f800500aa 0x3ec38587390305 0x4fa000c0070002 0x8c5d587470dda) (w 0x406b80030036 0x35435886f68007 0x2eaa003c9c70e12 0x14a4003801b0046))) (q (q (w 0x160c4ce842d0e86 0x157400080030b0a 0x1d4c4e880c509c6 0x1a2c411881b1032) (w 0x144e38055011e 0x201a000c21f008e 0xe0a788430a6e 0x19434484df09f6)) (q (w 0x141878d8300ae 0x208c3a9857b00aa 0x87c023842b0d16 0x116c39985410dee) (w 0x1bbc37086df08de 0x1a2c40c8047027a 0xa003c21f138e 0x10ac5f2805700ca)))) (q (q (q (w 0x39c00381d10dbe 0x15434484fb09be 0x11c2bd8005138e 0x208c3a980e1043e) (w 0x20843da8819135a 0x31d401280010d16 0x410f89c700aa 0x2cfc5bc4003804a)) (q (w 0x11c001845708b2 0x30a001c069043e 0x1fb43f987350306 0x54a003c0250b0e) (w 0x22044b780238a62 0x11441f180070daa 0x1540238003089e 0x1a410f8005138e))) (q (q (w 0x1a2c411875301c2 0xb5452640038002 0x18644858b070d72 0x206c41888190c26) (w 0x409d8002800f 0x2cbc2ac89a48007 0xbca012c53b138e 0x254c39e80f50306)) (q (w 0x1d4c4e3805508b6 0x2744271853b1046 0x87c023868b1036 0x28416386dc8187) (w 0xc240b4803304ee 0x24445d988cf0336 0x30c238855b1142 0x1b54440893f1182)))))) (q (q (q (q (q (w 0x1540238005004a 0x154c0708069043e 0x206c4e8800309c6 0x157412440258d16) (w 0x2744271800500aa 0xc21885811036 0x125c41087b5092a 0x1a2c10f8047004a)) (q (w 0x30c0c488808187 0x271c012844f0b02 0x14ec2a98069000a 0x206c4e8800309c6) (w 0x4ec10f80470d16 0x26ac44d40018002 0x24e4012c2d50aba 0x21ec4858b071332))) (q (q (w 0x274400184e30002 0x14345881b1032 0x6034821f00aa 0x1d4c1e682ab0521) (w 0x87c002868b1046 0x244c4a080e11716 0xeca001c21f00aa 0x154001816107c6)) (q (w 0x87c0238005138e 0x1ed4411875301c2 0x27442ae84e31042 0xe36a868b1036) (w 0x1b544898cd11281 0x38410f80550006 0x15c0a788828007 0x1b8439986d51b06)))) (q (q (q (w 0x7f409a813d14b6 0x144e380550006 0x1d4c00080e1043e 0x1a001c68b1046) (w 0x242c5838939004a 0x1a2c40c800310f6 0x38410f8055000a 0x1ccc5538d828007)) (q (w 0x4d452d813d0dc2 0x7f434588230ea6 0x4001808f1102 0x144e3805501c2) (w 0x35e2000c069043e 0x2b040d2400380d2 0x1a2c40d89d109ca 0xc10f8055000a))) (q (q (w 0x3c41240038002 0x86010808e800f 0x1402a80470006 0x6ca001c001043e) (w 0xeac18a8319040a 0x1b54001402585c6 0x11c00280010042 0x1b6c000c21f00aa)) (q (w 0x610f800102f2 0x2032001c2f309cd 0x1ad4002c00f002a 0x11e00a87f88043) (w 0x15626284bd172d 0x3c00a80131029 0x4036886680d3 0x30e167899a811f))))) (q (q (q (q (w 0x10c2062c0f31a01 0x3362063c497092a 0xdbc20740d3827a 0x183456f40d5859e) (w 0x180461240fb8106 0x32f4495413f83d2 0x54009800682c3 0x58e00088f8800f)) (q (w 0x18040f3862b0b7d 0x7a45fd835a82f3 0x62609d88c28307 0x3dc45183b9064a) (w 0x18041e781831226 0x96a0b1c163059e 0x90c32e83e100ae 0x58c680418f82f2))) (q (q (w 0x1e412141639282 0x2e2c1e4419f87fe 0x69e1b086a4834b 0x72e00780150fd1) (w 0xf240cc83350d49 0x228c1b98573146a 0x66607081d301ee 0xf3c1e483a50d49)) (q (w 0x11543528948839f 0x74e0e781d186c2 0x2d605a8cdd0365 0x75647d80f310d5) (w 0x81643180f31151 0x111a111c13b165d 0x17cc4a742278102 0x3c0098046848f)))) (q (q (q (w 0x58e48c8162808f 0x1262124c531087d 0x189c2df424f8506 0x31b2131c60104b7) (w 0x2aac449426d86f2 0x3ee29880fa850f 0x23e2148c209047d 0x138c07083e1027e)) (q (w 0x1a2c40d89d109ca 0x3dc434413f8002 0xe22157ca6d10c2 0x2744272891301ee) (w 0x58c2bd868b1036 0x7a4537413f827e 0x2902177c37902c7 0x15ec42c430f89be))) (q (q (w 0x4fc195c553064f 0x1ad403d87e8866b 0x546298859f02a2 0x1fda123c1e9048d) (w 0x14ec11143438db6 0x4a459742238ab6 0x9721c4c13f0a76 0x8f41d0c2b9058a)) (q (w 0x4d437243b38c1a 0x34c17c84e7004e 0x208c37a813d05ae 0xbf21dcc81b13a2) (w 0x139a1dec14b077a 0x161c23b87f319b2 0x1f921ebc53b165e 0xf5c05287eb0772))))))) (q (q (q (q (q (q (w 0xee640d89d1027a 0x24c21f3c73303c1 0xf5a21fc81d196e 0x31c21d84310082) (w 0x20843da881b13a2 0xbdc1f283a28083 0x116c09c826b09ce 0x1b7a1d1c9c70b06)) (q (w 0xd541f343d7804e 0xf9460089e90dc2 0x208c37a804109c2 0x41c59784950d16) (w 0xf9e2ac853b0616 0x116c35b80d305ed 0x41c16b853b0b06 0x1a2c41186f50616))) (q (q (w 0xebc12e44478ab2 0xc541ba84518762 0x32bc4c985cf03ea 0x125c24e85831186) (w 0x32dc4b8445785c6 0x335c4c9445993ba 0x4fc2ae807e88f7 0xf9c22c407f990a)) (q (w 0x244c09e8447026a 0x447c894118e6 0x220c09f855d1146 0x1fe36d807f025e) (w 0x266a1f3c373039d 0x230c0d281a7834e 0x447c89410252 0x220c495807f134a)))) (q (q (q (w 0x254c23b84e6888f 0x5f450b845701c2 0x447c813f0a76 0x115e03f89a512be) (w 0x173c101824f02c5 0x32bc37189930e82 0x12740968123003e 0xe24273814b092e)) (q (w 0x228c2ad80ed038a 0x447c82e308ae 0x1c7c495807f134a 0x1ffc40d89d11046) (w 0x220c223868b1032 0xef2101c13f12be 0x1fc4b5801f004e 0x257c41186f50e3e))) (q (q (w 0x206c4e880f309ce 0x2f4046424f8d16 0xe0c0c583c104ce 0x1bfc390831f02ca) (w 0x264c3728685041e 0x52c17e85c9003e 0xd3416a866305b2 0x48c1278d3d038a)) (q (w 0xe2424b849d025a 0x3cc09484e708ee 0x27443ff82031226 0x1e6438f86f50e52) (w 0x1a2c411881b1032 0x4fc29d8883088e 0x24ac4af800111f2 0x24ac0e98940811b))))) (q (q (q (q (w 0x2a8c0a189b4817b 0x24ac00088f90aa6 0x62e09f807f134a 0x156c1a683a30341) (w 0x11dc02084588343 0x257c29d8b7908ea 0x11d423b8c2e8407 0x6844af895308b2)) (q (w 0x14ec2a9857b0406 0x274441186f5028a 0x1a2c41087b51036 0x23405e818b1226) (w 0x447c807f134a 0x138414540bd827e 0x154c22c804107c2 0x125441186f512be))) (q (q (w 0x244c34580bd0b06 0x1fc4d2808d0316 0x10609f800111f2 0x88a046c37918dd) (w 0x4fc04688a312be 0x23e403f89a5066a 0x98a05ec0410002 0x31c0c5c3e103d2)) (q (w 0x20843da80bd08b2 0x269400088f90d16 0xe1205ec33500fe 0xbdc4a080c7867e) (w 0x230c1dc80f71a7a 0xb5c41186f50276 0x10405e89130d16 0x10609f895f00fe)))) (q (q (q (w 0x35a03fc0271485 0x9c14440bd81f2 0x54009801681af 0x9d4363413f801e) (w 0x80e55f886a8343 0x1e403785df0fed 0xae411c4223829e 0x82624c82ff0412)) (q (w 0x196a11cc1670545 0xa127c4cd0c1a 0xe2ab840306b2 0x35e27380d705f1) (w 0x233417c802702a9 0x1a6c332415587aa 0x10b427183591a6e 0xbac65743358806))) (q (q (w 0x34221c4c7f7126e 0xbdc273802704ca 0x4d437a89d113d2 0x72a132c8231036) (w 0x32e44b741cb8026 0xee600980048747 0x228a1dec3a504b9 0x8c45cd43d59586)) (q (w 0x2dfc103835b0602 0x244c17181291186 0x23e4441812f1256 0x8c42dd44478002) (w 0xc641e28669046a 0x55445182d506be 0x208c37a8b730aaa 0x2e2c40c89ad09fe)))))) (q (q (q (q (q (w 0x206c4e884e707c2 0x81c06280f30d16 0x111c09488c316fe 0x104441812f1256) (w 0x6920aac00111f2 0x81c0aa89a508aa 0x24ac09488c316fe 0x447c8883025e)) (q (w 0x35446141559282 0x244c1cf892b0276 0x6964a0800111f2 0x8c6200840708f5) (w 0x1f6211ac00111f2 0x24ac11a84ff048a 0x3e43728334846b 0x4d409e82d712be))) (q (q (w 0x26b427f881b13a2 0x116411a868b1032 0x23e40aa8041034a 0x15541ac42458002) (w 0x13fc12284e709ca 0x206c40c89d1135a 0x257c11a868b026a 0x55402081a508b2)) (q (w 0x9920aac00111f2 0x24ac16b868b027a 0x5544d2819903a6 0x447c8941034a) (w 0x2634489415592be 0x3220ccc92b11f2 0xd442678081015a 0x32f40b1885f032a)))) (q (q (q (w 0x290c00f814b0392 0x139c27284770aaa 0x4b456188a30332 0x101c4b881291186) (w 0x244c1718caf1326 0x4bc495800111f2 0x274440c89ad09fe 0x1a2c411871f1036)) (q (w 0x206020895f02aa 0x228a0ccc01f1485 0x69607080ed142e 0x7142ab81990295) (w 0x139423b82ef1146 0x2044d281a509ce 0x244c1718caf1326 0x24ac4af800111f2))) (q (q (w 0x1c7c020812d025e 0x26b440d89d11046 0x2060aa868b1032 0x724303822710bd) (w 0xa241f0801f0296 0x10044a9853900aa 0x139c118897108ee 0x447c812f1256)) (q (w 0x13fc206812301e6 0x204062895f0db6 0x206c4e88819135a 0x4b434588230e3e) (w 0x156020888302aa 0xd342ab807f05f9 0x104096895f00aa 0x20644d688230dea))))) (q (q (q (q (w 0x3cc27380c508ee 0x1a2c40d89d10102 0x100423d81551106 0x1a2c40c89ad09fe) (w 0x104441812f1256 0x55202ac00111f2 0x116447c407f8db6 0x91a040c0550002)) (q (w 0x206c4e884e307c2 0x23e404084071326 0x20644d684ff0002 0x228a0ccc0410d16) (w 0x100c0cc82f3011a 0x4f44d684ff0102 0x257c020868b1032 0x269400088f900aa))) (q (q (w 0x23e4070816100fe 0x91c4c9407f8002 0x13fc1f08081080e 0x20644e889ad09ce) (w 0x23e4020868b1036 0x23e203fc07f0002 0x15407080011556 0x23631386b280ab)) (q (w 0x26942b9899311f2 0x1544b884070db6 0x13fc07b88a30002 0x5543458819135a) (w 0x15603f89130082 0x17cc2d68a6113d1 0x101c11889931256 0x15427383e10102)))) (q (q (q (w 0x1bd44e889ad09fe 0x1a2c411881b1032 0x10447c807f1226 0x303460540418002) (w 0x446f808f0a62 0x3845908c1680ab 0x24203fc0410002 0x116c01288e1027a)) (q (w 0x15ec2c2857d114e 0x424590402591ca 0xc2aa888711ee 0x303c470813506b2) (w 0xf9401284ff008a 0x1fc27384e508ee 0x26b402a88e91a6a 0x1a2c40d881913a2))) (q (q (w 0x239404788e311be 0x331a012c0410002 0x1b540204055841e 0x206599888080ff) (w 0xc52048cb331251 0x12640aac2070762 0xaba0cccba502c3 0x69626f80e11092)) (q (w 0x2420d3c1a7039d 0x24603f8025073e 0x1fc048812f0101 0xcf412e4081804a) (w 0xc543fb820701b2 0x794228814313fe 0x6641718a6f129a 0x4a4456409182c2)))))))) (q (q (w 0x245403f893f0122 0x94040886d025e 0x69c09488a88103 0x4bc47d807f1222) (w 0x9404088fd10d2 0xbcc37782848103 0x2ccc06a8afc8123 0x356012807f09f6)) (q (w 0x24607a80e70121 0xb942e183a118ad 0x8240f483010ce6 0x3f408687f700de) (w 0x35403f893f0446 0x6ac081004a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,462801633169899980844313658383171229728774),(2,8043708269823003770934),(3,981897982156111924),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(16,65894168835873787528790070),(17,13490135188),(18,415984427117109280720772661300),(20,8117540273316345094277),(32,4649124500410815144021),(35,1135026966690889852),(40,1035941177416278159),(42,1040435979809603753),(52,1035947774888738918),(54,6198651001501764984857),(63,4612231012263396040789),(64,376370345859977111924000686132),(70,1139537714083078301),(71,6198790622437203173461),(72,56494339979131811298532873379673972742),(82,1567320846287626268),(83,1860040526267899959),(85,8121049153),(90,67103426701360601070977159),(94,25691666153878105129918470),(97,106115154387103),(98,4464580490782197587993),(99,12953313341),(104,1044953874296258756),(105,123615875171906914477318165),(106,3671415751790830979205781848064052),(107,56498437013488419091379021872351035398),(125,110514073313433),(128,3523920656794282556890347415876190471410974748),(131,1491011),(137,16712007895),(138,990910679572783237),(140,76170185763930494244798588),(142,954848893111279751),(159,981897982155915292),(161,1139548706716352681),(163,1139531664151527452),(168,4503239691521829918241026632466472),(170,100617059377311),(174,15839584452),(175,2150128559605231334346751075393563),(177,103366375415977),(185,138003609223383),(186,139103120851101),(187,138551351042169),(188,13154754729),(189,139102718107836),(191,918828891648401543),(193,1044941229107093673),(194,108202919607636518030991401),(195,1040450274668888260),(196,86869875023927),(197,139100369002565),(199,39216931830490251544090997950362853449),(207,4706043976286440924873786215661721),(208,1139540462862180517),(209,999904675224879128),(210,5132063715086637230244165755510805),(211,1139516820879122591),(229,981897982156013608),(231,106115490046121),(232,1139516821281890473),(233,139101174423721),(234,6715425574331791884309),(235,139101979811997),(236,954875284611965093),(240,1315075283132653572),(241,1315079681447600132),(246,99517413433477),(255,2150190453584585897409895756611588),(257,6715317487940734992405),(258,6641539518845151330325),(265,104465886994567),(272,11363487112520941248532),(273,7084364968756023296064),(274,3456788386828373837507289138230258900228161540),(284,8191345248066774139027),(292,110514207531161),(293,8191345280504581963935),(294,1139534963693428900),(295,130855374028969),(296,98964167204916),(299,3991977687542609296293890848450006720660520964),(301,139103791775908),(302,12483674284),(305,139101375635620),(309,144295509982560145972425375716587975385094),(310,1139510222869733524),(323,6235702142578270470172),(325,11364333881070241357844),(326,85770027671580),(327,118761216073925),(328,8560077473055761301639),(329,106115691282591),(337,8191345248066774188180),(343,810733705034899477),(345,127006345191596),(355,106115355779217),(357,936843839980814476),(368,138004548878532),(376,99135754523020228232028167),(390,3763581683684949934084),(391,9150584980637855449173),(394,12752183462),(398,135252682399925),(401,1107986125795090580),(402,106114684543133),(403,8117252006102392561749),(404,139100905914525),(405,5608355186195659677781),(406,59489240672820323180530519413730222121),(412,70126220906302428560302276),(413,1108009767241474203),(417,7084207323526202368121),(420,98967322140813),(424,103915996954781),(425,11363433064927097757716),(428,2150158273491421285300415744196626),(429,106115557138606),(431,106115557081245),(439,12953493677),(442,100617462063261),(450,12953551007),(451,14899814553),(452,58035191611015191245668416),(453,100059920719903),(455,139101711081625),(463,12953510069),(464,12483698857),(465,1135000025098584136),(467,105015844151461),(470,119307280253000),(473,7416428880081804624008),(476,981897982156128310),(478,869299743725306028),(479,12953551031),(481,139104060186781),(483,106115489849489),(488,80273342496835),(490,12544488600941986750489),(491,22972247214609229150306310),(492,108311694327940),(493,109411205955716),(494,116008275722372),(495,124804368744580),(499,1139516820879122589),(500,1459212463857246212),(501,972894631594926281),(511,954875284611965060),(517,32039854998555396720312336),(519,106114684649631),(520,12027736550504854511622),(528,1878068121399910453),(530,963883583378350214),(531,1035941177416278150),(532,1035945575865442438),(534,119688268305299409180672066),(537,14765719757),(543,864784047455928384),(552,105015642783903),(553,9335052421364883832860),(554,139101174472878),(557,15053020595190753755202),(559,112709740839044),(561,8707908162161353261224),(562,113809252466820),(564,118761551241363),(565,120406322233476),(566,76170517971993845298725020),(567,27381252195),(588,139100905971886),(591,1107991073731813524),(593,14765719759),(594,1062977070844739758),(595,106115624247441),(622,981902380739747986),(628,227806659411204209047674978316),(642,122060287959238),(645,14430101705),(649,16711868629),(654,16711868617),(656,16711868569),(670,106115490046097),(671,1139531664621707438),(673,118210252169394),(677,16980082875),(691,16980336853),(698,139102516584605),(703,76473634933671682308096188),(718,120960709157065),(725,815235655193903188),(728,1139547609419448501),(730,981897982156251301),(737,1139548157161939118),(739,959366238379032733),(744,1062976519612530855),(749,1071984270166769830),(751,99517144965267),(762,136905708331224),(769,20737630312),(772,16711876809),(775,136903694819497),(776,130857722839185),(781,119860794556553),(782,959367336615452819),(783,12953534641),(784,14647106643980540067844),(786,200118431744044),(799,16980123831),(800,110514207752345),(801,12953510045),(805,131407076245678),(815,8043748802220925706372),(818,229256362475570),(841,120960574963913),(843,118210990121095),(846,7121303503347090104497),(849,1139548159443722414),(850,106115355779241),(854,138555311210682),(857,9335115477817450897565),(866,119860794368133),(868,990909030104211609),(880,1751936540138848260),(882,1787965337157812228),(883,106115489980583),(884,71939646596761015184359593),(885,1823994134176776196),(887,1842008532686258180),(888,945855437886095507),(889,1337598229742911508),(890,3547445),(898,110511187460241),(899,3547409),(906,689132665060360244),(910,3514649),(911,3547417),(914,3416349),(915,1108003719927292057),(916,3547421),(917,3547423),(923,3252517),(935,3481897),(936,89464348038150891925479432),(937,3547433),(938,1139548706716426412),(942,1819512527466643500),(948,120960709206217),(950,2531609),(951,3121461),(955,3383607),(958,3547447),(959,117111478493331),(962,93090719443434730103742484),(964,74357498236005667501957255),(965,9335178522162235408436),(967,139103791849648),(968,2629943),(969,11400380605617169367072),(972,3547457),(973,1107991623487602860),(975,3252549),(979,139100838879413),(980,3252551),(985,3481929),(986,3514697),(990,14610298737421724516418),(994,4464580486932766040089),(998,954875284611965065),(999,12581242475300793319484),(1001,3514709),(1003,3468379745758919294996),(1006,3514711),(1009,80273342496875),(1015,83571004416024),(1016,900800198816596040),(1018,954843394345042004),(1019,864771401797632064),(1020,1134987379439861884),(1021,80273342496894),(1022,963850593599782998),(1023,3383655),(1025,3481959),(1026,139102986444981),(1027,14899937425),(1028,2990405),(1030,819735405523927094),(1032,14899937487),(1033,2941271),(1034,1035908187637710950),(1035,684627416702812184),(1043,981897982155816976),(1044,127007083143303),(1045,51177427936563469212387987541813526534),(1046,972894631460675720),(1047,14295834760),(1048,3416445),(1049,1117012568181407864),(1050,999903583431549085),(1052,3383679),(1053,13490135173),(1059,1139538264241643693),(1064,8560329705973257527462),(1065,900803498021822473),(1074,1040449724912705683),(1079,118211795869897),(1080,40878466961410820634091620507504132230),(1086,17613609726801645310645872814238875652),(1090,16980312269),(1095,9335115471769868869828),(1096,76472675594872015193186460),(1106,16980344893),(1112,711649014467035166),(1122,122060086575261),(1123,1139529467276435661),(1124,968374537145360519),(1125,127005338443912),(1126,4464580473187864035348),(1128,1108012515215138985),(1131,74960817064825511073480744),(1132,16980025501),(1133,1035937876733272169),(1134,1535760461839237140),(1139,544992735221284884),(1143,76473782525558394936655892),(1145,1842020080779730948),(1151,1139532214645030940),(1163,136905708208297),(1164,16912425025),(1174,990909029500231833),(1175,122060556402895),(1185,139101979844796),(1187,1139538264241610925),(1190,103366241173637),(1192,229253879201812),(1193,307041169708493860410606764060),(1196,1116972980930379896),(1198,262463237744594295481530785796),(1200,1130538760897487046),(1229,106115154444447),(1231,139101174407344),(1235,138550545686580),(1236,11363577188362450542617),(1238,3383639),(1239,12654934849062871531528),(1240,3456788386828252150479121184780894575161032708),(1241,1071984270166614182),(1242,16980590812),(1243,16980345051),(1244,66498963570875804693971084),(1245,7969952822025367494789),(1246,11363464594523139842073),(1247,981885336094474395),(1248,130304208502836),(1249,139104798736604),(1250,119305065267224),(1251,67),(1252,136904835055688),(1254,2548021),(1255,1121524414615560345),(1256,3416405),(1257,1049444274347180072),(1258,1049422284114690072),(1259,1062973770363863209),(1260,74357498236005668642955430),(1261,864791189852258329),(1263,999917878962102407),(1266,12953551017),(1267,14765719753),(1268,1387138925356941332),(1269,136905774579798),(1270,9150274193224595308596),(1271,16980345020),(1273,2040023),(1274,139104932593728),(1275,16711876791),(1276,103366241001619),(1277,1139548159443738805),(1278,3088693),(1279,104465886945415),(1280,139104999612573),(1281,136902083395648),(1282,9335025395928627650708),(1285,3416373),(1286,16980222140),(1287,139101979771037),(1288,995412079304810661),(1289,3136252766445698842644),(1290,3136252767545411797012),(1292,74357719601440902302261449),(1293,7121280982050014674960),(1294,990910679237648543),(1295,118761685827743),(1296,139104194724048),(1297,972895729294188679),(1298,1139532766012637389),(1299,139104194724016),(1300,131407076188334),(1302,1139532211960381464),(1303,12953567401),(1304,1139538263033618601),(1305,118209782366374),(1306,139101174366365),(1307,972894631594893460),(1308,11437553318590417354790),(1309,9335174025162765533384),(1310,1044959372659728548),(1311,9076816018191838306482),(1312,9150584980637855940760),(1314,103366375415981),(1316,1387141674270367780),(1317,1139538264241840324),(1319,1396149973036736550),(1322,9224412492627606724791),(1323,154487558414356),(1325,10920940888539839766533),(1326,11437553318590417379366),(1327,37726427255218218923819748748294928732881879736326),(1329,16712007911),(1330,886458763938104537795170590758),(1332,127558517104836),(1334,810733700538114069),(1335,103366375415972),(1336,15975348768584749072392),(1338,11363577185613537116185),(1339,886458763716739078921877053478),(1340,99135754459968184181399577),(1343,139103792021668),(1344,7379400237759766667285),(1345,99517749108884),(1347,180875367579668),(1348,1139538264241578148),(1349,108202919607636519910301769),(1350,1878070870179274802),(1351,9224227824150620070042),(1352,819741999438938137),(1353,1044959372659425413),(1354,10330415389651463372805),(1355,7674638263315883761806),(1356,84930433299070833855250452),(1357,1139514621720789020),(1358,4464580466589988864008),(1359,2040021),(1360,28318010464897041616724961652640845537419431395334),(1361,139102986346669),(1362,999917878962200759),(1363,10268868617),(1364,113260906021007),(1365,110512261243028),(1366,76169411045732989051043988),(1367,99517748904069),(1368,16712007881),(1369,89464347903039054343880729),(1370,2040009),(1371,7748766872050519959116362566647870),(1372,2040054),(1373,2039991),(1376,1531292598487195668),(1377,1531292598487195673),(1378,139100369068205),(1380,12953567407),(1381,16712122581),(1382,2040039),(1383,105565935476894),(1384,12953567405),(1385,1040451924943102153),(1386,1108004270018969747),(1387,1116958684661604383),(1388,869298644079460476),(1389,1107994922022486151),(1390,314470321470415540720478142508),(1391,1044953874296242312),(1392,1071984270166646959),(1393,118758464233607),(1394,2040024),(1395,2039961),(1397,139102718107849),(1399,118761685909663),(1400,14497276111),(1401,122060489293981),(1402,120411020517533),(1403,8597155632980245651604),(1404,136904633532440),(1405,14765719633),(1406,1135024764445753439),(1407,16711999704),(1408,14496768133),(1409,106115624198311),(1411,27716837426),(1413,1134990677504892952),(1415,135254830145749),(1416,127006345191605),(1417,138548666638360),(1418,1035937873579024425),(1419,16980590780),(1420,14429659272),(1421,1135023662853726292),(1422,544755279439118144215819878532),(1423,138550679904310),(1424,139101174407316),(1425,841874186793285181288087486549),(1426,9076843046387410083975),(1428,104464276111455),(1429,954862087519248519),(1430,124807187701924),(1432,131404593086639),(1433,139101174407337),(1434,120411020517574),(1435,129756332302511),(1436,127008023036070),(1437,99135754491495030840434705),(1438,138004548583588),(1439,138546988916843),(1440,117108257128581),(1441,999903582626242705),(1443,1116998269227999352),(1444,15839338672),(1445,136347831435329),(1446,135252212621487),(1449,31435207585274149434720264),(1450,99517748945029),(1451,122058073039007),(1452,104465887010991),(1453,136352327770232),(1455,12544200348019940556805),(1457,16711606425),(1458,1139529467276443796),(1459,12953510063),(1464,1135006070667681844),(1465,1531292598487392285),(1466,1135011022027219100),(1467,1108016365787996358),(1469,1112507869511753861),(1470,1540287703718486089),(1471,106115154362527),(1473,1139540462862368932),(1474,1035927980457377879),(1475,136901949841589),(1476,16712007863),(1477,869299739899117598),(1478,229254349103124),(1480,139102986404027),(1481,108202698242201285109932073),(1482,981897982156210240),(1483,119860593524862),(1484,186931808477204),(1486,3136252770294190981140),(1488,10921215642751927107592),(1491,1139542110049312935),(1492,886458763716739087169086742566),(1496,1139511323186667673),(1497,869298644079050780),(1499,1697874653382606856),(1501,9335043399330074755220),(1502,99135754491495030974652441),(1503,108312969494662),(1504,10330505466592283009044),(1506,118210252169397),(1507,3456788386828252150479121295447848218536230916),(1508,106114751381520),(1509,990910679572709523),(1512,9076843046387410460847),(1513,981902380337037398),(1514,999917878962176183),(1515,959372835784401053),(1516,89464348038150891455676424),(1517,9335183041156771053688),(1518,106115624304785),(1520,76473708657583836319948920),(1521,139104060145851),(1526,8560262142083443769477),(1527,7969952822025031950483),(1528,1040453574210543748),(1529,2941209),(1530,936844940431990924),(1532,963857187447693337),(1534,103366643851433),(1537,62871669684270893469147278),(1538,118761148981407),(1539,986375739904491654),(1540,1035950524204638342),(1544,4300366066397728973297321344311428),(1545,534854177419232223888875397264),(1546,16712007833),(1548,74357424381469331744686217),(1550,127557309145264),(1551,7785431306752970793092),(1552,1035950523265114246),(1553,74357424381469331744686214),(1556,135805256892580),(1557,67102983902949884914958470),(1558,127558516908205),(1560,129757943226532),(1561,118759403757715),(1562,89464347903039054343864345),(1563,262470492369526738817313349636),(1564,16980582620),(1567,139104060350652),(1568,129757942980784),(1570,14899929289),(1571,1531276106215890964),(1572,16711606441),(1575,3088695),(1576,990910679573217413),(1577,122060287893649),(1580,815248300920062088),(1581,16712122473),(1582,139104999669917),(1583,136904097628361),(1585,1535760461839351828),(1586,10268770325),(1587,14899970193),(1588,16711876777),(1589,1062977069301235887),(1592,118760745934983),(1595,999917878425141407),(1596,10921224649951651635208),(1597,11363577188362316300317),(1598,1108004270019068111),(1599,1108007568822436055),(1600,1040450275608510662),(1601,8560239617486827618436),(1603,169880721203220),(1604,139101174309021),(1605,972894631594926276),(1606,16711360660),(1607,4501446939737518915604),(1608,972894631594926228),(1609,136905708183705),(1610,15680200877151237996552),(1611,14899847325),(1613,1387141674270367764),(1614,8560081976655523029127),(1615,139102651064516),(1616,8560262141533687939208),(1617,206716306792489),(1618,92919001415815),(1619,22885113960),(1620,968378385771675814),(1621,135254091743415),(1622,1139529467276443844),(1623,127005875388585),(1624,999917878961578119),(1626,954875284611965077),(1627,118760746066073),(1628,13490266265),(1631,981901280825409620),(1634,1022438075987951764),(1635,1040435979809603750),(1636,589329584920792349826102902918),(1637,887308094182588581),(1638,71335183664430754255143077),(1639,8707908162161957306536),(1641,16980287676),(1642,7261830578286269596025549368918022),(1643,127006882062505),(1644,15089819494550180372486),(1645,981897982155882520),(1651,792726454291046533),(1653,9076870067985174569126),(1655,1107989974488637606),(1656,16712122537),(1657,16711491737),(1658,10330307299411780313096),(1659,71335183682455599869984942),(1661,1071984268623061157),(1662,16980566204),(1663,139104999710901),(1664,544992735691186196),(1665,1067469673342738564),(1667,14765695177),(1668,19948899517284195091136516),(1669,16711852215),(1670,36573843430014714292641833),(1671,972870438513442949),(1672,136904767946806),(1673,14765596825),(1674,136905774579814),(1675,1139541563179376841),(1677,130857722839209),(1678,999917878961954963),(1679,139102181204144),(1680,139103791816880),(1681,70125113921483229197443096),(1682,139104060407987),(1683,954848886466486293),(1684,524933729228546680282906247193),(1685,120960709165209),(1686,1067474069576982676),(1687,116010960257179),(1688,14161526967),(1689,67103352950438944727679108),(1690,1540300897388191817),(1692,8560329705974398263431),(1694,11363577191111095369757),(1695,17614096571487847391846150224063021060),(1697,1022421581635739802),(1698,207264116547604),(1699,51177427936563469212387985892277649414),(1700,1072180899449401205105204060198),(1701,16712122521),(1702,36573843430019112808931369),(1703,6004316231099708694555039738429444),(1704,963883583378350217),(1705,118761551470745),(1708,11437445230550093045801),(1710,9076770979996205637767),(1711,38085258972469627871150124),(1714,1878047778421514265),(1715,1040453574210543769),(1716,8117540287059636330629),(1718,810742502202318997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf241e782c10525 0xd84352840e81b3 0x66606c816186e2 0x35447e88a916e2) (w 0x35601280410b0a 0x1fe2104c3a90779 0x316403780790bbe 0x2b6435283cd053a)) (q (w 0x1fc4f2836d06ba 0x88c113c0250102 0x2f8a111c0250102 0x126412083a10c9e) (w 0x84446585f90bb6 0x9244988407126e 0x1bc0c587d70802 0x43403f87f7127e))) (q (q (w 0x89c11180e101fa 0x20606a8081004a 0x346a06ac6010481 0xf3422a82a51382) (w 0x1b5448882cf079e 0x104012808111fa 0x2062988c70804b 0xf94273801b086d)) (q (w 0x62e1f28d3e8037 0x10da111c2390fe1 0x20843da8409007e 0x89e2288314807f) (w 0x1ed440d89d10035 0x11bc546401b9042 0x10436c80248463 0x230431f88ac804b)))) (q (q (q (w 0x24dc0d38990846b 0x19cc3518176848b 0x83c6578b7f062a 0x1b5436c8b57048a) (w 0x173c02180bc848f 0x1ebc4e887ff09ce 0x101c25b84310f62 0x1b2c11a82470b46)) (q (w 0x940a286d90daa 0x154c02085850af6 0x9960cc8914817b 0x1b5448a81991251) (w 0xcac05e88ab0db2 0x91205ec0410b0a 0xa16200840719ae 0x2f4144cca709c5))) (q (q (w 0x53c03c8222817b 0x329455582871166 0x10fa111c0e101ee 0x88c4734287834e) (w 0x154c2c2857b004a 0x10fa05ec041017a 0x2f414442238186 0x22040d3886c817b)) (q (w 0xc9a160c863034f 0x2f61448553017a 0x168a144c1d511cd 0x2a9c21d42ef8982) (w 0x23a401f826b08ea 0x8e4151816b02a2 0x38407b8553110e 0x27443da84e709c6))))) (q (q (q (q (w 0x229c345881b1042 0x405e806d011e 0x15f42c2857b004a 0x20d412e403f8082) (w 0x1b64020406d88a2 0x2cac2288c2a817b 0x134421c8057029e 0x5e42d184b70982)) (q (w 0x9720a8c28516ae 0x7d418a83af02f2 0x1ffc36582470b9e 0x15ec5ab81510f5e) (w 0x5f405e8151850a 0xbb426f807f12a6 0x11dc2a983e1004a 0xf4c02085810afa))) (q (q (w 0x2f41434239807e 0x10411c86d50746 0x1fc05e82348473 0x8e611c80410b0a) (w 0x5e40b38451035d 0xf842d185730ff2 0x8cc1134167994a 0x59c450817904c6)) (q (w 0x5da0b3c07907c2 0x166c22981510c86 0x3dc632815302ce 0x9417684df01c2) (w 0x1fc2bd86d907c2 0x9120a8c03f0082 0x89c15981f50b9e 0x1f2c3ff817908a2)))) (q (q (q (w 0x1b2c142815109ca 0x8e403f83e10db2 0x88a0a8c041007e 0x54602081510db2) (w 0x54403f86d90469 0xc920a8c0410b0a 0x1b641324167859e 0x544455807f1252)) (q (w 0x2a520a8c0410b0a 0x23cc00f80270f0a 0x11dc22d84e1004a 0xf4c02085810afa) (w 0x1a2c41186f50e3e 0x254c05e82c10447 0x16042be858508ee 0x54401f83d30082))) (q (q (w 0x1b640d3422780fe 0x314020858510c6 0x1fc0a88025044e 0x11dc36a8952834f) (w 0x69c43580c50446 0x16042be802502a2 0xfe01f83d30082 0xeac062c4550791)) (q (w 0x2f447088e316ae 0xfc453807f11ee 0x104000857b0b0a 0x24dc1f38990807f) (w 0x13fa05ec20f1132 0x8c44a94151935e 0x88e32188a0834f 0x8ce1c4822783a6)))))) (q (q (q (q (q (w 0x24c20a8c40702a1 0x8cc0a883a303a6 0x2aac0a7805700f2 0x9407080f7194a) (w 0x10436c807f007e 0x1a1446886a282a3 0x5dc49b8acf0286 0xc5411382338db2)) (q (w 0xe2205ec6d9017a 0x89e36c823313fe 0x89c0e98cd71321 0x155c3de86e50032) (w 0x8d409980bd0ab6 0x154c1428403080e 0x11420086d9138e 0xe8c0e9843e8033))) (q (q (w 0x1b640a887d70032 0x6603f803f0082 0x101c49085f90bb5 0x3dc15287d70802) (w 0x246c4458455053a 0x344c51a83cf079a 0x10436c8915059e 0x24a42a9803f004a)) (q (w 0x21b200cc07f0032 0x3cc157888107ce 0x10436c88e705da 0xa2400c807f004a) (w 0x6601282ed0032 0x26d4300862705c1 0x88a099c177017b 0xe941c041518c7e)))) (q (q (q (w 0x7441678179079a 0x4cc0e7815102fa 0x94176804107c2 0x4ce00c855300fe) (w 0xca43c7829b1a2d 0x89e06188c083a3 0x8ce1f080bd1101 0xf8411ac5530179)) (q (w 0x4cc49480190473 0x3224494401980fe 0x23fc05e4133922a 0x3dc36c815102ee) (w 0x329c27184e507c2 0x9400c807f0082 0x24842fc86e882a3 0x246c27f84070802))) (q (q (w 0xa943e5824f135a 0xdc41b0845509ca 0x222c1e783cd01ee 0x1b6448a8133059e) (w 0x1fc00c81511252 0x6601f80250082 0x1b54471863f11ed 0x400c88e10db2)) (q (w 0x1bbc11840198082 0x336a01fc3e50316 0x6644b7407f8b16 0x4ce55588b31262) (w 0x162c0cd848d19b5 0x15cc1e183730b22 0x21b41578881034a 0x4ce070813310c6))))) (q (q (q (q (w 0x2bac0148d2d1639 0x14c438283c30ae6 0x11d422d402986e6 0x62c00d84310dde) (w 0xf5a00dc8210f6a 0x54627382f908ee 0x4cc0d2cd1311d1 0x154c00d8151061e)) (q (w 0xbb4000868909f6 0x1bd41858107027a 0x1b5436c813b13a2 0x206c2c0857d0af6) (w 0x10427e812f026a 0x64345882305ae 0xa447b401b804a 0x23a444381a3011e))) (q (q (w 0x62c07080f70266 0x4bc00d84e309ca 0x15ec2be8581026a 0xbb4000868909f6) (w 0x27441858107027a 0x94345813b1036 0x10436a86d90032 0x10ec23a81a68037)) (q (w 0x34c2708c6500ae 0x1b5441087b505ae 0x274400184071a6a 0x20644d684ff1036) (w 0x41c00d8135027a 0x94020868b0616 0x75c66d40038032 0x220418785910b16)))) (q (q (q (w 0xbb4431886d055e 0x34e30f83ca8053 0xfc27380030051 0x1a2427d8d35080e) (w 0xc2c083813d05ae 0x1b6409d881b13a2 0x13fc09780410daa 0x4d43458819135a)) (q (w 0x154c00c80250036 0xa617681328007 0x41c16b84fb02a2 0x23a01fc9d10616) (w 0x154c001803f034a 0x206c09e80010d12 0x1b64411813b0dea 0x1a2c09780410daa))) (q (q (w 0xe00c8025026a 0x23c47b838f11d1 0x3dc52f8029110e 0x13fc00184e309ca) (w 0x1b6436a801b025e 0x20644e889ad0276 0x1a2c09e81071036 0x9400c830b05ae)) (q (w 0x434484fb0082 0x24e459989988007 0xc47886d90daa 0x2674001890b0002) (w 0x2c1c40c40018006 0xa00cc2d70d16 0x18fc4cc401b8156 0xd5c3e740258daa))))))) (q (q (q (q (q (q (w 0x2672014cb730aba 0x248c00d8939004a 0x600180010032 0xe44f80ed10fd) (w 0x220a00cc52f0c1d 0x111200dc8a301da 0x127a012c4c507de 0xfe1718a830f36)) (q (w 0x10618184991559 0x298a047cd510481 0x79c54440ab8bf6 0x54632385d88267) (w 0x13040d1c5651065 0x6962d285a1192e 0x2f820d3c4d10b4d 0x20ca118c6a70b22))) (q (q (w 0x8c452042458b22 0x8c64d083791402 0x168a123c59105dd 0x192432c424f8902) (w 0x126435e82b904cb 0x189c30085b884d7 0xa1e31a825c850b 0xffa144ca8904b9)) (q (w 0x2cb414442c18906 0x90c14a849917fa 0x235c148423f847e 0xb9c01c83d904ba) (w 0x2cb418085bb1512 0x7a410f8bfd0612 0x1bc3fc42898c0e 0x7a411f429180f2)))) (q (q (q (w 0x16e401c8d02847f 0x19b418282f38b76 0x9d41e7430f8cd2 0x52195c40f064f) (w 0x23f219ac5650ae2 0x8c21c4c88906e6 0x5ac41942318ae6 0x7e00f84e68747)) (q (w 0x11f41dec1eb07fd 0x1afc33785b70b72 0x1ecc21c43c58c0a 0x200c41f8ab687af) (w 0x18ec27f87db0fba 0x2d2a1f3c40d0b02 0x130413544098002 0x10363028d1084d7))) (q (q (w 0x18140f4830f0d1d 0x18040c1443b8032 0x4204893d13ca 0x1e403783de8307) (w 0x177c300823f050a 0x15bc4da440983d2 0xa1401783ff0cde 0x7a4300823f04c6)) (q (w 0x8fe00089a109be 0x189c1b283a11881 0x268411f860d0512 0x68a0c1c1830002) (w 0xfb42df41a38ae2 0x137c21d423f8c52 0x183a0c1c1830513 0x3124487443b8a6a))))) (q (q (q (q (w 0x4bc47d44458002 0x30544348445088f 0x60c000890f0c16 0x111603184388307) (w 0x114e2b1856f000d 0x1b041e486350525 0x23a0b0c16108af 0xba44d984ab0742)) (q (w 0x23e1078caf19ae 0x13fa22cc5810315 0x4bc49444779652 0x125e56d83da88f7) (w 0x424ec6d71341 0x138626483fe899f 0x449e84cf1345 0x14a62038c94899f))) (q (q (w 0x168c0b584c11065 0xc7a151cc970546 0x18040c7453b8762 0xcac44f827d0aba) (w 0xb3c1e78167081e 0x101c66b898e831f 0x1f2c4d684ff0802 0x1506321889f16e6)) (q (w 0x15042aac13b124d 0x268c0c788bf0b0a 0x271465b418f8002 0x40c7896d10fe) (w 0x133c00089a10306 0x20cc0d18432831f 0x6960d2858b0b22 0x266c2a0c12f124d)))) (q (q (q (w 0x4a445f4559859e 0x19722acc5590b07 0x42ac4587898e 0x31240c7c18f099e) (w 0x156636b886c899f 0x33cc2ac86d713b5 0x279a2acc4cf031e 0x4bc49545df8a5e)) (q (w 0x1564307c8830bf7 0x133e0c78cf3099e 0x22042accc4908f5 0x133e267818f19e6) (w 0x218a309c62b0cb9 0x1a8e0b3869b8276 0x1bd42dc81db05f5 0xd5c01487d50c46))) (q (q (w 0x1a8c157886116e6 0xbb4679886b05ae 0x182c34786691892 0x1a6460a888285f7) (w 0x133c0c1860b05f6 0x271463442fb831e 0x1ac60b38a908d47 0x4a42dc832b1155)) (q (w 0x1ac444580290c46 0x60c09782cf0d32 0x1814624868f0cd2 0x133e17d818f099e) (w 0x4bc00cc0191235 0x4bc68846b19892 0xbec0c784cf0c0a 0x63c679888085f7)))))) (q (q (q (q (q (w 0x15640c744cf85f6 0x1a8a0c7c4cf05f6 0x7421b42fb8002 0xd043be87b31362) (w 0x2e743ea87d10696 0xd0616b8a1509ce 0x133e20083e10fad 0x35a2acc02709cd)) (q (w 0x78206bca0b13a2 0x78617b82f90696 0x20ca1a5c3a3035d 0x10c21d1c5630ade) (w 0x5d42d189c5096e 0xd343d9889f0ae6 0x1a8e2738b9d0fa2 0x168460285631065))) (q (q (w 0x1ad64b689c515d6 0x2baa2f0c4250bc1 0x20ca365c96d138a 0x22fa367cc050b16) (w 0x1392368c5850546 0x1f644e884e70472 0x26d42648bda8473 0x42d186dd848e)) (q (w 0x114425981b28dbf 0x189c2608a310ca6 0x15bc371c8330c02 0x161445f86df0ac6) (w 0x249c000857b1346 0x15cc15146df8002 0x15ec07080f7113e 0x63c36f813b117e)))) (q (q (q (w 0x1392151c0010306 0x7843b987d3046a 0x1ad41f286eb0e76 0x22fc15186a307c2) (w 0xb5c09d813d026a 0x87c2bd84fd0dbe 0x40c789570306 0x26d43378284846b)) (q (w 0xa8c0f381428547 0x25b2351c6270d7e 0x9244c784ff080e 0x1f2c2558645135a) (w 0x3dc26084e50ca6 0x158c2b7889f1066 0x189c35185530ae6 0x21fc49380010c02))) (q (q (w 0x1aa41d046df8002 0x189c36e89b50cba 0x1b2c36746ed8c02 0x1ad64b689c50d6a) (w 0x227c07b8c871a79 0x1bb4365c5530ae6 0xb5c09d88bf0d9f 0x63c0c182350dbe)) (q (w 0x74c2aa42358002 0x8d449e8199117e 0x283a11ac001031e 0x162c306883303a2) (w 0x91c0d28a410a6e 0x54412e41a58ae6 0x114418f867705d2 0x137c0d241d18d0a))))) (q (q (q (q (w 0x63c11a814509f6 0x411a85830002 0x130426485b48dbf 0xa8c44880bd0d4e) (w 0xedc17686f7936a 0xfb417086be8df3 0x99c68442e18c66 0x52c17e8191003a)) (q (w 0x1f5438f86f50e52 0x4b437c855309ca 0x255c0c7821f0246 0x7140c1834d01e6) (w 0x8d400086df113e 0x24f40e9818e803b 0x8d42a08001003a 0x33cc43541918002))) (q (q (w 0x99e194857e846b 0x5fa2a0c0e11919 0x1b0c603819706f6 0x319c66d86a702d6) (w 0x21844318573048e 0x336422d84710a82 0x271c07b80e1027a 0x15f42c085850af6)) (q (w 0x3cc0c78c49046a 0x16920bfc1910306 0x15cc04641978a66 0x17145468952811b) (w 0x138c2188ab708ea 0x1ecc401883f14ba 0x1f6c3ee877d13a2 0xf9c27f87df0fb2)))) (q (q (q (w 0x1abc0468879080e 0xe342a08861138e 0x312411a82d702fe 0x3cc07b818f0322) (w 0x15cc35782330306 0x3cc2a080f710c2 0x5fe0c1818f0322 0x15cc0bf85df10e5)) (q (w 0x6440c7854110c2 0x5fe0c180f701e6 0x8ce3058b891241 0x62c1a040ab8156) (w 0x4d427e8341938e 0x60c2c0857d027a 0x171452e447182fe 0x1df441f86650da6))) (q (q (w 0x1f7c3ec87dd0d3e 0x101c1f384ff0682 0x177e67981908b8b 0x64462484710469) (w 0xf842a9828a88e3 0x274436fc4e709ca 0x2a400246f99416 0x3343c785630c8a)) (q (w 0x212c1688c670cb6 0x10dc25b805700c6 0x48c27e818b0862 0x22ac37c87b1025a) (w 0x182c1198b89020e 0x15ec0bf818f0322 0x11c42be85810b0a 0x198c0f040058306)))))))) (q (q (q (q (q (q (q (w 0x1bac39d874719aa 0x1ffc3d9843700ba 0x1f543e587d10dea 0x41a066c18b09ce) (w 0x4b406641e19892 0x87c00284070246 0x6440f0817f0306 0x4bc238857d0b02)) (q (w 0x28b42bf400588e2 0x10045ce833f069a 0x33616b83410316 0x2e7464783e50619) (w 0x283c1238cda8683 0xcfc1a688610ae6 0xd0629c869f0682 0x157c01386e10fc1))) (q (q (w 0x34f417c84e709ca 0x1f7c3ec86f513a2 0x334227840309fe 0x1abc43c867d0682) (w 0x644305817f031e 0x218c16b8135027a 0x4d42e281830276 0x8d416b838d027a)) (q (w 0x7840bf81831892 0x33600285df0322 0xcfc44585730afd 0x1f5437a8b9d1a7a) (w 0x15cc133423589ce 0x156c0b2818c84cf 0x1ca411a82d9186e 0x10041ac84e70faa)))) (q (q (q (w 0x1c8c1a684ff0806 0x7140a5805d0012 0x1f64091812d0e32 0x13a202ec12f0df2) (w 0x1742ab842f0116 0x212c16884d1019e 0x7140a5805700c6 0x2344133888b069a)) (q (w 0x1c643ec84ff0802 0x8cc5c4867d0df2 0x17609781e10c16 0x22e27f86f90fb1) (w 0x334094805d080e 0x6440c78183000a 0xbec0c8400582fe 0x312400c405d800a))) (q (q (w 0x14358805c8033 0x312443540058322 0x14206819080bb 0x59607b88a2819b) (w 0x6440028cf31105 0x172002c0cd025e 0x154c61c405d99e6 0x5fe14983c8819b)) (q (w 0x33c433381610d35 0x176679805d10da 0x31244554161825e 0x274406684e4831f) (w 0x3cc20384ff0fb2 0x16140cc818e819b 0x60c0b08019019a 0x274c5c4401980ba))))) (q (q (q (q (w 0x87c3448019122a 0x584055840d02c2 0x17629a86088033 0x23a2055c1df178d) (w 0x98455040cd956a 0x3564116822b072a 0x55c3bc874d00ae 0xb5c09a813d01ae)) (q (w 0x27144e389d503fa 0x3840a989d482c3 0x271434a80cd02c2 0x3042066c0190d12) (w 0xd841b9840f058e 0x2b9c433416186e2 0x1ffc19684fe831f 0x14fa0f0c777135a))) (q (q (w 0xf3c119c3c9052e 0xbdc272833f0aa6 0x15cc1198324846b 0x1504431886106e6) (w 0x1dac3e5823501ee 0x101c0c7813b03c2 0x33616b8019019a 0x58462e83c71821)) (q (w 0x19f40ab8b01170a 0x352c2998c8d0cce 0x58618582ed09be 0x10ac0b08acd10f1) (w 0x63e1b98c5c82c3 0x1f2c3be80a70155 0x640b040a78faa 0x2ad44b34161819a)))) (q (q (q (w 0x1a244e286910cfa 0x77c18680a68467 0x1f5437a82f705f2 0x58411940a785ae) (w 0xa4c0d740cd819a 0x2ac08082f482c3 0x1d4c37a8d59072a 0x7a080c2d70efa)) (q (w 0x8ac3b982250fa6 0xe5405582f90452 0x35c3bc874d1ab2 0x7e0fe82d7138e) (w 0x2e5420384c51261 0x22b43ef858b09fe 0x169c2bd813b0202 0x23fc29985a10946))) (q (q (w 0x3e407486e10f02 0x280c09e86af01ee 0x33447189c710da 0x162c5ca40d78032) (w 0x154c0bd85a10946 0x22b417b84e5067e 0x78409d876b0f96 0x14cc09a801f080e)) (q (w 0x238c501813d01ae 0x6416b80cd10da 0x33655d886a803f 0x332062cb670189) (w 0x7e00f80cd95ce 0x1744b840d79106 0xf24149818881d3 0xdcc51a86c104e6)))))) (q (q (q (q (q (w 0x199c34088a31256 0x11da080c0f71572 0x1dac1e689ad0532 0xdc422a82f70526) (w 0x4ec4618457067e 0x3454495840705ae 0x3a455c86670d02 0x250400f80d70202)) (q (w 0x33f455c401f803e 0x17f44e0846281af 0xa4a074c37106da 0x4064cf83c9158a) (w 0x2ae433480e901ad 0x27d400f80190d5e 0x30142b18020803f 0x22ac57585a10b4a))) (q (q (w 0x101c079808a8043 0x62a045c12f1236 0x2d4c04585810afa 0x101c033812d0246) (w 0xeac062408b9236 0xf4c0c540c59166 0x3a660288aa81af 0x3a4010858b0771)) (q (w 0x22a010caeb1156 0x22e083812f01e6 0x4a4045852f0041 0x1a0433e812f1242) (w 0x2382010c01f1572 0x7c00c8021025e 0x111a00ccab90d02 0x7c340866719fe)))) (q (q (q (w 0x20aa00cc0191572 0x1a042fd402186a6 0x27d400c801f1572 0x172c18886d28033) (w 0x317a00fc801107a 0x15ec27289690aa6 0x200400f87cb1516 0xb5c21080f7160e)) (q (w 0x7e30b86150c32 0x22e1b685330b61 0x242c045812f10f5 0x248c0c7889b003e) (w 0x19f4340899d1316 0x6449c8ab90cce 0x28ea00fcc5b0033 0x19a42f184df156a))) (q (q (w 0x194a00cc019003e 0xdc44a1401f8c8a 0x16e401d8ccb07fe 0x16b431385ed0b6e) (w 0x3a64a382088117 0xf3a0bdc2ed0115 0x2b82074c3c901d2 0xdc422a82091662)) (q (w 0x22fc2aa85ad01d2 0x3a64b686b50be2 0x10ac0c884df02f5 0x62e09d88be82f7) (w 0x1a740bf818f924e 0xdb44cf83c9158a 0x263c074817b121e 0x176a0bdc0190002))))) (q (q (q (q (w 0x18fc2aa4191852a 0x263a112c6b5117e 0x22a074c01901d2 0x6640c542338856) (w 0xbb431f89270466 0x263c074801909be 0x1c44ac42338032 0xfd40f885ba846b)) (q (w 0x9ce4a183fe84cf 0x16e42db829983e2 0x10ac2f185ad0c4e 0x243c074836d09be) (w 0x5ec00c898f0466 0x16d425f865c81d3 0x16dc353861f07da 0x178c51342338b72))) (q (q (w 0xbee2a5861e85f3 0x191c17c430d879e 0xc341b084550c3e 0x1a9412042f982f6) (w 0x152c3378232861b 0x3102119c627162e 0x189c11983610c3e 0xbe44b3832d8bc6)) (q (w 0xdb414c42f982f6 0x189c04585b90b6e 0xa662f188db0b5a 0x189c0f582730b6d) (w 0xa62139c5ad050a 0xd0626f842b13ca 0xf32159c2090565 0x11543138655054a)))) (q (q (q (w 0x10ac14c8341059e 0x5ec2f184df05f2 0x8cc4b640e981d2 0x5ee00c896d0bfe) (w 0x279417cc23311d1 0x42f380010bc6 0x8921a0c0e902f6 0x1a9469142258032)) (q (w 0x42f1887310ce 0xc34150865487eb 0x348447442a18c4e 0xa8604182a0861b) (w 0x22cc09d81d31235 0x187c18681990542 0xd8422a80010bc6 0x179c1a0836107ea))) (q (q (w 0xfd607482250002 0x187c47c82a112e1 0x115400085e70bc6 0xd041fa888306c2) (w 0x63a112c0e9044a 0x63a150c3bf070a 0xa821a0c2930412 0x187c4cf42a18032)) (q (w 0xd0456443f58a96 0x64150837108aa 0xa842f280008543 0x22fa074c0e9044a) (w 0x17fc11942258756 0xd062668d1e8467 0x5ec201c3610c3e 0x246a0bdc01912da))))))) (q (q (q (q (q (q (w 0x22c4b3440d8466 0x312210c5e7043e 0x4a4097840d0466 0x10841968000818b) (w 0x426f80c506da 0x42f182f8818b 0x4c3f842f9818a 0x1304196c015001e)) (q (w 0x189c4f7865d0ac6 0xbe416782330f1e 0x3a217cc0010bc6 0xbe40bd440d825e) (w 0x187c18642f981d2 0x246a186c0010bc6 0x1086097863f0682 0x1082227c76d05f9))) (q (q (w 0x3141b0830d0d4a 0xc361a08970818b 0x3a40bd80c505f1 0x3a62c88c76818b) (w 0x9cc32a864708a9 0x74c16789210c4e 0xa642f2840d0bc6 0xa8400080c50856)) (q (w 0x19145ca40c589be 0x250c58b86550d4e 0x118c2db827504de 0x24dc31385ad0b72) (w 0x5ee2f1821f0bce 0x40bd843f11c5 0x31400c893d10da 0x158c2b78b9483a7)))) (q (q (q (w 0x152c1d083408543 0x24c4000817b11c6 0xbe60628019127a 0x10ac2f28273126d) (w 0x238c2f184df05f2 0x6449e800102f6 0x6d44564273818a 0xa8409484af0966)) (q (w 0x1aa41978331136a 0xd0426683a10ca6 0x24f400085e30c4e 0x24c40e98019018a) (w 0x24f4000817b11c6 0x74e13980c50032 0x11f424186b31121 0xa142db81eb07fe))) (q (q (w 0x179449b86270b5a 0x5ec47185e30856 0x6449e800103a6 0x292a0bdc0c509be) (w 0x12fc32941d387da 0x1a9c12e8b950c8e 0x9ce3138b170a96 0x194c32a843d0321)) (q (w 0xfb413984990c8e 0x24dc2d688470b6e 0x178c2f585e71262 0x11041d941918c4e) (w 0x24c432a865d174e 0x12641b285e50572 0x19bc2d68b17126e 0x238c0f482630b72))))) (q (q (q (q (w 0x42f186270322 0x5ec00c80c5127a 0x19bc09981428033 0x50e3228b96818b) (w 0x28620bdc07b0469 0x192432941918c8a 0x19a46678b16846b 0x98e2fe86270cce)) (q (w 0x9bc2dc42739572 0xcbc18c42a188c6 0x2c5c2b9827106fa 0x19a43378677136a) (w 0x17fc31383410542 0x9cc00c83b712da 0x4bc35a818a85f3 0xbe613982f9124e))) (q (q (w 0xece16d82d904ad 0x2f4412e440d8cc6 0x10fe33786a90843 0xd6427f812d08b1) (w 0x16e44a181d886b3 0x189c58b866f0b6e 0x18f454544418bfa 0x17b4178898f1056)) (q (w 0x16f42dc83e10bc6 0x1ecc1a982fd03b6 0x1f2c3e886f50ffe 0x3dc1a684e50faa) (w 0x15cc4d18663113e 0x27bc33785530d96 0x644ab8995162e 0x16044a944598c4e)))) (q (q (q (w 0x1f4c27f84e5188e 0xa2c3b58773135a 0x11c635783e107c6 0x16437a82211055) (w 0x11c42738b530faa 0x123c41942218032 0xcc4dc86dd048e 0x189c5c181f3001a)) (q (w 0x91e2b989b50d4e 0x101c27f857b0da1 0x1fac05284ba88e3 0x336403284750f92) (w 0x138c17884370862 0x1f643ed89d10f66 0x38412383e108e2 0x17b44c784070442))) (q (q (w 0x268c33784630bc6 0xdec19489b50506 0x2654357817d0ae6 0x116419f862712ae) (w 0xbe4139890f11ea 0x8862f68c30814b 0x263c2f4840704ad 0x7740ef87ff0442)) (q (w 0xb6447787cb03b6 0x1aec272866305b6 0x255c4ca85530d96 0x91e22c86270032) (w 0x17345a9805f03fd 0x200433182db05b2 0x178c4a88b9d080e 0x8842dc83e1131e)))))) (q (q (q (q (q (w 0xdf412f82751706 0x91c4da866f0d52 0x644ab8995076e 0x3dc22c833f0c4e) (w 0x23d4052890f113e 0xa1a02fc2f904e6 0x15dc35f40a58d52 0x29436341ff8c66)) (q (w 0xdf2052c3290d86 0x85429d4247865e 0x18d40d08a8884af 0x9ce13a85bc8343) (w 0x292143c2d71a79 0x77417a40a58ae6 0x95e342825685b7 0xcf406e854d09b9))) (q (q (w 0x8b206ec2e914aa 0xa9c2f0405980b2 0x2b4a059c0b70166 0x145455240b78a2e) (w 0xbe61718b5485e3 0x2f4211fc5ff047d 0x17dc0c843298d0a 0xcf62f387508323)) (q (w 0x2d21bdc58f1acd 0x17f451d40b58022 0x2ce14f80b286fb 0x23a218c20114ed) (w 0x16bc34a408f8bf2 0x1afc292866b09e2 0x116656586670ad6 0x2d21bdc51b06f5)))) (q (q (q (w 0x19a41be40b588ce 0x11c6215837d9572 0xdf223ac29b04b9 0x18c0a5447789be) (w 0xae432e44bb8392 0x2bac03f43c5878a 0x1fe2b981750946 0x35620bacab510e5)) (q (w 0x2ad41be44c5939a 0x912274c4df09bb 0x15bc37182458b16 0x69437b84fd8ac6) (w 0x17c1db84fb09be 0x249c2c184e90032 0x696274887f025e 0x178c06284fd1369))) (q (q (w 0x13a400c805f003a 0x249c16b86ce803b 0x6402f890f003a 0x133c07d401d89d2) (w 0x8e45be40c58492 0x3144b6808f131e 0x694493858509f6 0x22fc4d1813b00be)) (q (w 0x97200ec4e9003a 0x126421f845101ba 0x16b43428257108e 0x3164c785ed05c6) (w 0x22fc44f86af0461 0x37643f81bf038a 0x2c5c12e866f108d 0x194c14d84990a96))))) (q (q (q (q (w 0x13341a086270bfe 0x2f0447a41a5803a 0x37643f80dd0463 0x137c27d8b7d0189) (w 0x48c1ac84368473 0x31403384070bd2 0x26b43d982390afa 0x4a438b871b117e)) (q (w 0x137c27d88f501ba 0x7400c8957132a 0x6944b689271346 0xe8a062c4e910fe) (w 0x7a40b182a304d6 0x19641d38b5881bb 0x20cc2de84c10c92 0x26d42b7856307fe))) (q (q (w 0xddc5a687550cd2 0xbe43d3849906ca 0x69431380dd018a 0x13a4493801d09be) (w 0x11445a1806c818b 0x314097887e80db 0x191c24c40dd89d2 0xffc26489430ca6)) (q (w 0x16b411085b703e2 0x1f2a11cc6270bda 0x35a1acc7d51a92 0x4d427384e50aae) (w 0x7f409e83e706b2 0x227c4c784070bd2 0x102446c823911ea 0xe3400e899509be)))) (q (q (q (w 0x25b44d18019018a 0x7627480dd034a 0x221a062ca8110e5 0x80a06ec86701da) (w 0x5d20d2c8d91576 0x137c0d2812f08e2 0xdf20d2c05f003a 0x17626f81a500ba)) (q (w 0x20420d2c1651225 0x11c62b783a3048a 0x1684267c4c90489 0x11c623884e98b4e) (w 0x243a27ec2450b45 0x21fc00180f311b2 0x2d5a29ac05d003a 0x1d5424c89b50b2e))) (q (q (w 0x14e61718a830606 0x1f6c3be88031751 0x15f4048453b8fbe 0x4f41ac853b16fa) (w 0x249c1c681fd07ce 0x17a420389a30a72 0x11c446c898f113e 0x38426f805f0472)) (q (w 0x23d44ab8995003a 0x17435a80190856 0x1e9a048c535028a 0x249c329829b0932) (w 0x4ec2ff8341099a 0x19621f3c62712da 0x26d415583a30982 0xc0c19f87550782))))))))) (q (q (q (q (q (q (q (q (w 0x155431382e31506 0x200c41f8ab70c72 0x1f7c3ed87dd0f32 0x263c2f4840716fa) (w 0xe441f3842b0472 0x227c0dd89a30b0a 0x7407084df11b2 0x17404888bf11ea)) (q (w 0x1e2a02ec01900be 0x1abc297868d0cce 0x60c2f182af0ae6 0x17e02e801d01e6) (w 0x137c35789c10789 0x17c15780a50ae6 0x17407981830bc6 0x4ec102405f803a))) (q (q (w 0x1fe157852f00fe 0x1fc05286270789 0x142f18b8903aa 0x642b9805f10f6) (w 0x74157805d09be 0xa2423b805d0876 0x15cc376400580ba 0x1fe2b986a280bf)) (q (w 0x1fc493805f0315 0x7402e80f7113e 0x17e002890f000a 0x17400e80e104d9) (w 0x102402e407f80be 0x17c00e807f0006 0x179c4c94005800a 0x17ac186401d91f2)))) (q (q (q (w 0x42f182a111f2 0x17631385ad000a 0x199c3538191172d 0x1fe21e84e080bf) (w 0xc62048c4bd1439 0x50a052c6690cee 0x17c32986bf0ac6 0x16dc11c83ed099a)) (q (w 0x137c00e85ad00ba 0x189c00280010bc6 0x16b4666822080bb 0x6436c805c80bf) (w 0x133400f405d800a 0x158c2b783ff0b6a 0x16dc0f5808d0dee 0x178c26f85ad0442))) (q (q (w 0x1400c83b70002 0x6d200fc62700ba 0x12cc2a58331095e 0xae41d084510c96) (w 0x13341a08a310ca6 0x220a046c62712e2 0xae451482490252 0x25c426683410ca6)) (q (w 0x179404686271186 0x178c02e801f1326 0x220a046c0050002 0x28a41248183825e) (w 0x13341a086530572 0x179431389711256 0x17400f808d1326 0x1b6400280010bc6))))) (q (q (q (q (w 0x972002c0050032 0x22c200cc4991722 0x3544374401f802a 0x23612c86471196) (w 0x4c00a800f07bd 0x15bc3378b1704d6 0x7a415182850ac6 0x1afa002c05d000a)) (q (w 0x17c4f7405d8d4e 0x28120dac5ed0c4e 0x13e20eac10309ae 0xff45498205806e) (w 0x96616380ca8493 0x9ae2c880af0365 0x9b62b1856f197d 0xa162d685f11479))) (q (q (w 0xa2631983f70b79 0x21c2150c29704b9 0x1c6a151c20f0d0a 0xb6417b430d87ae) (w 0x4c00a83d885b3 0x2a421e2c3fd07ee 0x7dc52743d7825e 0x2a406443e78732)) (q (w 0xff625183c48193 0x541ee83d91959 0x159c2648013001e 0x149c2b585a70946) (w 0x10ee4e786948813 0x17e31385ed00bd 0x97221ec5f9144d 0x9541da44718c8e)))) (q (q (q (w 0x4bc431447784a6 0x46c27b44e18276 0x54007801307ba 0x52a297c633078a) (w 0x113c0a5430d861a 0x2f435383c4889f 0x14b421d4535936a 0x13dc070828a8877)) (q (w 0x14fe25786588a73 0x13da2a0c4c105de 0x9922a6c5bd1ada 0x9961b084550c3e) (w 0x15341e2855f8982 0xdc433786710d4e 0x189c2b58c3f0d7e 0x8c6118896c8acf))) (q (q (w 0x10dc03384091105 0x1bd43da853907c2 0x101c34588231042 0x244c47c899312e2) (w 0x19c434981b511b6 0x21b22bbc56b136a 0xf8421b80670812 0x208437a87b50a72)) (q (w 0x24c4203868b1046 0x1b6447e88e3126e 0x1a4c0da88db0aee 0x14e62b589b50ce2) (w 0x249c1e087911ab1 0x216c18b83910382 0xa5415f8297117e 0x130432c84fd0556)))))) (q (q (q (q (q (w 0x9741e283f70c92 0x243c47a833f0a9a 0x15044194297927a 0xa5c13a82710512) (w 0x1a9c29c89a3131e 0x199c33786710d52 0x26d44f781b51a4a 0x6d62b3856b0c4e)) (q (w 0x192432985b30609 0x19c427b83c50982 0x264c1f08528852f 0x52c1108b830e36) (w 0x19c14b80e105fe 0x25c400c81c50bd6 0x51c4a088f91106 0x1a9c3138d251546))) (q (q (w 0x1a4c36489ef06da 0x51e2b589b50ce2 0x2e0c5ca84ef0945 0x6414b82ff0512) (w 0x349455181470db2 0xdb4353866f0c4e 0x15ac0da89b513de 0xf842f18528828f)) (q (w 0x2e0c2dc871b131e 0x38417f82310442 0x640e28067052e 0x24f444f887f12da) (w 0x1b24349814711ea 0x19bc33886a706da 0x189c4da89ef1a4a 0x6d42ba856b1546)))) (q (q (q (w 0xe84635825c828f 0x189c33786a90266 0x31ac22a41338c02 0x3ac64d41b5859e) (w 0x26d409985348463 0x51e0a382898ad6 0x27da14bc66b09ed 0x14bc44742bf8a5a)) (q (w 0xf721d0c56b078a 0x45433881ff0026 0xf141d08cad03aa 0x11640a341d58ad6) (w 0x7fe2648cbe828f 0x25e200ccaa30031 0x78440c43a186fa 0x78620385eb1946))) (q (q (w 0x24141fac36d07e9 0x25f4475896303c2 0x22a0f0c147000a 0x18fc48e408b8472) (w 0x22c4ba81e10473 0x22e002814712f2 0x24cc0f0c6d912f9 0x51c4bc808b09df)) (q (w 0x157c136408b800a 0x143138c390882 0x22d2294c08b028e 0x14cc43a81b10252) (w 0x98c12383310d1a 0x12cc257849904ba 0x197432982710536 0x11042b9826d0982))))) (q (q (q (q (w 0x22c31385fd1872 0x22e0a380050a52 0x1304136805d197d 0x1804167878f0cba) (w 0x51c04580050c4e 0xe840a3800509de 0x115202ec147000a 0x100c119408b857a)) (q (w 0x25e21d0c05d0363 0xe8449981e1156a 0x17602e8147000a 0x51e065827b1805) (w 0x19bc1b8836d08c5 0x78631389b513de 0x23ca1c4ca9b0711 0x4d4310405b80b6))) (q (q (w 0x3bc07186ee8743 0x3be00783dc81c7 0x100e4c985e512e1 0x110648485e51205) (w 0x1532231c40714f1 0x43c641427384e6 0x13be1f08b82895f 0x14a6226804d0885)) (q (w 0x173a297c7151105 0x2a3a188c7ff0622 0x85c18f4539874a 0x141e65585068a83) (w 0x2cfc36c863f1271 0x157e5db868a8a9b 0x15364f9854d1329 0x13c22b3c64516ed)))) (q (q (q (w 0x15344ce4575878a 0x33ea2a6c9231302 0x94c22e84c70c96 0x7de0fb887c8aef) (w 0x12be27c84af09e1 0x13fa23cc4790c49 0x14c10c4495892a 0x1ae22bfc5d90bae)) (q (w 0x3dc2ae82f70ede 0xd7430f458586ae 0xd761b78385081e 0x16be07b8c6316e5) (w 0x16c60ef83e51425 0x26da14ec29d1605 0x1744b945b38ac6 0x17160e1855e8b6b))) (q (q (w 0x173e0e481bf1089 0x1b1a029c053063d 0x157a2efc62f06e2 0x104c28145e18bd6) (w 0x17e62c682ee8a07 0x140a304c4ab0cb1 0xf72281c58d0a2e 0x140c4ef8d1d17da)) (q (w 0x1a1c28b84bd0826 0x163c2d144138b1a 0x1d3c40f868a897b 0xf6432f81868a07) (w 0x4c00a800f00d2 0x1a1c28446158a2e 0x2f4c0028cbe8c2f 0x18866278a4e8c33))))))) (q (q (q (q (q (q (w 0x18962b9851b1825 0x18be2508013084d 0x162425181ff1a55 0x2e0a0ffc51b0b42) (w 0x76c09f848108fa 0xb5c64d82f501ee 0x1bd44f7833f06e6 0xa64251868b1046)) (q (w 0xa6426488328533 0x16242518d2b0a42 0xa660ff851b0b42 0x18fc14c84c90771) (w 0x16842c48d2b0946 0x132400342998a36 0x128c2c482990773 0x146c3128d2b0b42))) (q (q (w 0x34ac00384cb0c4b 0x146c2d085890946 0x34ca14cc4df0532 0x130c2cc86c50026) (w 0x18ce2b1856f0a36 0x4fc2f580f71a01 0x16341d1832d0396 0x154c290851b0b4a)) (q (w 0x19262b185730ade 0xa6426f86330c49 0x19242c684528c67 0x146c14c86330b4a) (w 0x163462986248533 0xa6428d856b04da 0x189420481fe8c4b 0x520ffc3f50532)))) (q (q (q (w 0x2cac08f8427166a 0x2ccc28d8409087a 0xadc1e682a5146a 0x19bc675429983fe) (w 0xadc1e682a5053a 0x136c4e18c190d7e 0x231c240811f02ae 0x2ccc14c856f1a56)) (q (w 0x7fc15b8a350a36 0x343a14cc51b02a6 0xadc14e829919ce 0x279214cc1ff0a36) (w 0x2bc40ff829908aa 0xf6432041ff8a36 0x3c00a80130cbe 0x16cc0ff8aeb0a16))) (q (q (w 0x163c62241ff8a36 0xa762ff844a8533 0x8c215bc66712c1 0xdc4149423186ae) (w 0x112e1d58542887b 0x150e19683c51915 0x1fea16dc35505b5 0x1448e46258db2)) (q (w 0x449a4633923e 0x197e1af83c88c93 0x33da33ec57d16f9 0x241a346c45d08fa) (w 0x189c110469180ba 0xbc461085088d37 0xbc628a84d30d0e 0x13e234ec5e70d15))))) (q (q (q (q (w 0x11fc2d0469f8ada 0x1a962b085a08d47 0xeac18f46b18b12 0x146c50f46b38d0e) (w 0x39407886ea8d6b 0xf241d383ce8d77 0x1b1628784f0874f 0x2d234fc5270d3d)) (q (w 0x1744d040b58b22 0x13d2365c6d70d93 0x4343fe46cf821e 0x272455846d181fa) (w 0xd5c2d746dd8856 0x244c21d897c8b5f 0x159e20f85668877 0x94c13782790949))) (q (q (w 0x264c68a85f4894b 0x1b8e28989888beb 0x1b8c09789f71255 0x268c21d85251106) (w 0x4bc4f5443b92fa 0x1ba609789888dc7 0x14943478af709a6 0x1bcc11546ed8dc6)) (q (w 0x3842f7899303fa 0x1b8c34786ed0bc6 0x23e403381db05ae 0x17bc685892a8bdf) (w 0x17bc36e89708bdf 0x8122f7c9a31106 0xfc464142058076 0x12962fe84a48dbb)))) (q (q (q (w 0x2dec0f9826f064d 0xc9e176852d1926 0x129236ec6dd146d 0xbb40f9852d15fe) (w 0x164e2c98c7e894b 0x15ac102c2050949 0x14b410244a58a5a 0x16442608196840b)) (q (w 0x8142b48561172e 0x24aa0cbc13b1186 0x35642fa4205857e 0x230c3b5838b0eee) (w 0xd3c26987271492 0x65c4d2898913d6 0x2504102830b094a 0x23e42f7852d064e))) (q (q (w 0xcaa0cbc9a303b6 0x14946344205859a 0x25f421d81971346 0x7ae0f587fa832f) (w 0xafe3cd82e904b9 0xfac2b0850b172d 0x23e2166c51109a6 0x100c2f585ad1a72)) (q (w 0x2e5a193c9710bc6 0x16342c483c51916 0x7ac47c438b89a6 0x7ae4b885eb064e) (w 0xb364be82cd0ed1 0x1d4c11782ab079d 0xc9c411868a864f 0x25046698918864f)))))) (q (q (q (q (q (w 0x23e40f58067064e 0x25f40f4810505fe 0x65c166897103b6 0x100c16b88cc83d7) (w 0x34745f883571256 0x15ac451811b134a 0x244c070838b0ada 0xe2c2d042ff89da)) (q (w 0x7ac01b82ff0a1e 0xb340cb897d1106 0x15842b4862e83d7 0x14145f885a10b4a) (w 0xdc0f585150716 0x16920f5c2cd12fa 0x15842828bf10c5e 0xb3464884f30716))) (q (q (w 0x134c28a84f50076 0xf1217fc97d03d6 0x2fc428485450952 0xec201868309a6) (w 0x7a403388f8864f 0x1ed411884371226 0x1a2c41188210dea 0x269434384011256)) (q (w 0x2d9458785051146 0xf84193838b0ada 0x25f426984f509e6 0x220c166897103d6) (w 0x2f620f5c19705fe 0x35644c942cd80ce 0x25f428781ea85ff 0xc9e033855e83d7)))) (q (q (q (w 0x21421c5c5690865 0xd5c17e43eb8b5a 0xa5c18f443781d6 0x228c0fa82d50ada) (w 0x1bd4115843705ea 0x17ac65188230ea6 0xdc417897100ce 0x23e40f98ccb005a)) (q (w 0xcfc13a8209145e 0x21214bc91303b6 0x1a142d6802d164a 0x178c00e8bdd105e) (w 0x328c3458b8b12e2 0x10dc505881b0252 0x51402e89a503b6 0x2e2a042c8f90616))) (q (q (w 0x9bc1e582f58252 0x15b40cd803703e6 0xc2c1a480851146 0x269414b81cf1226) (w 0x25f41cf898900ba 0x2fba042c1eb032e 0x7ac37441cf89ae 0x572042c0851256)) (q (w 0x742f5897107e2 0x17ac61a4297843e 0xa5e14b88f88877 0x214252c9191281) (w 0x65c0f5898900ba 0x38417e852e810b 0x2462254c08503b6 0x65c0f5898900ba))))) (q (q (q (q (w 0x144601b8d0e89db 0x54a06ac2cf01a9 0x2b8c06a452d8a4e 0x14b407f87fb00de) (w 0x25044be85270a22 0x356042888309da 0x25f42938d531225 0x12a207fc0851106)) (q (w 0x9e41ab82970c06 0xdc08581f31146 0x35407f82ed0a5a 0x1744d280851106) (w 0x25f40cb81eb1312 0x21623983e8806f 0x35634d83bd02b9 0x268a07fc58918fd))) (q (q (w 0xb3c11d41978db6 0x61e20c818683d7 0x1a7a14bc3f30d9d 0x198401443bd8216) (w 0x163c69943e98b5e 0x12a6318858687e7 0x132431486010cb9 0xa9e15380ba89db)) (q (w 0x46a288c2a504b9 0x10cc003452f8016 0x1e2d98af108a6 0x111a1dcc4c10771) (w 0x241c57388691712 0x1442223c5fd13e6 0xcbc32e865b04fa 0x14463488b7088a7)))) (q (q (q (w 0x161e32982bd0c95 0x7da2f7c35f0795 0x161c32e45f585ba 0x180e20081848b0f) (w 0xd7a283c3ab0a0d 0xc961928385057a 0xcec33d854f0d59 0x153e223890e8677)) (q (w 0xbee15e845505f5 0x57222ac6830acd 0x18c61e285678c52 0xa9a329c6870a19) (w 0x35446f42a78966 0x240c22085eb0c4e 0x1a4428b80068883 0xaec05681468d3f))) (q (q (w 0x1ab603d8c1e828f 0x28a22ac5ed08a9 0x108c64046cf84f6 0x1a1c175831a8dc7) (w 0x184616986108ddb 0x1a7c48886d50a9d 0x43e0878d688a9f 0xffa297c0110a5d)) (q (w 0x125201ac035090e 0x9c415044878926 0x2aa40d54271865e 0xa861748169063e) (w 0x241c43b80eb112d 0x11e440480848927 0x11a013c02704d2 0x24604882698b16)))))))) (q (q (q (q (q (q (w 0x2561fc8095091d 0xfe6342841d0f11 0x2b8420ec2a5063d 0xc0a23cc685042a) (w 0x36c58882e3065e 0x19ec19b8b1081b7 0xb8c2d6868501b6 0x854616825c81b7)) (q (w 0xc6a06dc0db0b5a 0x36e34280db05c6 0x7bc2dc827d060d 0x99c1798aae892b) (w 0x5dc4d2469f83e2 0x1b0c16085b68de7 0x11e424c8627087e 0x211c171868507f2))) (q (q (w 0xf642db42c18b5a 0x16b434f82c10c4e 0x25c2160c0db05c6 0x25f223cc8f90bd6) (w 0x1b543fd46c38daa 0x1be636c893e8def 0xe417983f907b1 0x16b40f784950b76)) (q (w 0x214201cc0db05c6 0x16b4342821715b6 0x1b544ac42f385c6 0x1bee3fc8b89092b) (w 0xb0406d82f30ff6 0xb0617185ad0d3e 0x13541e28a690025 0x109418f83370cf6)))) (q (q (q (w 0x30b412e82e30baa 0x1a1416085ad0652 0x12543fc42f38c8a 0xcde10b81f1006e) (w 0x10962dd8a9307b1 0x137c3138b89066d 0xbcc2ee8217084a 0x1a1416085ad01b6)) (q (w 0x85c2128bbf0b6e 0x36c2d682f30bba 0x1092179c6850582 0x175c10b83db03e2) (w 0xb0406d85ad0bb2 0x148c22143378d0a 0xfc41ed85b70c9a 0xcdc17983f904ce))) (q (q (w 0xb0606d85ad0582 0x10fc2eb86fb0285 0x7bc1ed845f08d6 0x19ec06d842503e2) (w 0x16b417182c109a6 0x108c3c442f38d0a 0x191400743378d0a 0x1bea1fcc3d907f6)) (q (w 0x7c422f81430c4e 0x28fc1fc85bb0b6e 0x175c10a803904ba 0x36c17186850bba) (w 0x16b4160833705e6 0x3c51f84208287 0xf6c0f885bb07f6 0x36c17186850072))))) (q (q (q (q (w 0x107c2d6833705e6 0xe62f682c10286 0x36e0f78377060d 0x29120a1c6850a81) (w 0x21da160c20906b6 0x932179c875000a 0xf142db424d83de 0x25e4002898487f3)) (q (w 0xd261a4848e8843 0x33d2080c36d0201 0x284434d442381d6 0x1422212c62702ba) (w 0x23243438caf084e 0x14262998156892b 0x15062b085691065 0x1a14027829f0431))) (q (q (w 0x8662eb85db096a 0x3012136c56b04d9 0x145c0c344b58a62 0xb061d482c0830f) (w 0x118a113c63f044d 0x9c422944638bd2 0x10fe333843e88a7 0x352242c4850d19)) (q (w 0x17a416640d58c4e 0x236129808c859b 0x264207cc0f90b61 0x5e22d8c96f0bca) (w 0x24820bcc1e7033e 0x24420cfc91b0bca 0x12922eac88101e6 0x32e458545dd82ee)))) (q (q (q (w 0x32e4441464d800a 0x1b54494464d8c9a 0x1a36002812f0cf7 0x5dc02ac20900a9) (w 0x1a34194825d05d2 0x42d685e3000a 0x97417480548d3f 0x17ec0cb83291282)) (q (w 0x1a240f3869f134a 0x16b400085e3000a 0x7ac4a040558c9a 0x1410789a5032e) (w 0x42f186890bf6 0x19ea34fc0550c9a 0x1a3432646fb800a 0x7ac0bb468d8d3e))) (q (q (w 0x15434f868d041e 0x15600085e3000a 0x7ae48880f70445 0x88e3148349047d) (w 0x18ac12e820919dd 0x274427383e10b6e 0x7ae00281eb0bc6 0x2bf40e882c90c25)) (q (w 0x1b540f587d909fe 0x13ec1f5840102ee 0xca401c84cd000a 0x16b434280010bc6) (w 0x7ae16482b283a3 0x74426681770ba2 0x5b429c41d1800a 0x5da0b6c6ab06be)))))) (q (q (q (q (q (w 0x140e8862b0566 0x246048859e83a3 0x138c2ea85531a25 0x4d4053434989ce) (w 0x9a41c340a7827a 0xd2405385d5096a 0x23044cc83e107da 0x9a600289110276)) (q (w 0x30142d383350ff1 0x14c441d88291142 0x133405385d501ee 0x15447b81070b82) (w 0x24a409d88c11332 0x1b54002891103a2 0xcd41118090814f 0x190445087f9082a))) (q (q (w 0x3dc298883b1052 0x230448884cd0baa 0x22042988090866b 0x13942a98223025e) (w 0x230413480a7066a 0x1b5447b89290276 0x1542e084cd000a 0x8a048c1d1020e)) (q (w 0x1441487f901fa 0x164420a82188047 0x159a053c4cd0c8a 0x4bc440421987da) (w 0x16b4133802304d3 0x24a404880010bc6 0x8e36a800503a2 0x2e5c05381891255)))) (q (q (q (w 0x1542d680010bc6 0xa542bf40918046 0x16ba053c6570bb2 0x2420c4c8a305ae) (w 0xd5c46e40918432 0x244c0d288a309ca 0x76c2a98571134a 0x2e5c1f6823f0446)) (q (w 0x24401c86850322 0x1542d684cd000a 0x187c30940558046 0x65c4a0816d04ba) (w 0x144d284cd0d12 0x42f185ad0652 0x3102048c02300aa 0xfa44a0862303d6))) (q (q (w 0x244c04888a30db6 0x269400085e30072 0x344a048c0050046 0x183c0b6c3870a8a) (w 0x8e011809100aa 0x744958cb90305 0x1458540558002 0x65e2f389908123)) (q (w 0x24465c86d511ee 0x24601180050002 0x4bc01186fb00a9 0x15601180550122) (w 0x22042f38cb911ed 0x1b5400e40919322 0x1401180910c9a 0x4a446140918002))))) (q (q (q (w 0x7448c89410186 0x8c00280010daa 0x89a00ec09100aa 0x2464002893f0252) (w 0x744c885e711ee 0x1540118001000a 0x1b6c498401d8122 0x13ec047892a8047)) (q (w 0x19ec27d808e80ab 0x9a202ac00500aa 0x1b540bb82cf193a 0x42f18211000a) (w 0x60a048c01d00aa 0x1425282cf193a 0x15404880010bc6 0x23da02ac211003a))) (q (q (w 0x1b54048c96f0bd6 0x4002801d00aa 0x74000805508f2 0x23e415185fa80ab) (w 0x13ec36a89710bd6 0x15400e80010bc6 0x5e412e40c38b5a 0xcbc26084c9011a)) (q (w 0xb3c1e783cd08a6 0x25c444185eb11f2 0x178c48c86d51282 0x426f84fb0186) (w 0x46c01d000a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,9150287705672744869909),(2,16979255381),(3,1139529467410415668),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(12,139102986346670),(13,702645113209921557),(14,110509039476821),(15,65894058146376852752597022),(16,51177427936563469212387985891740778502),(17,900825486979965000),(18,7969916788280344510597),(19,490938544308133925),(20,4612235516961259692061),(26,116561655931021),(27,11073994836),(28,15503646901),(31,135252212621460),(32,58035486812987758201766036),(35,1135026966690889852),(40,1035941177416278159),(41,9076694405056833142919),(42,1040405739078344789),(44,89464347903039054343880711),(45,15089828501748629839881),(46,2072663),(47,1139537712002793640),(52,1035947774888738918),(54,8191178622027521302673),(63,954878033323925636),(64,13490135175),(66,1459212464192790532),(69,139101174472881),(70,1040400241520205909),(71,1040449175090028713),(72,9298059825442387337321),(74,71334740884036637108084869),(82,15235268791),(83,4990062093292194452270971035762856),(85,421971238626495623837783361260723659489286),(89,609136323133382041685091147919),(90,113810125062279),(91,127008291610825),(94,139102986469545),(98,7379400274594278998037),(99,12953313341),(100,7674561686727914750087),(102,16710549528),(104,1044953874296258756),(105,106115624304826),(106,9335092949372880093353),(107,262470492295739760873408970758),(108,106115489931423),(109,1139510223473844372),(110,6198808653876867432469),(113,15089733919008555704326),(116,118761148891295),(119,8043730788922128744582),(124,3136275284443835736069),(125,110514073313433),(127,135254628827351),(128,139101174407327),(131,1491011),(135,8117540287059971874949),(137,16712007895),(138,990910679572783237),(140,76170185763930494244798588),(142,954848893111279751),(153,139105066934441),(159,981897982155915292),(161,1040435979809603719),(163,515044718680813029445344657553),(168,9076843046387410395302),(170,100617059377311),(174,15839584452),(175,2150128559605231334346751075393563),(176,999905231692357786),(177,103366375415977),(178,702630816807034901),(179,106114214781085),(182,14698487961),(185,138003609223383),(186,136899398795288),(187,138551351042169),(188,574468258824028421667058688153),(189,9150490368207477612664),(191,106115489955999),(194,108202919607636518030991401),(195,127008023060676),(196,5755951673275610226741),(197,1116979577060253751),(199,1116992773750194263),(200,1108012517094449353),(203,9298194909241751183401),(204,139101174309023),(207,8486403093895547002934),(208,1139538264241963181),(209,1117014217448464504),(211,14765719697),(216,16980189377),(218,76473265998777012165517481),(229,981897982156013608),(231,972894630655205523),(233,1139538264241840329),(234,76472601843936063990956184),(235,139101979811997),(236,954875284611965093),(240,1139538263839088808),(241,1315079681447600132),(246,99517413433477),(251,2150098843603716459575852614696964),(255,139102650900633),(257,6715317487940734992405),(258,869287647889318033),(260,106115691372716),(265,104465886994567),(268,15503827145),(272,15839584420),(274,9150454360303662465054),(280,11363757329598631878681),(281,139101711376572),(282,1062977069368598703),(284,1139527266909978678),(287,13758963876),(290,1117015316825890936),(291,7084410015749225414812),(292,8560307184677793996933),(293,8191345280504581963935),(294,1139534963693494445),(295,130307027861709),(296,98964167204916),(299,1040432131183337631),(300,7674714831655569309836),(301,139103791775908),(302,12483674284),(305,1139547611499757736),(306,9335115465172194959549),(307,1044959371854258309),(309,113812205461649),(310,139103053660244),(312,12819341489),(313,4787208281858330549579497157853352),(322,127007888842916),(323,11363577191111229612061),(324,16980287657),(325,11364333881070241357844),(326,85770027671580),(327,118761216073925),(328,9297920205609078169724),(329,106115691282591),(331,7969952822025367265413),(332,14430052511),(334,972891882211819656),(336,609128766018722270408799920272),(337,574474002033391393988452622470),(339,131402243891334),(343,810733705034899477),(345,127006546518188),(347,138003206561990),(351,1107991623487570092),(352,106115691372725),(355,106115355779217),(357,936843839980814476),(358,89464311009554755215458329),(364,1387141674538803220),(365,11363757328498919055401),(368,1139538263839187145),(375,14899970255),(376,69521167687169556727668870),(377,1139528367697231896),(378,7121303469255786151961),(380,100617461899397),(381,16980123825),(383,93700237089895309034037289),(390,257515709381291294091886362632),(391,9113736524087724253348),(392,124825649627337669183266871),(394,12752183462),(398,135252682399925),(401,1107986125795090580),(402,12953313437),(403,36573843294895179055702036),(404,1044962122311065775),(405,106114684592287),(406,981897982156275784),(411,8560329705974398378119),(412,70126220906302428560302276),(413,9298267022916855414939),(414,89464975227449398050234376),(416,16980189360),(417,7084207323526202368121),(421,614085362469514625425756889208),(424,103915996954781),(425,11363433064927097757716),(428,103064763508823717417771046),(429,106115557138606),(430,12953493663),(439,12953493677),(442,100617462063261),(445,127008022716569),(446,139104932757704),(450,12953551007),(451,14899814553),(452,1139514613868953628),(453,14497259725),(455,139101711081625),(463,12953510069),(464,1787976885251530756),(465,1139547059999326328),(467,106115490070693),(470,119307280253000),(473,3991977687542609296293890848427492571015880708),(476,119860794654772),(478,117111142981785),(479,12953551031),(481,139104060186781),(482,119861063303365),(483,106115489849489),(488,80273342496835),(490,12544488600941986750489),(491,100066162040857),(492,108311694327940),(493,109411205955716),(494,116008275722372),(495,124804368744580),(499,11437553313092724973609),(500,563009332753899549),(501,1044962120432017574),(505,65289927286993155613835396),(506,16980123829),(508,8707908162163903733966),(510,990911779286196421),(511,954875284611965060),(513,1035937873914699881),(516,16980287641),(517,32039854998555396720312336),(518,487301963811353665401371977905545115148292),(519,106114684649631),(520,12027736550504854511622),(521,1044953324943122615),(526,9076874545193301696678),(528,1139547059529613432),(529,10330415388002196004872),(530,1139537714150539464),(531,1035941177416278150),(532,1035945575865442438),(534,119688268305299409180672066),(536,108210298305266000844955695),(537,14765719757),(539,11363757328497979400217),(541,89464975092337560468619289),(542,1139516821416157343),(543,9335183032362355581100),(544,626461740474014395408354975796),(546,99135754491495030974521361),(547,16711581748),(549,968380035039117471),(551,18135842811238431282331656),(552,105015642783903),(553,127557309030589),(554,15503909071),(555,1139548157631758495),(556,16980582613),(557,15053020595190753755202),(559,112709740839044),(561,99135717629532080812924953),(562,113809252466820),(564,118761551241363),(565,120406322233476),(566,76170517971993845298725020),(567,27381252195),(568,131407143190700),(570,131404123218092),(571,105015575683230),(573,1135007169977704473),(578,8560325190828690899118),(579,188022327484495),(585,7896017197252722999317),(586,534855084482648927519257280681),(587,9076694401208206639236),(588,139100905971886),(590,1135043454063018049),(591,1107991073731813524),(593,14765719759),(595,106115624247441),(596,1044947826982125741),(599,574470677118448066485179187353),(605,10330505479785952739345),(606,120960709165215),(610,11400551742402673942569),(615,1117015317161435256),(622,16980582612),(624,86871619854391),(628,1117013668363755640),(630,13758759081),(631,1139540462862106693),(638,9150575966840859910264),(641,19932323944),(642,122060287959238),(643,74357129233564151250870431),(644,16711360648),(645,14430101705),(648,963869284827602996),(649,16711868629),(654,16711868617),(656,16711868569),(660,8560262142083443753095),(662,14295441556),(663,810733705035423879),(666,1139531666299666601),(669,103669226418631032005124134),(670,106115490046097),(671,1062972121566273712),(672,1117014217918627960),(673,65894427121819315724681288),(677,16980082875),(678,7181353014),(679,110512999227444),(682,1116992771199787039),(684,1531270605033340933),(687,4464580457792821952520),(698,8117549295912521187534),(699,8560325190828959309989),(705,1116979577060253721),(706,37783433354946639397535773),(707,8707908164362255843521),(713,1108005919353659551),(718,120960709157065),(725,815235655193903188),(727,562996686222671901),(728,9298194951023394496617),(729,2072795),(730,139102583947348),(737,1139548157161939118),(738,36573843096727998553006088),(739,959366238379032733),(743,711647910324084761),(746,9297969744653746610197),(749,1071984270166769830),(750,16913006713),(751,139102986444973),(752,36572699452642472715517960),(759,869299193499730077),(762,2150098842696874520912291057254404),(764,14765711567),(765,100064014557209),(769,108206203155103788065808425),(772,1062963875161890992),(776,130857722978449),(778,8043748803320638677094),(779,972895731106496695),(780,9335034403677772824780),(781,119860794556553),(782,959367336615452819),(783,12953534641),(784,1697891148070559782),(786,657599221734514753),(791,8486484173537817460935),(792,1040451374985887949),(793,1139528367697477686),(799,16980123831),(801,12953510045),(804,7896071221203576725568),(805,131407076245678),(809,999917328870719671),(815,106115624190109),(818,229256362475570),(830,12618144960200965808201),(840,139102583685172),(841,120960574963913),(843,118210990121095),(845,16980435108),(846,206716307038249),(849,122060287910093),(850,122060489294037),(854,950370032562618505),(856,120411020517589),(857,7932969247040450379935),(858,118210788843673),(861,14942245541958624911366),(865,116556622143572),(866,990910129817403588),(868,136347764326487),(869,1116962534630023233),(871,918838238302544004),(872,7896021699202881994838),(878,574469468081893935421320233092),(879,12545173217901650812948),(880,1751936540138848260),(881,1040450275608510599),(882,1787965337157812228),(883,106115489980583),(884,117656200339481),(885,1823994134176776196),(886,118209782268051),(887,1842008532686258180),(888,945855437886095507),(889,138551351017593),(890,3547445),(891,657599221734547577),(892,1135012667737473145),(899,3547409),(910,3514649),(911,3547417),(914,3416349),(917,3547423),(923,3252517),(935,3481897),(937,3547433),(942,1819512527466643500),(948,120960709206217),(950,2531609),(955,3383607),(958,3547447),(959,117111478493331),(967,139103791849648),(969,11400380605617169367072),(973,1107991623487602860),(975,3252549),(980,3252551),(985,3481929),(986,3514697),(990,14610298737421724516418),(994,4464580486932766040089),(998,954875284611965065),(1009,80273342496875),(1015,83571004416024),(1016,900800198816596040),(1018,954843394345042004),(1019,864771401797632064),(1020,1134987379439861884),(1022,963850593599782998),(1023,3383655),(1026,139102986444981),(1027,14899937425),(1030,819735405523927094),(1032,14899937487),(1033,2941271),(1034,1035908187637710950),(1035,684627416702812184),(1043,981897982155816976),(1044,127007083143303),(1045,51177427936563469212387987541813526534),(1046,972894631460675720),(1047,14295834760),(1048,3416445),(1049,1117012568181407864),(1052,3383679),(1053,13490135173),(1065,900803498021822473),(1074,1040449724912705683),(1079,118211795869897),(1090,16980312269),(1106,16980344893),(1112,711649014467035166),(1122,122060086575261),(1126,4464580473187864035348),(1132,16980025501),(1133,1035937876733272169),(1151,1139532214645030940),(1163,136905708208297),(1174,990909029500231833),(1175,122060556402895),(1190,103366241173637),(1192,229253879201812),(1196,1116972980930379896),(1198,262463237744594295481530785796),(1235,138550545686580),(1236,11363577188362450542617),(1238,3383639),(1242,16980590812),(1243,16980345051),(1245,7969952822025367494789),(1246,11363464594523139842073),(1247,981885336094474395),(1251,67),(1256,3416405),(1259,1062973770363863209),(1260,74357498236005668642955430),(1261,864791189852258329),(1267,14765719753),(1268,1387138925356941332),(1269,136905774579798),(1270,9150274193224595308596),(1271,16980345020),(1273,2040023),(1276,103366241001619),(1277,1139548159443738805),(1278,3088693),(1279,104465886945415),(1285,3416373),(1286,16980222140),(1287,139101979771037),(1293,7121280982050014674960),(1296,139104194724048),(1297,972895729294188679),(1298,1139532766012637389),(1303,12953567401),(1305,118209782366374),(1307,972894631594893460),(1308,11437553318590417354790),(1319,1396149973036736550),(1323,154487558414356),(1325,10920940888539839766533),(1330,886458763938104537795170590758),(1334,810733700538114069),(1335,103366375415972),(1336,15975348768584749072392),(1338,11363577185613537116185),(1343,139103792021668),(1345,99517749108884),(1347,180875367579668),(1353,1044959372659425413),(1355,7674638263315883761806),(1356,84930433299070833855250452),(1358,4464580466589988864008),(1359,2040021),(1369,89464347903039054343880729),(1370,2040009),(1372,2040054),(1373,2039991),(1376,1531292598487195668),(1377,1531292598487195673),(1378,139100369068205),(1381,16712122581),(1382,2040039),(1383,105565935476894),(1384,12953567405),(1386,1108004270018969747),(1387,1116958684661604383),(1390,314470321470415540720478142508),(1391,1044953874296242312),(1393,118758464233607),(1394,2040024),(1395,2039961),(1397,139102718107849),(1399,118761685909663),(1400,14497276111),(1401,122060489293981),(1402,120411020517533),(1404,136904633532440),(1405,14765719633),(1408,14496768133),(1416,127006345191605),(1417,138548666638360),(1418,1035937873579024425),(1419,16980590780),(1420,14429659272),(1421,1135023662853726292),(1423,138550679904310),(1424,139101174407316),(1425,841874186793285181288087486549),(1429,954862087519248519),(1430,124807187701924),(1433,139101174407337),(1435,129756332302511),(1436,127008023036070),(1437,99135754491495030840434705),(1438,138004548583588),(1440,117108257128581),(1443,1116998269227999352),(1444,15839338672),(1445,136347831435329),(1446,135252212621487),(1453,136352327770232),(1455,12544200348019940556805),(1457,16711606425),(1459,12953510063),(1464,1135006070667681844),(1465,1531292598487392285),(1466,1135011022027219100),(1469,1112507869511753861),(1470,1540287703718486089),(1475,136901949841589),(1477,869299739899117598),(1478,229254349103124),(1481,108202698242201285109932073),(1482,981897982156210240),(1483,119860593524862),(1484,186931808477204),(1488,10921215642751927107592),(1491,1139542110049312935),(1496,1139511323186667673),(1497,869298644079050780),(1501,9335043399330074755220),(1502,99135754491495030974652441),(1503,108312969494662),(1504,10330505466592283009044),(1506,118210252169397),(1508,106114751381520),(1509,990910679572709523),(1513,981902380337037398),(1514,999917878962176183),(1515,959372835784401053),(1518,106115624304785),(1526,8560262142083443769477),(1529,2941209),(1530,936844940431990924),(1532,963857187447693337),(1537,62871669684270893469147278),(1538,118761148981407),(1540,1035950524204638342),(1546,16712007833),(1550,127557309145264),(1553,74357424381469331744686214),(1556,135805256892580),(1558,127558516908205),(1561,118759403757715),(1562,89464347903039054343864345),(1564,16980582620),(1567,139104060350652),(1568,129757942980784),(1572,16711606441),(1576,990910679573217413),(1587,14899970193),(1596,10921224649951651635208),(1597,11363577188362316300317),(1598,1108004270019068111),(1601,8560239617486827618436),(1606,16711360660),(1611,14899847325),(1613,1387141674270367764),(1615,139102651064516),(1616,8560262141533687939208),(1617,206716306792489),(1620,968378385771675814),(1624,999917878961578119),(1626,954875284611965077),(1631,981901280825409620),(1634,1022438075987951764),(1635,1040435979809603750),(1636,589329584920792349826102902918),(1645,981897982155882520),(1656,16712122537),(1664,544992735691186196),(1667,14765695177),(1670,36573843430014714292641833),(1682,139104060407987),(1683,954848886466486293),(1684,524933729228546680282906247193),(1685,120960709165209),(1687,116010960257179),(1688,14161526967),(1689,67103352950438944727679108),(1697,1022421581635739802),(1698,207264116547604),(1699,51177427936563469212387985892277649414),(1702,36573843430019112808931369),(1703,6004316231099708694555039738429444),(1705,118761551470745),(1708,11437445230550093045801),(1710,9076770979996205637767),(1711,38085258972469627871150124),(1714,1878047778421514265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c22984c902f1 0x4bc44080d9079a 0x5dc167813b1182 0x269404882a31252) (w 0x13ec02a85ad011a 0x42f1800509be 0x1b542d84055803a 0x7402a808d8806)) (q (w 0x185200ec001000a 0x61c22a80b707da 0x185c40640558b82 0x66a05bc3db07ba) (w 0xc5a061c57306f2 0x7449a40d98412 0x26f20bbc93d1266 0x17c44ec417986ae))) (q (q (w 0x2c5a0c1c6830b5a 0x696313819b967a 0x29a081c1031795 0x175c0f881e900fe) (w 0x57411085ad0d06 0x1a8c577407f8bda 0x1341f940a78b1e 0x1ad428d8b0102ae)) (q (w 0x7ae02e897e83a3 0x261a108c58d125d 0x149c28d897b003a 0x89e2c586a48447) (w 0x9a62d0847f0b49 0x168214ac06310b9 0x15a402342a38ada 0x27cc4c343358ac2)))) (q (q (q (w 0xd265738881025e 0x35a1afca8708c5 0x2aec49443f38b02 0x15f41f943498692) (w 0xa3e1478ade87e7 0x5ae0b585650aa1 0x105626a85610d25 0x11e61a4801d1341)) (q (w 0x129608680fd0ff1 0x54a25acb750dcd 0x122c06544e78446 0x10a62fb84288917) (w 0x13fe03a806b0ff1 0x24229cc055130d 0xce40234565899a 0x8642b284150a46))) (q (q (w 0x178c23c897b07e2 0x23dc2f389910122 0x2442f389910a72 0x149c6a9409191ee) (w 0x56461982908433 0x25ec23c89870a36 0xa4458c41598432 0x11e44c3815901fa)) (q (w 0x35120acc21912f6 0x146c0a9868b01c2 0x11e44c381590122 0x261a148c21912f6) (w 0x8644bd84791632 0x14e61718a328673 0x10e41f28d4f0821 0x1ef439b87a91676))))) (q (q (q (q (w 0x3040c081a88823 0x2bec21c84110936 0x22842ad85570372 0x2304084857b0736) (w 0x1c1c3da81531962 0x146c35a87530e56 0x24a434588231042 0x134025885d0a72)) (q (w 0x154c19c805709fe 0x266434b896f0522 0x24447b82ed12b6 0xf400889a502b2) (w 0x8644bd8479130e 0x4425284e68023 0x4429089a08023 0x8644bd8479130e))) (q (q (w 0x16e02d814a8023 0xb2a048c5eb1779 0x9444874097812e 0xd414040c1888e) (w 0x15dc07d81f282b3 0x17fc11f83ed1076 0x243c31f89a681f7 0x30606088fd088e)) (q (w 0x1e348851b000d 0x22a20c0c04b0439 0x23ec2d1858f024e 0x243c48985110182) (w 0x26dc5b840c1888e 0x111c48780c10772 0x153c48940c19226 0x29b42208d008353)))) (q (q (q (w 0x3042a985730ade 0x111c48789050352 0x111c487891316e2 0x6a42b58b708353) (w 0x111c48789130182 0x21a400389a68183 0x1e223890f0182 0x2f4a028c4ad00a1)) (q (w 0xd6c00340c18b66 0x6e6310868a8353 0x180427681b50181 0x3061b0861f0c4e) (w 0x124c07b840912e5 0x2c520dac89705da 0x304476805f0362 0x326c505881b0d16))) (q (q (w 0xbb419f8373036a 0x25fa02fc63f123e 0x10941c185eb1a1a 0x27bc61f83cb12ca) (w 0x247c31382fb0362 0x306476805f0c7e 0x2c5a0dac05f13dd 0x158c2b786190266)) (q (w 0xa24060805f036a 0xfd4003405f8182 0x1b5449a898700be 0x1a02fc9890db2) (w 0x1e4c17b40c1900a 0x1a099c2d7069a 0x41408c41b586da 0x46609388c0820b)))))) (q (q (q (q (q (w 0x86607f8c7d0025 0x8762d685ed1859 0x127a128c50f0d61 0xe400342918cd6) (w 0xb2e16f85f48073 0xb7e57286890759 0xce64c3847912f5 0xd6e0bc876d0845)) (q (w 0x5d616f812f02e9 0x2ad40ba89f312c9 0x5d455d891a82eb 0x15744454175956a) (w 0x27a40a4822a85bf 0x1df43a986f50156 0x208c1ca81210256 0x5260fe868b0372))) (q (q (w 0x110a0b5c58b02d5 0x12c40d54373882e 0x12d415f41ab835e 0x8243438bc5062a) (w 0x17dc20c8bec875b 0x18603084228773 0x921fac2c90951 0x14c403d8adf0852)) (q (w 0x961f7845d0016 0x1ee02f801d0d85 0xfbe2668c090b49 0x10462d285450b4d) (w 0x25f220bc07b0671 0x225220cc989003a 0x2e5a214c897003a 0x1a220c0470daa)))) (q (q (q (w 0x12c18a439f873e 0x25bc36a8970888f 0x126e13a82088927 0x1a252cbd7000d) (w 0xbec32e44a98b86 0x2202256c5ed0c4e 0x17402f44b18022 0x139e5738874896b)) (q (w 0xa3a1fdc3fb001d 0xc0c003428f899a 0x13b60978bf88607 0x1a4a077c01301dd) (w 0x2b0423c44ff89ae 0x2b4415f4511800a 0x238434083ab16ce 0xdac00342bf825e))) (q (q (w 0x14cc15f886686d7 0xafe572851911da 0x23b4299812910cd 0x229a2a2cae50a32) (w 0x1a15fc545057e 0x22c1e44545929a 0x115446d408b879a 0x14ac1f884ae8a9f)) (q (w 0x45e08b8006895f 0x159657888850395 0x17447b86d711f1 0x27cc15f88e311da) (w 0x159e2648a24857f 0x1b5447b85b30ac9 0x159615f88f511f2 0xb5c46685e30f1d))))) (q (q (q (q (w 0xdb41b080070c3e 0x18b406e86c7067e 0x18fc47081d70ade 0x13942a982ee86db) (w 0x15cc2d140dd81ba 0x1a2c40d89d101ba 0x3762c6854f0982 0xdb406e85b30395)) (q (w 0x146c28b86d911c6 0x23d42b2850f11d6 0x23e206ec8f9057e 0x37447641cb8daa) (w 0x23d40e588f700ba 0x42400340dd857e 0x72e5c380068213 0x197215fc2e7000d))) (q (q (w 0x79400342e78bda 0xc06180800683cb 0x1a182c305000d 0xc7400341ed83da) (w 0xda61b48006863b 0x1a088c111000d 0xc240034307860e 0x46e176811a8613)) (q (w 0x1a08fc2ed023d 0x43400340fd81fa 0xb8e1718006821b 0x1a1b6c2ed0701) (w 0xd8c00342e585ca 0xd961b2800686c7 0x1a0f4c1e9000d 0x7c400341ef83de)))) (q (q (q (w 0x7ce17681f283e3 0x1a1bcc379000d 0x29bc003437786ee 0xc8e19180068703) (w 0x1a1a8c351000d 0x2b14003436f86de 0x15de54180068acb 0x1a24cc499000d)) (q (w 0x2d34003457d9646 0x129e25380068aff 0x2dd22cfcb2d000d 0x2c8400345c385da) (w 0x175e4dd80068ba3 0x1a2f8cbb3000d 0x2e9c00345f59776 0x171e2e380068bef))) (q (q (w 0x1a307c92d000d 0x27ec003437586ea 0x16ae2d580068c27 0x320a30ac6f1000d) (w 0x2364003461785da 0x188661980068c33 0x1a320c2ed1655 0x2ec400342f985f2)) (q (w 0xfe01f80068c8b 0xaba326cb11000d 0x10400342af85da 0x195e4fc80068083) (w 0x1a0b1c163000d 0xc3c003467b9666 0x98e1768262861f 0x91a133c267000d))))))) (q (q (q (q (q (q (w 0xbb4139424785da 0x75617681d484e7 0x1a00cc019000d 0x73c003435d86ba) (w 0xb061608006839f 0x1752080c101000d 0x127c00345d585da 0x36e06d8006893f)) (q (w 0x1a297c2ed0a5d 0xbb407d424d849a 0x1fe03f800681f7 0x1a061c0c3000d) (w 0x4400345398a72 0x12c625880068023 0x1a344c6d1000d 0x41400342918522))) (q (q (w 0x1a3617686dc820b 0x12ba003c21d000d 0x17c4c2421d85da 0x63e0c7898485db) (w 0xa72257c2d718f5 0x19040a9429d899a 0xe4c1cb875c8c83 0x2437587130282)) (q (w 0xbf41418d468013 0xa0e03184228283 0x6921c9c3e712b9 0x11f42df439783b6) (w 0xe4a1f3c6290cba 0x77c0ee8a4f072a 0x225c1928bf88727 0x2ae4131898702f2)))) (q (q (q (w 0xb32131c21f05ae 0x1dc43bb874f0726 0x7f413183938ed6 0x25fc4a5898104c7) (w 0xe0c5174423959a 0x259421188ed149e 0x11f64f5876b0eee 0xa0c11d820510ad)) (q (w 0x1dcc23e871d03ea 0x108c476860b059e 0x261a102c96513d6 0xb5c10281790332) (w 0x25944f5842311da 0x13b20ccc4ed112e 0x5d42158199064a 0x7a102cab90333))) (q (q (w 0xc1a00fc013001e 0x15d21b1c2e506c6 0x6a2211c50f09a6 0x2f044b64147828e) (w 0x15d624e89a288fb 0x147443784410a81 0x1da42b585610ad2 0x147657389788883)) (q (w 0x1ffc18986631725 0x182e41188190efa 0x1a4602e86db12f5 0x120c3398cb5060d) (w 0x27bc58b8233034a 0x16cc1fe4233836a 0xff62878c9f0ad6 0x141223cc00508f1))))) (q (q (q (q (w 0x19b418245058802 0x182e0fe860a860b 0x1b4a214c429113d 0x19544158639073a) (w 0x17b412f82c911ea 0xa4159808f0c46 0x13ec4d181390d32 0x1bd407b8957132a)) (q (w 0x2dcc3e588390faa 0x2df44c7847906ae 0x2dcc3e589ad0856 0x2b5c23c8643113e) (w 0xa600e8927073e 0x21c265809b04b1 0x31f405d84951066 0x136c28d80ff02ae))) (q (q (w 0xbac3cd825504a6 0x674215868712b2 0x23c28d8a22811f 0x23c28d8b00811f) (w 0xa60148927130a 0x74435a84a115dd 0x119c2bc84a2811f 0xe8c2d3413988ba)) (q (w 0x17fc2db425995e2 0xe121cec3ed0c52 0x2612045c08b087a 0xfb602f838595ce) (w 0x261221ec2bf0605 0x14ac416446780ba 0x87224ac77f0d5a 0x12fc077421d8bfe)))) (q (q (q (w 0x1dfc26a847f88fe 0x3ba10ec21d092a 0x275c22484810942 0x19d429583f10c0e) (w 0x12543bf86ad09aa 0x11fc307421d843a 0x1dfc26a8495043a 0x110c03883da843b)) (q (w 0xa5c2ff84cd089a 0xfc43bf852b043a 0x17fc1f880d080e3 0x8dc255865a843b) (w 0x9e408d81f3002a 0x30a42db8a37005a 0x1c41f886690cd6 0x15a420a84cd0bfe))) (q (q (w 0x541ed4237905e 0x16b41428191005a 0x10542b4823707de 0x646220821d105e) (w 0x14bc3468073105d 0x17fc03881910016 0x135c124811a8323 0x64427884f90cea)) (q (w 0x1c62ff807107e2 0xe740398ca10025 0x19d426a861707ba 0xfc427881150206) (w 0xdca081c0710bfe 0x40a08ac013097e 0x342038c0710ada 0x1c40e785ff07b6)))))) (q (q (q (q (q (w 0x131c29440d187e2 0x19d42eb4103822a 0x40c068411584ce 0x17fc038811507e2) (w 0xf5c276891e80e3 0x1c620a807081a3 0x3be26b84d501dd 0x1262038c52300e1)) (q (w 0x2f40f04103846a 0xaec056848a817b 0x8208ac1a9028e 0x4b4071411b83f2) (w 0x3cc25d405b80b6 0x51e28d8bd481c7 0x1b7a0c8c1f10be9 0x1b5c23c41cf81ee))) (q (q (w 0x10e0218a4e83f3 0x12ba10ec3790d8d 0x10bc5d042358dea 0x7f46ac860b0466) (w 0x1df43a9815d10f2 0x17ac34588230c4e 0xf8443588730736 0x19c2f0423789be)) (q (w 0x8dc0db81271236 0x19c48d423781ba 0x9260db855f024e 0x10c1a281310155) (w 0x10e1cd84af13d2 0x2ae31f81b1046d 0x218a02cc5eb00b1 0x115a11bc0ab0116)))) (q (q (q (w 0xf3c31a826f167a 0x286c207417f82fe 0xcfc1b083711936 0x66a0bfc63f02fe) (w 0x353a0cdc63503de 0x1b8445c87330292 0x13440958121095a 0x18fc42288ab1176)) (q (w 0x6d40cd82928257 0x6d41f08bdd0337 0xbec0cd83ca84cf 0x5fc1f0819b836a) (w 0x208c3a986f50256 0xf942af868b0386 0xf8406e80670bd6 0x4ae11b80ab07a6))) (q (q (w 0x2ac04581b11165 0x27f44f440ab8256 0x2bac5cb417f8d16 0x8de28b85b30a16) (w 0xe14137c00500bd 0x7fc25a4285800a 0xaee04588be852f 0x189c17d8265079d)) (q (w 0x49c45942658982 0x150a045c08b0362 0x2594269850f0b66 0x22c439434580ba) (w 0x258c002896503fe 0x22e13281b1068a 0xb3c3c781b101a9 0x22c2f185eb01ba))))) (q (q (q (q (w 0x3542d9806881ab 0x178c13282cf0f1e 0x22c2f580dd0bca 0x143c2d981d481ab) (w 0x3521a2c1ff03ab 0x22c2f580dd0512 0x20cc566806881ab 0x1e3c1fd83fe80d3)) (q (w 0x1afc17d80bd0d4e 0x178c4f986270746 0x6c413280d5068a 0xe8c29a81e0817b) (w 0x158c03443458842 0x3740f085e90ade 0xa241be40698bc6 0x2f42f1834500d2))) (q (q (w 0x9940d8808b01aa 0x147409782f280d3 0xf14139408b800a 0x26d433786710d4e) (w 0x9b4045862713de 0x81443b4005800a 0x9940028985070a 0x21dc0cc8cf0800b)) (q (w 0x1740028985070a 0x22e2048420800b 0x21fa05ec5891065 0xaec00281ff024e) (w 0x2182002c00513e6 0x34a44118875046a 0x21d206ac2d70d16 0xcfc64d8d27055e)))) (q (q (q (w 0x15bc31681d70d8e 0x1a434588230dea 0x16cc65f4199800a 0x1bd445289a883af) (w 0x14034868b1046 0x816093801e83c3 0x78613281e10ac6 0x154c27583e10349)) (q (w 0x168c32883ce834b 0x7842c781a50d8e 0x3cc53a833f03b6 0x274441186f51352) (w 0x14034868b1036 0x1a42d98cda80d3 0x6640eb826f04ca 0x1414b800504ca))) (q (q (w 0x10240ea805e80d3 0x994002806900ba 0x15bc12786c6800b 0x174408885b480d3) (w 0x66600281ff050a 0x8cc0cd81f107fd 0x49c45a858f00d2 0x6d40d888750b6a)) (q (w 0x302034c199000a 0x1a603480050ad6 0xada0cdc58d02e5 0x864007801507b6) (w 0x199c338819b0c5a 0x140da86130d8e 0x81466d41a58b66 0x15bc2d981990b1a)))))))) (q (q (q (q (q (q (q (w 0x5cc58b41d5834a 0x5ce0ea8005036a 0x214c07685eb0b89 0x4fc66d832d104e) (w 0x2bc426880dd0746 0x27cc0b98aef0cf6 0x6c40cc8069000a 0x6942b785730b66)) (q (w 0x696002867a82e7 0x3020eac0050c31 0x19c428641d7800a 0xb320f0cb170cce) (w 0x78420f898f072e 0x165c1d184eb07c2 0x27443a781d70aa6 0x70c0a587190e36))) (q (q (w 0x5cc0da81d5113e 0x3744b6887f00ce 0x1a40d289f310b6 0x7560d880050332) (w 0x123413f81910141 0xc06185730786 0x1a44f981d501c2 0x972050c0050332)) (q (w 0x2c622e8c030162 0x2c40f781590499 0x1b0433786a9058e 0x49c45f40c3836a) (w 0x18d41e4829302b3 0x130c2d185730186 0x1a426f81b50b1a 0x27cc050819910fe)))) (q (q (q (w 0x27ba050c1b1000a 0x27cc0da80a10746 0xa941da40a1800a 0xa4c313854b0cb2) (w 0xc2c17d81918796 0x140da81730b36 0x7ec02c41d584be 0x75e4e88b9880b3)) (q (w 0x17ac034868b1036 0x78605081a501ba 0x166c18582ab0321 0x97c00281b502e6) (w 0x39407388608323 0xb1c05840e589ca 0x7dc06183210c6a 0x41c117822910a6))) (q (q (w 0x16437040b18616 0x75405881e30e66 0x166c26f830b020e 0x394411875302e6) (w 0x17ac345881b13a2 0x154c2b981a501ba 0x1a40d880050142 0x33c42940598332)) (q (w 0x7c411580a300ae 0xb5418380db03b6 0x11bc33240a38626 0x7dc16586ef0d42) (w 0x6c05181fd03f6 0x784185810701c2 0xaac0c883cb0706 0x5cc2cd856f00b2))))) (q (q (q (q (w 0x208c3a9877d036a 0x1a2c40d89d101ca 0x15cc0d280dd0bd6 0x6c400280a10aa6) (w 0x218202cc19900d2 0x16427280f101ea 0x27442b985530332 0x17ac034868b1036)) (q (w 0x16605081a501ba 0x226c076812b09d5 0x274402c887b133a 0x3742f5868b1036) (w 0x15cc2a980a1034a 0x13aa02cc19900d2 0x224c06285530156 0x1a2a051c57312e2))) (q (q (w 0x28c4e8881b0a9e 0x1a40cc81b100b2 0x13aa02cc0a1034a 0x7c4e8882704ce) (w 0x157c124881b0386 0x19c2f5868b01da 0x16466d832d027e 0x154c2b9856f0ac6)) (q (w 0x6c40cc80050616 0x1a405081a501ba 0x7e00281b513de 0x4040cc84ed05e5) (w 0x7c03484df000a 0x7e2038184800b 0x256202cc0ef09ed 0x5541a886570a8a)))) (q (q (q (w 0x21b2034c9ff05c6 0x2aec43f40a18fde 0x2ae0b180dc8147 0x2c648e801d123d) (w 0x30e61c856b09b9 0xf32062c1e901b9 0x30c17640e5858e 0x44428a815281cf)) (q (w 0x90c06e40f187da 0x40636a801081eb 0x4ae4be86d512f1 0xfb4086851b02a5) (w 0x4437b8958827f 0x27cc0ff851b0c42 0x353209fc3ed027e 0x76c18041558bca))) (q (q (w 0x374371822f0cf2 0x58e02b806f029a 0x186c2d38489166d 0xaf41e741738352) (w 0x178c59c8586830b 0x1d344e8857c8323 0x64418081db045e 0x974155848905ca)) (q (w 0x6141b783cf0b4e 0x2b8c4f989790c36 0x5cc06e804d00ae 0x32c42c4858d0026) (w 0x440a9815700de 0x264a0c2c1ff0a36 0x1b54281833d02c6 0x58e03780dd00ae)))))) (q (q (q (q (q (w 0x24aa0c8cb391629 0xaac0c886d502c6 0x3740268ae3079e 0x16242c6801302e6) (w 0x55c511806f1962 0x146c34b801102a6 0x3c409f818503fe 0x3f421e40f187da)) (q (w 0x58e48b80dc827f 0xc241d382e50605 0x61600e818e82e7 0x4ac008418f89f6) (w 0x6145738173036a 0x14b407884fb15ce 0x139c4bc412b86ba 0x4ae1cf812a82e7))) (q (q (w 0xe7c48e81990201 0x4ac08880f1003a 0x4ac08884fb0832 0x29c43ea410181e2) (w 0x268a0c2c51100ca 0xe7c0c7419195ce 0x3c457389ed06ba 0x2078c1010256)) (q (w 0x1bc06e40018bce 0x15c42648d2a80df 0x4ae51182f08203 0x372085c10b0a59) (w 0x28bc06e41998c0a 0x6d61648280834b 0x7560e381bb1089 0x22dc45a801d117d)))) (q (q (q (w 0x5c0dd88b083c3 0x7820f1c10d01fa 0x14cc28d84290376 0x75421441e18a4e) (w 0xc6c29c806b0d02 0x4440f18ae302ae 0x75617181e102a6 0x215c42d801d10a9)) (q (w 0x44421481c703c3 0xec418d86810082 0xb8c03584470096 0x2d41db808103a2) (w 0x741f6404183aa 0x268c210849c8097 0x1a444f6406b8096 0x1424088806b12e6))) (q (q (w 0x2040e88041029e 0x1a22020c1d5016a 0x16ac28d8959003a 0x55c284810d01fa) (w 0x74419406b829e 0x2dc2358b630d12 0x5342d5845f08ca 0x206185810d01fa)) (q (w 0xdfa025c51b0095 0x18540b7813f0aee 0xedc02589590842 0x1d4299851b0a4e) (w 0x25cc34881728097 0x10a40e381e10096 0xa4429385330a36 0x104035808102a6))))) (q (q (q (q (w 0xedc0a282e303aa 0x149c03d8b4a8083 0x42464681530a36 0x4602086450022) (w 0x1fba01fc681007d 0x230a020c1bf0022 0x2efa020c0410db2 0x13dc18283b10426)) (q (w 0x15b408b85c70c3a 0x1062025c66b05c6 0x1a1c020804b0db2 0x1ae1ba84508097) (w 0x106020804b063a 0x21fa025c06b0395 0x216a03ac8bf037e 0x1040e485cf0096))) (q (q (w 0x70403588628097 0x12c43f88430396 0x28a025c0410022 0x322035c0410022) (w 0x1b422382450132 0x1344054809708a2 0x2fd404c883280db 0x199c335821b02d6)) (q (w 0x193418a826b00d2 0x1a603684d1063a 0xd440f6865712b1 0x1b403483b108a2) (w 0x1ac0df8abb117e 0x21fa020c0410096 0xa32025c89f038a 0xedc0508041038a)))) (q (q (q (w 0x2b2c08e40698022 0x1a40258681007e 0x86a01fc0110082 0xb8c18d857f1892) (w 0x12c01f8acd0d02 0x46008804100d2 0xfe26685ff1441 0x372020c1271255)) (q (w 0x14406406982ce 0x1743fc406b8c7e 0x1fe41ec8c9e80db 0x372036c06d0ffa) (w 0x18943fb40818c1a 0x11e2035c7f900d6 0x117431840979586 0x28e2b9821c8143))) (q (q (w 0x45205ac2e301b1 0xebc15040b786d6 0x36635e81028193 0x372004c9c70011) (w 0xb1406e41038586 0x4360f280dc8213 0x372088c2cf01b9 0x17cc06e41158c02)) (q (w 0x4fe16880dc823b 0x3720a6c2b901b9 0x1e406e40838106 0x1de03b80dc80f3) (w 0x372039c07301b9 0x82c06e414f840e 0x5ae10780dc82cf 0x3720e0c1e701b9))))))) (q (q (q (q (q (q (w 0x83406e407d80fa 0x72611d80dc838f 0x3720e5c24101b9 0x87c10d40dd847a) (w 0x78610f81f283ab 0x222043c21f010d 0x1ac4ac4089843e 0xf6431385b70bfa)) (q (w 0x1bdc035c7f907be 0x7962fe895903c7 0x7940f1811312b1 0x16ec13c81e08227) (w 0x4440e541e58b6e 0x7a6078834283cf 0xdb20f6c1150b75 0xf3c1e681ef865e))) (q (q (w 0x1b6c3fb8111077a 0xf7c1ec81ed0382 0x1ff20f6c06b0d5e 0x1c43f841f18226) (w 0x77c20641f38bd6 0x38417e82f706a6 0x149c00b84f506ae 0x101c37a87ff077a)) (q (w 0x2054411881907ba 0x1fc40f285ed0d16 0xf643f183d100e2 0x7b40f9806b07be) (w 0x5e03581e903e2 0x5c3fa801d03e1 0x760cc8c14802f 0x1ae00b853312b1)))) (q (q (q (w 0x1ac00b869512b1 0x5e00b89590bfa 0x2032035c16b0629 0x44c3fe8abb025e) (w 0x78c4ac8017102e 0x78e1f585b0802f 0x1cc0e581110de5 0x1ce1f589910bce)) (q (w 0x65e0e38217032d 0x1c4039841b0671 0x70406e4073832e 0x82437c40dd8212) (w 0x37412e82e900a6 0x16b402689a502a2 0x16c40f185eb0d0a 0x14e0cb807312de))) (q (q (w 0x44415981c10391 0x376376811280e7 0x16c42f580730bb9 0x1f406e407392de) (w 0x177203ec0710672 0x26442f3807d03ce 0x1cc03883390306 0x1f607685c480e7)) (q (w 0xd244d0844b0bb9 0x37646089290cf2 0x24c0818077019d 0x40e1d585dc8127) (w 0x157c0e280e5127d 0x3961a489a101d6 0x41408683050645 0x1874450810301ca))))) (q (q (q (q (w 0x32c04980a900da 0xce41a489a104aa 0x3962c581ae8127 0x157c0e283cd127d) (w 0x9740b780df01c2 0x187408188a10126 0x1dc3fc82eb09ae 0x2b41a489a10672)) (q (w 0x33c02b80cb0152 0x135c349808880ef 0x362b48145001a 0x3403686290129) (w 0x3605483390ad2 0x162c0b886ab0aa1 0x3407780470ac2 0x2bc056833904ba))) (q (q (w 0x16f431b8058801b 0xb4017802b198a 0x1fe2015c0cf0672 0xce4015808909fe) (w 0x33c03b800d028a 0xcd406580af0152 0x3619c80cb015e 0x2be2015c05300e5)) (q (w 0x53412e402d959a 0x163405e40478212 0x18a41fb85be80a7 0x1b626986c480b3) (w 0x2c5432e81110045 0x25bc26480a10c52 0x1b4230896500ba 0x178c291856907ee)))) (q (q (q (w 0x1ce088865c8047 0x7ac2d886db126e 0x118426480a10c52 0x148c2b483f700da) (w 0x8c2f585e50bc6 0x1de23080a08047 0x22642d813f0cb9 0xbf43b9871d0976)) (q (w 0x132443f893d069e 0x1afc4d0807301c2 0x3141fc866f198a 0x132402c862903b6) (w 0x25b403b898f0bd2 0x118422e85e30046 0x148c293856907ee 0x45432e40238a4a))) (q (q (w 0x132431480738222 0x784252809e8127 0x350c06940338066 0xc404f81950326) (w 0x82401985bd198a 0xa0c5f985c88063 0x16f41c086390b52 0x9dc13d8659113e)) (q (w 0x123c01882c9013a 0x101c011885b0992 0x21fc049812f124e 0x263c291896d0a4e) (w 0x15a41fb806d130a 0x752011c6290a4a 0xf2c297831f0b86 0x19dc66282d3073e)))))) (q (q (q (q (q (w 0x18fc29385bd0cd2 0xc40f084a68063 0x123c04c809b0412 0x18a401184cb012a) (w 0x2614049812f124e 0x21fc2b483f700da 0x15d2011c5250a4e 0xfdc036898500ba)) (q (w 0x1494011893d0ad2 0x33c02480ca8047 0x8e03b80228063 0x582019c4bd1181) (w 0x1e45a040498b1e 0x55c223801680db 0x55c037801680ef 0x34c46ae8c2280df))) (q (q (w 0x24a203cc687062a 0x256440897b0256 0x1a5204cc1d5062d 0x664347409b8332) (w 0x5ac08e81ca813b 0x2861a382d8813f 0x2a618b82710391 0x1432056c4a10c11)) (q (w 0x296c0bf40af8a7e 0x356416d800903be 0x1d4c3be82d703fa 0x4dc34588230dea) (w 0x53c05a40098262 0x73a05ac3690352 0x351434e40bd93a2 0x37e3378a7e81a7)))) (q (q (q (w 0x542056c0ad015d 0x2992057c11d02ce 0x1ffc411877d03fa 0x5408941039032) (w 0x15bc2b1800f0026 0x29fc3c781d8820b 0xccc33780470b6e 0x45431389ef136a)) (q (w 0x1094201868a821b 0xd940b28b8d1036 0x130432e80470a96 0x4342a98573020a) (w 0x1b644be805d00be 0x17c11b81150c4e 0xcf2089c6d900ba 0x28a098c065056a))) (q (q (w 0x28e441801b01e6 0x6fc2d1858f1185 0x34ac44180a3064e 0x17402f8b970992) (w 0x17e436c89710bd6 0x17402f89b50d4e 0x7d429c41378c4e 0xad4098822d1256)) (q (w 0x146c403885f00ca 0xc9a098c5eb0db2 0x4c444180a3038a 0x414451858d039e) (w 0x1bd44e881370ae6 0x1a74411881b0ea6 0x189c02e805f1326 0x28e36c89710bd6))))) (q (q (q (q (w 0x78424c864700fd 0xec4f789b5087e 0x1a6c0ae84250342 0x17c05185ed0b5a) (w 0x189c36c897d00ba 0x17402f82370226 0x1411c40a38db2 0x10cc5ca41139266)) (q (w 0x146c2d989b50336 0x28c02e805f03fe 0xa2c1f087c48263 0x1a2c41186f501e6) (w 0x4fe49885e5026f 0x6dc633858f1159 0x3b403e855f109a 0x27bc086838900ce))) (q (q (w 0x24c4089805d00be 0x21b42f2813f0146 0x28c0898931126e 0x4dc435413f8262) (w 0x1431f819f0182 0x28c0898131027e 0x3642cf8a7e8183 0x182a06cc115018a)) (q (w 0x2bc2098c39b0a0a 0x17c06081050a36 0x1794680413780ba 0x23fc09b886d01da) (w 0x28c0898931126e 0x340209bc0c10aa6 0x7fc31f819f0406 0x154c2b98137000a)))) (q (q (q (w 0x44c02e805f0182 0xec0f040c18146 0x1a6c0ae81a10077 0x189c08685ed0b5a) (w 0xe403f41138182 0x44c00c86470c4e 0x109402e805f0182 0x17fc17040c18182)) (q (w 0x16742d980a3172a 0x6c4060805d00be 0x142c08240a38182 0x28c02e805f0182) (w 0x28e02e805f07fa 0x30641d8697002d 0x12dc26882950871 0x4de268885c8227))) (q (q (w 0x24a209fc0a30bb9 0x4fa0a6c8810232 0x69409f4151879a 0x21e400f887282bb) (w 0x4c0078016803f 0x149c2d2400f802a 0xabc2ae80d28027 0x220443a887910c2)) (q (w 0x5e051808c802b 0x28c28d807b0445 0x24a409888c080f7 0x25f2046c9a51322) (w 0x23436a892b0312 0x5c046c68b0146 0x105a069c07b035e 0x2c6c4be41318146))))))))) (q (q (q (q (q (q (q (q (w 0x28c24941618146 0x2bcc2a380d282df 0x2bc42d08269001e 0x544088813100f6) (w 0xb7c49440d3827e 0xf2419f89a9171a 0x34c32f8015055e 0x328c411881b0dea)) (q (w 0x28c0a88111057a 0x560b78161027e 0x24a4460839b1ab1 0x22069c9a51322) (w 0x24ac4c988c3024e 0x1df406986d5133a 0x163c0ae8ca31046 0x13ec00b80a3002a))) (q (q (w 0xdb2004c16f0262 0xcbc007847715e6 0xf3c5788269011e 0x44409880a300f6) (w 0xc940a64015827e 0x2572047c13f0146 0x2841aa86b716be 0x3cc53a89a90402)) (q (w 0x24ac4c988830372 0x28608386d5133a 0x53404780c701a9 0x1bd44e880a11252) (w 0x5434588231036 0x58400b813f0146 0x6b2047c0090706 0x151c04686b500a2)))) (q (q (q (w 0x1684134800f15e6 0x4c400b807b15e2 0x524440408d811e 0x26944cc89911252) (w 0x1bd44e8808d0142 0x23c65188231036 0x58408380170146 0x236004838302de)) (q (w 0x16240078093027d 0x23e098808d0b1a 0x34c36a82ff1255 0x23c65188230efa) (w 0x241c1808d0b1e 0x260b780a30262 0xa0c19f8bdd10b9 0x228416b80eb119a))) (q (q (w 0x4fc05189291102 0x1a2c411871f02de 0x8c4451408d802e 0x23436a892b1106) (w 0x5c34588230dea 0x22042038112811b 0x101c222408f9322 0x1b544c9888310be)) (q (w 0x143c25b805f011e 0x15b415185a318ce 0x1a2c41087b5011a 0x2400b816f0146) (w 0x23e0518b12811b 0x1624050c38b001d 0x3a069c50f0b1a 0xe2c2d084c10ac2))))) (q (q (q (q (w 0x3a009c5270026 0x143c053822715e2 0x10602088c281ab 0x23c051814d0daa) (w 0x24a436a8b8a8227 0x67406a805f025e 0x4fc051808f0226 0x28c58f41138012)) (q (w 0x4c089808c8293 0x2df44c8408d8012 0x1b545be89928227 0x1a2c40c89ad0226) (w 0x44e00b816f0146 0x2408980d300bd 0x319a004c08d0af6 0x1f442e84d1016e))) (q (q (w 0xaac46083cb0be2 0x5844c8833d024e 0x28c34588230ea6 0x5c0a4815d00ce) (w 0x24078808f02de 0xdac1ea408d827e 0x264c19e82ab0796 0x574033808d0daa)) (q (w 0x2744411875302c2 0x5c0b7868b1036 0x4fc00480f1011e 0x454229408d8292) (w 0x28c1ae8118816f 0x4fc0a480f1011e 0xdac45140d38012 0x34c36a8ac3079e)))) (q (q (q (w 0x206c4e881610222 0x3c404780170d16 0x1562089c13f0012 0xb743ae86eb0d76) (w 0xc4c022863d04c2 0xb340aa8103067a 0x26944cc899103fa 0x48440d89d10ea6)) (q (w 0x19c34588230efa 0x98416e8d5e808b 0xcf418984050862 0x7f416681550206) (w 0x11436a899d1326 0x2341c1811300ce 0x1d4c3be8161020e 0x1a2c40c87ff1046))) (q (q (w 0x23c00b816f0146 0x52409f800901e2 0x23609388c2808b 0x23c051814d0daa) (w 0x52409f800901e2 0x11609880450b1e 0x4bc02f80d50119 0x3c404780d30daa)) (q (w 0x1140a4813f0012 0x109c56a811e8013 0x288c57881531602 0x190c098868700f6) (w 0x33a022c009027e 0x2174268853d04f6 0x6dc2af805700c6 0x28c45088c101ee)))))) (q (q (q (q (q (w 0x4fc321816f002e 0x15745c640638012 0x18c15786d51146 0x114047868b1036) (w 0x190c0a882090756 0x2400b813f0222 0x1ec03c408d82c2 0x50203cc1310012)) (q (w 0x33e5ee85ef067e 0x6dc42e88a105a6 0x194a069c125037a 0x163c0d9805101ba) (w 0x175419380d31182 0x153400b813f0146 0x24185813109f6 0x328c4e388230dea))) (q (q (w 0x5bc03c808f02c2 0x33c45140d5811a 0x6f40db885f1792 0x154c12540cf824a) (w 0x136435984e5053e 0x6cc02886530cf2 0x1b5406788c30b1e 0x19c06a80f30abe)) (q (w 0x5c09f8079011e 0xc2c09884fb0a9a 0x271c41186f50012 0x234651881b13a2) (w 0x192a03cc16f02c2 0x13443088a970966 0x8240318160819f 0x1e41d2861f0756)))) (q (q (q (w 0x114047813f0012 0x217c06788a280c7 0x2e2c31581bd036e 0x18c079855f0daa) (w 0x187c022808f00ce 0x1e41d483a50412 0x5bc09f8161011a 0x116004830b002e)) (q (w 0x2c5bd82e90131 0xf3403b81110c3e 0x1b4037400b88d2 0x2df2031c52708d2) (w 0x1b66518819135a 0x2542bd805f00c6 0x5bc44085270026 0x11426f80090616))) (q (q (w 0xf32037c0a31322 0x2174268853d016e 0x44432188a10506 0x2bc412880a080f3) (w 0x77c042408d8a1e 0x16c3cf80bf0876 0x121c22d87bd0816 0x19f4231809108e6)) (q (w 0x1e4046805f080e 0x1c7c3a989ad0f6a 0x1a2c41188191042 0x256c4cc899100de) (w 0x5bc09f80a3134a 0x11426f8009002e 0x15ec036805e80b7 0x149c00980630256))))) (q (q (q (q (w 0x114004816f1106 0x1b602d86d51326 0x2341e682f500bd 0x24185813f0222) (w 0x1b402d86d5008a 0x198401386b880df 0x228c1ab8179086e 0x15ec2d188c50aa6)) (q (w 0x118c04884b716fa 0x137c046805f080e 0x16c36a8993008a 0x206c41888230dea) (w 0x20843da8819135a 0x5bc03680170d16 0xe7c004401780de 0x52004c13f002e))) (q (q (w 0x3c2c484d9028e 0xf3c1e684530992 0x2409f811d0222 0x3dc02140158262) (w 0x34ac46085711142 0x3fc00784c9014e 0x1a0c4cc89c70292 0x208c37a877d0012)) (q (w 0x4c457880151946 0x5bc0b0808f0446 0x32a00bc0a3134a 0x21c164827b09a2) (w 0x2c041598b670176 0x288c1bd83bf02ae 0x4c45788015002e 0x28c111813f0012)))) (q (q (q (w 0x16440074017811e 0x31e46634027844e 0x187c5a082e900ae 0x11a41e680770556) (w 0x9f413a82208087 0xefc0218209008b 0x9c460813b1252 0x17ac65188230ea6)) (q (w 0x2341c5805f00c6 0x28c11180170026 0x4fc047800902de 0x2bd4080800e802f) (w 0x1574680405b95e2 0x17ac02d88a302ca 0x58403d8af1002a 0x1b54047816f0262))) (q (q (w 0x9f41104015802e 0x24ac02183bf0412 0x328c41187530276 0x9c46180630bd6) (w 0x2341c5803700be 0x5426f85270026 0x4fc04780170daa 0x6ba00ac00902de)) (q (w 0x230442e8c670a8e 0x1dcc38e81270506 0x17bc19f88a11352 0x28c0b7813f0796) (w 0xbc07a4017802a 0x18ac017c5bf07fe 0x2304021c2930382 0x2bc2c48017024e))))))) (q (q (q (q (q (q (w 0x24c2d68455001e 0x1a0c0b080a3002a 0x444004811d0262 0x126c0e44017827e) (w 0x24a40b583bf079a 0x2408e80a3002e 0x230200bc13f0222 0x52409389a9018e)) (q (w 0x208c37a8161027e 0x5bc00a80171946 0x75c633406d8146 0x23042c781b30172) (w 0x17544cc895b01a6 0x4dc32e406f828a 0x230430f862b037a 0x1bc1d583a50412))) (q (q (w 0x1bd40368329066e 0x16b422a88231036 0x17ac65183270bda 0x4c40b085d5002e) (w 0x5bc0a28009027e 0x17a00bc0a3002a 0x1be00a806d825e 0x157a03bc017011a)) (q (w 0xcac07588c1036e 0x72401580571142 0x24a40b5809f0c86 0x4fc08e811100ee) (w 0xae05180150012 0x54046812900bd 0x19dc18f4077802e 0x191c10a82a90166)))) (q (q (q (w 0x1e61d586850bde 0x16b402c8a930d9d 0x76c268800d0bda 0x3ac14182fd10ba) (w 0xf2c19f80791142 0x208c37a871f011a 0x1762006c9290756 0x17b42d682210c9e)) (q (w 0x10ec11681db03ea 0x1dc460800d0556 0x1bc3a989290d0a 0x19c651808d1046) (w 0x28c00b802b0bd6 0x540b78009027e 0x5e0938148801b 0xae14184d110bd))) (q (q (w 0x1dcc311871d00e6 0xcfc45189a907d2 0x540b783cb0bde 0x4fc088800d0daa) (w 0x2bc00b88c30086 0x58434180930b5a 0x3436a80150262 0x4fc0888009023a)) (q (w 0x23403640178292 0x52400a80170087 0x230c0db844e802f 0x76c195835701d6) (w 0x190c0e480571146 0x44400b816b03ce 0x54004813f023a 0x10200bc00d0daa))))) (q (q (q (q (w 0x1bd40bc88a3064a 0x52465182d71046 0x3436a8015027e 0xaa020c16f002e) (w 0x188c5c6865d0e32 0x190c45183e90aba 0x4fc0b080f30bda 0x3436a80150012)) (q (w 0x4fa015c04102de 0x39202bc0410c86 0x164077800f0676 0xb5413585ed0b5a) (w 0x5e45c588c310be 0x15c45181290506 0x328c411871f0dea 0x137c046803700be))) (q (q (w 0x1b5409f80a30056 0x540b78017001a 0x2402086850616 0x2a740fa831e801b) (w 0xb2430f820905d2 0x17ac09f800d0556 0x540b7801700ce 0x3600480410d0a)) (q (w 0xf3c0d485ad015d 0x1340e540158222 0x191c0b38cc90bb6 0x540d484530cd2) (w 0x44408e83cd079e 0x5609f800d0012 0x34078806d011d 0xa4c08c4017827e)))) (q (q (q (w 0xae00385f10796 0xcc31485470af1 0x134446080490cba 0x1f42af885d036e) (w 0x1c015817d01da 0x58403380090bda 0xe7c0a48017011a 0x23c00a85eb0146)) (q (w 0x5bc09f800d01e2 0x22840b480488057 0x187c42e811900fa 0x58401582d30592) (w 0xe7c0a48017011a 0x5bc00a80670bd6 0x4fc00680f1011e 0x1c14940178146))) (q (q (w 0x52400481271186 0x23c00b86d5073e 0xf2c09f800d01e2 0x5c36a88a306d6) (w 0x230a004c13f001a 0x6c2af81b706ba 0x17ac00b86d500ce 0x34078808f002a)) (q (w 0x6e0be816f027e 0x2400d804312f9 0x5c36a839f0292 0x4fc00680f1011e) (w 0x45c02481308013 0x76c30f816906c6 0x208c3a982ab0876 0x23c09388c30d16)))))) (q (q (q (q (q (w 0x5bc00a85eb01e2 0xb24006839f0292 0x5c36a813f0012 0xc9c07083068037) (w 0x76c00d88a30386 0x2f2421d81a905ca 0x2415582bd0c3e 0x17ac34588230ea6)) (q (w 0x3c4047816f002a 0x5c36a813f001a 0x169c244800e8013 0x3628b850b0822) (w 0x120c0c385ff0b0d 0x3420885a7001e 0x133409885170a16 0x24038813f0012))) (q (q (w 0x5607e849e8013 0xa7200bc6491265 0x2040418531051e 0x13c14f81d48037) (w 0xce16b82da8057 0x16fa01bc1151839 0x18ac0e081b5006a 0x76c08a825a806b)) (q (w 0x3cc4a882fd07c2 0xec2db40419416 0x189c4da866f14fe 0xe34262403b8bfa) (w 0x2344bc4043850e 0x132412c404993e6 0x1362d982111066 0x163c64b82ef001d)))) (q (q (q (w 0x76c2778d64809f 0x1d40a5844f0e32 0x189c19f86a7009e 0x25b403389ef136a) (w 0x21fc079804d0a2e 0xd9c0238036809f 0x8444198a0f0992 0x145c08640378b66)) (q (w 0x11e26f804f006e 0x12744f980490aa6 0x1264f989a313e6 0x12428d804d0ae9) (w 0x91a024c9f30aa6 0x49c4938319159e 0x18b450685011a4a 0x163c45f8053009a))) (q (q (w 0x13e1db887f0aea 0x268438c8a0b0179 0x145c4bc855d08fa 0x21fc075804b0a1e) (w 0x14e4f98049113e 0x159c2d98211001d 0x13c02980578aea 0x14e2a989f30092)) (q (w 0x27cc024804f00ad 0x4344d040578aa6 0x143c28b89790aba 0x12444f805300ae) (w 0x132024c55313e6 0x1242a9804d8a36 0x268c4f9849d13e6 0x177c01d404993e6))))) (q (q (q (q (w 0x14e0fe83928077 0x16002863f124d 0x15e2c4858d0845 0x3144279852f1a65) (w 0x145c4f3405f89a6 0x143c02f406d8aa6 0x25e4287821100ae 0x26842a9889f0aba)) (q (w 0x12449e806d000a 0x49c321892680bf 0x17c43f8325117e 0x17e4f98049127a) (w 0x146c2a980570b41 0x7fc4d0855d12f2 0x126024893d00be 0x227c02bc51b00b5))) (q (q (w 0x17c573805f0092 0x194c2e98ca88093 0x19e40158ca880b7 0x249a015c0510ca6) (w 0x141a028c87f024e 0x3a02fc6870b1e 0x1b628b850b01fe 0xa0c42d84d100e5)) (q (w 0x12434c86b90c46 0x20dc3b9871d06ae 0x268416b81790dea 0x268c43f893d000a) (w 0x1bc034889e80df 0x21fc0ac893d12da 0x32c153861080df 0x82413d827d0062)))) (q (q (q (w 0x134429e83cd0756 0x18ac13a802e8063 0x24c08a83ad006a 0x1404686430222) (w 0xd649e806f124e 0x1334040800d1881 0xd649e8111006a 0x134416982e7131d)) (q (w 0x161442d80530c46 0x227c34c835b02f2 0x14445f83251346 0x249c16b808d12f2) (w 0x144d08957132a 0x21fc01a8067127a 0x16c13a83e680a3 0x34bc015825d001e))) (q (q (w 0x170c1988547137e 0x168c13581af0366 0xb4c2c783ab078e 0x6dc42d88bf09a2) (w 0x2e3438c847d0506 0x24f4002804902fa 0x2344bc80f300a2 0xd601a887f12da)) (q (w 0x142029c325113d 0xd444f896d0c86 0x342c34035927a 0x49c4938413099a) (w 0x24f414c88bf00aa 0x3601a85ff10fe 0x1c6426080e30111 0x25e408680410746)))))))) (q (q (q (q (q (q (w 0x21fc006862707fa 0x3201ac11512da 0x1464d180418dae 0x227c1a680350ae9) (w 0x2340864035801a 0xd400685750ae6 0x25e452b847c806b 0x12c075808d00b7)) (q (w 0xd40068049113e 0x11c4bc403590fe 0xd40068573011a 0x2f5201ac00d0aea) (w 0x1b402781d30cea 0x3434384130746 0xd404080350a2e 0x249c1c681328093))) (q (q (w 0x3cc1a080490556 0x227c43f844112f2 0xd44d1800d0096 0x12402889a08093) (w 0x145c2b980368093 0x268c24e8049006a 0x104c4934037801a 0x263c14d80430c96)) (q (w 0xd042ff80551442 0xdc2208979001a 0xd44d184cd113e 0xdc02089a0806f) (w 0x15cc02340379346 0xdc2208979001a 0x344d1849d006a 0xae01581b2801b)))) (q (q (q (w 0x7ba01ac6030d69 0xf340e883cf08ee 0x146c57881ff0222 0x1b3401a88be806f) (w 0x1ddc3ff8d590736 0xdc2f484af0ed6 0x227c1ab896d124e 0x268c4c7808d12f2)) (q (w 0x24f400681ff1342 0x17c01488be806b 0xde006851b0616 0x163c053859308d9) (w 0x9a2020c1ff0a36 0x18e400786d30af6 0xc4c0fa85d901fe 0x1a6402088bf0736))) (q (q (w 0x20e42d685ed1346 0x1a0c257876b0eee 0xdc493803505ae 0x2bc4046835712f2) (w 0x24f428d81ff1342 0xd64b6889f001a 0x146c0268af10745 0xd601a8575001a)) (q (w 0x5b457880fb1065 0xde01a800d0a3e 0x219441483b912b1 0xd428f84cd006e) (w 0x360068057001a 0x1ad457780a70c5d 0x16fc24287cc806b 0x42431581c101ea))))) (q (q (q (q (w 0x27cc006403784a6 0x7240c080f4801b 0x10e36489848083 0x342334047801a) (w 0x117426084fc8093 0xc61698030809b 0x1972027c643113d 0x134064405189a2)) (q (w 0x1e42b682d30c3e 0x32202ac685001a 0xb4c30f81690356 0x1ffc1d940578756) (w 0x1c5c33181df03ba 0x70c141835b089e 0xd5c07585e900ce 0x69c011824480bf))) (q (q (w 0x9ac2a0806d98ce 0x255c44f805f10b6 0x144d0887f132a 0x344c2898f080e) (w 0x325c1a5405f92da 0x914011838a80df 0x17c2b6804d00de 0x70c54c82828047)) (q (w 0x168c42d815b0aa6 0x13042c8826b0356 0x912026c87f01d6 0x2e42f681b300b2) (w 0xb540ed814304ae 0x216c0e1835b089e 0x1b41ab887f01d6 0x227c1ab804d0a82)))) (q (q (q (w 0x694033802300aa 0xeac4b680051342 0x261443f812f124e 0x1732011c93d001a) (w 0x198c40086f50236 0x25c2d78b8d0faa 0x11e407983570aba 0x1bc26785a6809b)) (q (w 0x17a4026889f0346 0x263c20380e9034a 0x4b44b6899512ae 0x21fc09789270756) (w 0x14dc4bc893d130a 0x14202ac00d0046 0x188c0e1885b05a6 0x3cc2ae83e900b6))) (q (q (w 0x26144bc847910fe 0x15c2f74051801a 0x16b41948051113e 0x154342806b0bda) (w 0x4bc49383ab0046 0x24f443f800d130a 0x25e42d780528047 0xb5c02e89a100e2)) (q (w 0x24f40068985124e 0x30142a040518046 0x216a029cd070a46 0x1c7c5a482d300c2) (w 0x25c1f487d50c46 0x344c280051342 0xeac0d2804f10fe 0x8c028805312f2)))))) (q (q (q (q (w 0x344c28583127a 0x2d2c023402390fe 0x55a011c023008f 0x13e295846902f6) (w 0x18c0498115005d 0xdb413a827d0036 0xf3c00283cd065e 0x1649e80230222)) (q (w 0x42c034818f12f1 0x344c2893d000a 0x892002c0470046 0x18c4bc81a50052) (w 0x2d6c002830b0046 0x164b680491342 0x16002801b0045 0xe2c00982450315))) (q (q (w 0x8c293800d130a 0x24f4204849c8037 0x6e00d8926805f 0x14ec271867d01ad) (w 0x24f2023c40706b2 0x268c0c781f9064a 0x249c16b85af113e 0x261400d897908f2)) (q (w 0xa45a3401b801a 0x6c185896d0046 0x344c289a308f2 0x16e42f1818480a3) (w 0xaac16981f510b6 0x2941e6831503b6 0x24f437a83ab05fa 0x1b5c45f86230faa)))) (q (q (q (w 0x1441f4835716e6 0x149c4bc847901ee 0x14011800d130a 0x1464d1801b12da) (w 0x1b4a029c6cb1279 0x1bd441c80210c7a 0xf8421a87b70f5e 0x21c070803d09e2)) (q (w 0x2c08784f30706 0xa42a4897902ae 0x22fc2ca84b70af6 0x13a425185a70b42) (w 0x144185899512ae 0x17a40068985080e 0x8c002885b00ca 0x25b44d1898f0036))) (q (q (w 0x19040ea83148043 0x8c00d80050016 0x15042cc853e8017 0x9f401489790026) (w 0xeac1048271117e 0xefc2e180210016 0xd5c34c86d7127a 0x344c2805d1342)) (w 0x14400d830b0046 0x2e4b6889f1346 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,544992185599828009),(1,9150287705672744869909),(2,136347495342120),(3,15503564852),(4,121),(5,74961887219186612271251509),(6,14429388853),(7,14631420108),(8,100609676443681),(10,9076662876009137332276),(11,7896161332229927927872),(12,139102986289204),(13,136351656640565),(14,16711360552),(15,59487618260805784150692458093424746520),(17,136349643374645),(18,963883033689268357),(19,1004421478455279775),(21,569519521387264314459261493289),(22,16710942744),(23,9150544432843952480376),(24,12953510033),(25,11363757329598632009769),(26,69521278381153045345198233),(27,8560325194677182898216),(28,15503646772),(29,9335174018563479871529),(31,16980492489),(32,70126183859674299409661992),(33,136353804157048),(34,15503696045),(35,95042366073930910531760063616798252182774048496959494),(36,139104864895029),(37,9150287705672744706081),(38,1182081070102337362739468706817287882618904582),(39,1117009819066376312),(41,1116998269227958359),(46,2072663),(63,71939794170722952454520884),(69,1139547059529130104),(70,1761493),(77,16711876648),(78,16712122408),(84,609136623999638260204197675048),(85,103366374359080),(86,74357645737891867718705328),(88,963886880704634934),(90,9076667382909312073768),(96,118210990121106),(97,2072825),(98,11073388584),(102,16710549528),(104,117659959279641),(108,9335047911177783246888),(109,1139508573870653492),(111,139105067139236),(115,16980295766),(120,12953264180),(124,3136275284443835736069),(126,84122639949876),(130,139103053734094),(131,1491011),(136,12953460776),(138,1908776),(156,1135025867581939868),(167,100617059360808),(175,2150128559605231334346751075393563),(177,136905708208168),(182,14698487961),(185,116556286296088),(186,2039880),(187,1117010369560707136),(200,10268688504),(204,16712015912),(211,14765719697),(212,106115557081140),(228,1044931881714614312),(240,774709854475821097),(252,69824827531329),(275,120411020501151),(287,13758963876),(290,1117015316825890936),(300,9335169512766306910328),(302,12483674284),(305,22747005673417510348809028493978369634625839767577),(345,127006546518188),(347,138003206561990),(351,12013690932),(352,106115691372596),(369,12282388532),(374,16644751446),(377,1139528367697231896),(380,100615582687284),(387,846774597487591476),(390,257515709381291294091886362632),(391,9113736524087724113972),(392,124825649627337669183266871),(398,135252682399796),(405,106114684592287),(412,138552828133500),(416,16980189360),(420,16913473660),(430,12953313332),(431,255041945365640247503338283028),(434,139100906020916),(443,139100905906228),(450,117658012811350),(451,14899814553),(453,14497259725),(455,139101711081625),(463,12953509940),(464,1787976885251530756),(479,12953551031),(491,100066162040857),(502,14362550358),(505,2576128491667288976621953020477446),(506,1044947826982265005),(510,16980304085),(519,106114684649631),(521,1044953324943122615),(526,9076874545193301696678),(528,1139547059529613432),(534,119688268305299409180672066),(552,105015642783903),(556,16980582613),(568,131407143190700),(570,131404123218092),(572,8322211925),(573,1135007169977704473),(574,693321382779867144933582512148),(579,188022327484495),(587,9076694401208206639236),(588,139100905914420),(596,1139548157161881652),(600,138546787024920),(624,86871619854391),(627,136903425425432),(649,16711868629),(656,16711868569),(677,16980082875),(678,7181353014),(682,1116992771199787039),(690,139100100599860),(703,135252212572212),(705,1116979577060253721),(729,2072795),(763,1139542110049198132),(765,100064014557209),(780,16979828788),(793,1139528367697477686),(801,12953510045),(805,131407076245678),(882,1787965337157812228),(884,117656200339481),(885,1823994134176776196),(910,3514649),(914,3416349),(935,3481897),(942,1819512527466643500),(955,3383607),(985,3481929),(1023,3383655),(1032,14899937487),(1033,2941271),(1238,3383639),(1242,16980590812),(1251,67),(1256,3416405),(1261,864791189852258329),(1271,16980345020),(1273,2040023),(1286,16980222140),(1308,11437553318590417354790),(1343,139103792021668),(1359,2040021),(1369,89464347903039054343880729),(1370,2040009),(1372,2040054),(1373,2039991),(1382,2040039),(1390,314470321470415540720478142508),(1394,2040024),(1395,2039961),(1419,16980590780),(1438,138004548583588),(1443,1116998269227999352),(1445,136347831435329),(1453,136352327770232),(1470,1540287703718486089),(1481,108202698242201285109932073),(1502,99135754491495030974652441),(1532,963857187447693337),(1562,89464347903039054343864345),(1620,968378385771675814),(1626,954875284611965077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2614005803100a5 0x2e4d1801b001a 0x6c1df80450565 0x261402e89a1168e) (w 0x2e00589a3001a 0x6c0058643005d 0x7e44bc40138046 0x24f400689850026)) (q (w 0x268c00d800b0c86 0x8fc1fa81e08017 0xe1c12280250bfe 0x2c00286d7127a) (w 0x34011808b1342 0x13c09c40059346 0xe1c024816d0b2a 0x8c0058531000a))) (q (q (w 0x190c2aa4013801a 0x1445f86d7127a 0x8c009838f1342 0x344c289a30016) (w 0xb40978920800b 0x2b9c43d400b959a 0x6e57388828027 0x261a010c38510ed)) (q (w 0x2b9400240238186 0x94c02040258a4a 0x22dc014c32b081e 0x664566830b024e) (w 0x3400289350222 0x1455d800d123e 0x1400680230dae 0x247a017c00d1312)))) (q (q (q (w 0x26240ba8abb04c6 0x25fc4c0894b126a 0xbc0068005159a 0x1400680230dae) (w 0x4bc017c00d1312 0x26c2928abb123a 0xa41eb4031800a 0x4440028199159a)) (q (w 0xa60028abb005e 0x2aec01489db005d 0x37c4da4029800a 0xa40fc802e807b) (w 0x2aec01785fb0062 0x15ac01d4029800a 0x3409789150c66 0xc6014802f000a))) (q (q (w 0x2e002800b005d 0x89c0138811001d 0x10b2007c5250716 0x27444d684e5090e) (w 0xf9438c87170dca 0x3cc1af814b061a 0x4b4068800f123a 0x19c083800d0246)) (q (w 0x4bc49184070bd2 0x9e002802f0052 0x222c425856d034d 0x3c45581b7037a) (w 0x12e4216400f8a4a 0x27443d984e5177a 0xfcc5be87d90fb6 0x1343728731039a))))) (q (q (q (q (w 0x4a4096812307ca 0x3c48e80f306be 0x4bc2038923004e 0xc423d800b0bd2) (w 0x1401781070052 0x2472005c00502ea 0x1b5c23c834908b2 0x2c0178005025e)) (q (w 0x1455d802f0bf6 0x3e22c83488017 0x2c0b980250009 0x103c270886a804b) (w 0x9426f80371576 0x8456681990856 0x3400e886d0222 0x220a013c00b000a))) (q (q (w 0x9c002801d03f2 0x340058021004a 0x2df4409801e803b 0x17a421585810c76) (w 0x1dac3668310803f 0xe541cc875d0066 0x2b3400f842d008e 0xe840fe801308f2)) (q (w 0x17a420381350dd6 0x271c07c8005005a 0x8401282d7027a 0x6c00e800d0016) (w 0x14573800b000a 0x5d4002800b019a 0x261a002c009000a 0x163c015400b81ce)))) (q (q (q (w 0x4e2288ca8801b 0x6e209829b0c95 0xff400485131341 0x31408a803c803b) (w 0x24021401f800a 0x152a00ec01d0043 0x72012c00506ca 0x7636b800f801e)) (q (w 0x21fa013c3ed10ed 0x2449e40298012 0xa200ec01d0057 0x76002801d01e2) (w 0x74016c0091345 0x240468984803b 0x245a5800e805f 0x74097802e801f))) (q (q (w 0x24f4002839e803b 0x740048927001e 0x11e4011400f953e 0x8e00784e6803b) (w 0x8c017c00912f1 0x130406c4023801e 0x7e002801f020a 0x3f2018c005060d)) (q (w 0x1415f4033800a 0xee00282e2806f 0x6a201ec00506ed 0x142b24041800a) (w 0x11600284988087 0x12a2023c0050639 0x142fb4049800a 0x13e0028618809b)))))) (q (q (q (q (q (w 0xc3a028c00505f1 0x1400c4053800a 0x15600282c08033 0xe202bc00501b5) (w 0x1403f4039800a 0x16e00284b080b3 0xd72003c005000d 0x14062405d800a)) (q (w 0x18600280f080bf 0x15fa008c0050021 0x140554063800a 0x56002801480d3) (w 0x9a002c0050169 0x8c23c805b003e 0x1ae027805a804f 0xdc019805704b9))) (q (q (w 0xfc06080250536 0x134412c40338682 0xada01bc51b0a42 0xcfc5c98b170802) (w 0x1e5418983c10cc6 0x1d2c3a787770ffe 0x216c15a8065045a 0x22fc2f481bb006e)) (q (w 0xd4004889f12da 0xe34019851b0b66 0x148403581fd0b82 0x16c01184790016) (w 0x2c290802b004e 0x9e011847900c2 0xbcc019c9f30051 0x9e02d800f004e)))) (q (q (q (w 0x11e400585210059 0x2e01380231106 0x1484030800916b5 0x2436b8190804f) (w 0x2b9c0bb40358016 0x3c0308027006a 0xce01980278016 0x220c36b805d10d9)) (q (w 0x9c019887709c2 0x11c402c400b8016 0x263a003c00f000e 0x944f980070012) (w 0x16c23c862701ce 0x2c4d180230dae 0x2b9c49e800915ce 0xa2011c0610012))) (q (q (w 0x2c0118879159a 0x7c00489a08017 0xb436b801f93e6 0x10c23a402393e6) (w 0x9e012803f0682 0x172c2ab855b15b9 0x198c16e84e50562 0x1ffc3a78a39045a)) (q (w 0x1c5c38d89d10eee 0x11f403385e90e32 0xc025802712da 0x25e44d0804f113e) (w 0x41c00781fd0012 0x1a013c14513e6 0x263c4d08627004a 0xb44f980270012))))) (q (q (q (q (w 0x2c01186d713e6 0x1082003c9f3005a 0x8e00783390186 0x17c00780530139) (w 0x1b5c0114027822a 0x1c37480070012 0x49c00540078016 0x8c02e88be8047)) (q (w 0x27cc0048007127a 0x9e55a80268047 0x2fe2019c12f1269 0x8c019812f00ba) (w 0x58a003c00b000e 0x249a005c67f0a32 0x8e00389f30012 0x1b5c48a805d01a1))) (q (q (w 0x24a44938ae710d6 0x3c01186330162 0x1e003892b000e 0x7619c801d0841) (w 0x114334814f0151 0x3c4bd811514fe 0x1c034805f0076 0x7c004801c8047)) (q (w 0x245a5800f0046 0x53c0e4401d804e 0xaa00fc1110082 0x1a434380050016) (w 0x5da002c01d000e 0x3c08a8027003e 0x74003806900be 0x3c0174005800a)))) (q (q (q (w 0x125c15b80488017 0x14400a851b00c6 0x9400386870076 0x2c3438ab8802b) (w 0x1144006400b800e 0xd042ff801a801b 0x6e0038039007e 0x41433884c10159)) (q (w 0x1c34389ef162e 0x13420e401d8c4e 0x1a1c01d89ef0032 0xf8c0af4019800e) (w 0x414275818d0922 0x19641dd80190aa6 0xac415a885b09a2 0x13ec2a682ab055a))) (q (q (w 0x227c31389570616 0x1c644e8872512da 0x21fc027800308fa 0x6c00583b7002a) (w 0x6600280070022 0xc400fccb51679 0xcfc0ed8a0d162e 0xe4400c83c1186a)) (q (w 0x17a4313803b001e 0x1d3c01c898f12da 0x11f438e87970e36 0x5443f804f0006) (w 0x4400d800b076e 0x3200cc005000e 0xe4155801d007a 0x7a006c007000a))))))) (q (q (q (w 0xf402b8049141a 0x7d40ed801304a6 0x22fc0068ab3186a 0x17a438d874f0032) (w 0x9443f896d08fa 0x189c00a801b0006 0x244c789a1009e 0xedc01c803b001e)) (q (w 0x1400580070022 0x244d186d7005a 0x44d1400393e6 0x1400380391326) (w 0x82000c00f005e 0xbb2005c6d70006 0x2aec001800b0002 0x179c00b4001800e))) (q (q (w 0xa2001c937127a 0x2e000802b00c2 0x261402a8687008d 0x40038009127a) (w 0x340048582801b 0x3c00140098016 0x400280070072 0x22000c00d09f6)) (w 0x1c55d800100ba 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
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
  have u75 := (R u11 Z512 11)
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
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3786,(R u1 Z3 1),(R u1 Z3 1)⟩,Z954,Z1765,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z186,Z3938,Z186,Z186⟩,Z1128,(R u101 Z1934 101),(R u121 Z3029 121)⟩,⟨⟨Z491,Z4037,Z491,Z491⟩,(R (R Z1336 u92 92) u122 122),Z2202,Z3384⟩,⟨⟨Z680,Z4127,Z680,Z680⟩,Z1551,Z2399,Z3598⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,Z990,Z1809,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3959,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u57 Z3118 57)⟩,⟨⟨(R u11 Z515 11),Z4058,(R u11 Z515 11),(R u11 Z515 11)⟩,Z1447,Z2259,Z3445⟩,⟨⟨(R u11 Z735 11),Z4165,(R u11 Z735 11),(R u11 Z735 11)⟩,Z1575,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3637⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3892,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1040 u92 92),Z1857,(R Z2829 u56 56)⟩,⟨⟨Z375,Z3979,Z375,Z375⟩,Z1219,(R u120 (R u112 Z2045 112) 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u11 Z534 11),(R Z4078 u127 127),(R u11 Z534 11),(R u11 Z534 11)⟩,Z1501,(R u37 Z2290 37),Z3500⟩,⟨Z785,(R Z1627 u28 28),Z2594,Z3668⟩⟩,⟨⟨⟨Z158,Z3918,Z158,Z158⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨Z459,Z4018,Z459,Z459⟩,Z1256,Z2135,Z3318⟩,⟨⟨(R Z640 u5 5),(R Z4102 u127 127),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1530,(R u112 Z2356 112),Z3528⟩,⟨(R Z906 u50 50),Z1712,Z2646,Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,Z1774,(R u120 Z2690 120)⟩,⟨⟨Z191,Z3944,Z191,Z191⟩,(R u21 Z1133 21),(R u101 Z1939 101),Z3052⟩,⟨⟨Z497,Z4043,Z497,Z497⟩,(R (R Z1340 u92 92) u122 122),(R Z2220 u75 75),Z3412⟩,⟨⟨Z690,(R Z4132 u127 127),Z690,Z690⟩,Z1558,(R u112 Z2409 112),Z3606⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1011 u28 28),Z1817,(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z331,Z3964,Z331,Z331⟩,Z1180,(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨⟨(R u11 Z519 11),Z4063,(R u11 Z519 11),(R u11 Z519 11)⟩,(R u21 Z1464 21),Z2263,Z3458⟩,⟨Z748,Z1584,Z2488,Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3901,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1048 21),Z1868,(R u120 Z2842 120)⟩,⟨⟨(R Z401 u80 80),Z3985,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u120 Z1223 120),(R u120 (R u112 Z2051 112) 120),(R u64 Z3214 64)⟩,⟨⟨(R u11 Z567 11),Z4082,(R u11 Z567 11),(R u11 Z567 11)⟩,Z1510,(R u101 Z2313 101),Z3506⟩,⟨Z794,(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z2615 u59 59),Z3696⟩⟩,⟨⟨⟨Z163,Z3923,Z163,Z163⟩,(R u21 Z1083 21),(R u101 Z1896 101),(R u121 Z2936 121)⟩,⟨⟨Z469,Z4022,Z469,Z469⟩,(R u121 Z1274 121),(R (R Z2142 u41 41) u58 58),Z3323⟩,⟨⟨Z647,Z4108,Z647,Z647⟩,Z1537,(R u112 Z2366 112),Z3560⟩,⟨(R u114 Z924 114),(R Z1737 u50 50),Z2657,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,Z1791,Z2700⟩,⟨⟨Z284,Z3948,Z284,Z284⟩,(R u21 Z1144 21),Z1958,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z501,Z4048,Z501,Z501⟩,(R u11 Z1358 11),Z2251,Z3425⟩,⟨⟨Z697,Z4152,Z697,Z697⟩,Z1563,(R u112 Z2417 112),Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1016,(R Z1839 u44 44),(R u120 Z2795 120)⟩,⟨⟨Z336,Z3968,Z336,Z336⟩,Z1193,(R u101 Z1999 101),(R u64 Z3161 64)⟩,⟨⟨(R u11 Z524 11),Z4067,(R u11 Z524 11),(R u11 Z524 11)⟩,(R u85 Z1481 85),(R u112 Z2267 112),Z3471⟩,⟨(R Z774 u80 80),Z1596,(R u114 Z2580 114),Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u120 Z2901 120)⟩,⟨⟨Z406,Z3995,Z406,Z406⟩,(R u120 Z1227 120),(R u120 (R u112 Z2057 112) 120),Z3231⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z4090,(R (R Z613 u75 75) u80 80),(R (R Z613 u75 75) u80 80)⟩,Z1514,Z2325,Z3514⟩,⟨(R Z803 u48 48),Z1659,Z2627,Z3712⟩⟩,⟨⟨⟨Z176,Z3927,Z176,Z176⟩,(R u85 Z1104 85),Z1905,(R u121 Z2940 121)⟩,⟨⟨Z474,Z4028,Z474,Z474⟩,Z1296,(R Z2164 u122 122),Z3328⟩,⟨⟨Z660,(R Z4113 u127 127),Z660,Z660⟩,Z1541,(R u112 Z2370 112),Z3568⟩,⟨(R u114 Z929 114),(R u114 Z1752 114),(R u114 Z2676 114),Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,Z35,Z35⟩,(R Z983 u81 81),Z1799,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z288,Z3954,Z288,Z288⟩,(R u85 Z1158 85),(R u37 Z1970 37),(R u57 Z3106 57)⟩,⟨⟨Z505,Z4052,Z505,Z505⟩,(R (R Z1390 u75 75) u92 92),(R u112 Z2255 112),Z3433⟩,⟨⟨(R Z720 u80 80),Z4158,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1571,(R u112 Z2463 112),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1036 u92 92),(R Z1843 u44 44),Z2806⟩,⟨⟨(R Z349 u69 69),Z3974,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1215 120),Z2018,(R Z3183 u58 58)⟩,⟨⟨(R u11 Z530 11),Z4073,(R u11 Z530 11),(R u11 Z530 11)⟩,(R u85 Z1490 85),Z2276,Z3493⟩,⟨Z779,Z1620,(R (R u114 Z2589 114) u122 122),Z3661⟩⟩,⟨⟨⟨Z151,Z3913,Z151,Z151⟩,(R u85 Z1066 85),(R u37 Z1885 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4011,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),(R u121 Z2102 121),(R u64 Z3271 64)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4098,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1520,Z2346,Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),Z2642,Z3718⟩⟩,⟨⟨⟨Z181,Z3933,Z181,Z181⟩,(R u85 Z1109 85),(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨⟨Z479,(R Z4033 u127 127),Z479,Z479⟩,(R (R Z1312 u28 28) u58 58),(R Z2169 u122 122),Z3351⟩,⟨⟨(R Z669 u69 69),Z4121,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1545,Z2380,Z3574⟩,⟨Z943,Z1756,(R u120 Z2680 120),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,Z957,Z1770,(R u114 Z2687 114)⟩,⟨⟨Z187,(R Z3939 u127 127),Z187,Z187⟩,Z1129,(R u101 Z1936 101),(R u121 Z3039 121)⟩,⟨⟨Z492,Z4038,Z492,Z492⟩,(R (R Z1337 u92 92) u122 122),Z2217,Z3385⟩,⟨⟨Z683,Z4128,Z683,Z683⟩,Z1553,Z2400,Z3601⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,Z1811,Z2753⟩,⟨⟨(R Z298 u69 69),(R Z3960 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),(R u101 Z1986 101),(R u57 Z3124 57)⟩,⟨⟨(R u11 Z516 11),Z4059,(R u11 Z516 11),(R u11 Z516 11)⟩,(R u21 Z1452 21),(R u112 Z2260 112),Z3446⟩,⟨⟨(R u11 Z736 11),(R Z4166 u127 127),(R u11 Z736 11),(R u11 Z736 11)⟩,Z1579,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3639⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3895,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R Z1041 u92 92),Z1865,(R Z2830 u56 56)⟩,⟨⟨Z376,(R Z3980 u127 127),Z376,Z376⟩,Z1220,(R u112 Z2046 112),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u11 Z538 11),Z4079,(R u11 Z538 11),(R u11 Z538 11)⟩,Z1503,(R u37 Z2296 37),Z3501⟩,⟨Z788,Z1634,Z2606,Z3670⟩⟩,⟨⟨⟨Z159,Z3919,Z159,Z159⟩,(R u21 Z1078 21),(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨⟨Z462,Z4019,Z462,Z462⟩,(R u121 Z1265 121),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3319⟩,⟨⟨(R Z643 u5 5),Z4103,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1532,(R u112 Z2358 112),Z3534⟩,⟨(R Z908 u50 50),Z1723,Z2647,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,Z1775,(R u120 Z2691 120)⟩,⟨⟨Z247,Z3945,Z247,Z247⟩,(R u21 Z1141 21),(R u101 Z1940 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z498,Z4044,Z498,Z498⟩,Z1341,(R Z2221 u75 75),Z3417⟩,⟨⟨Z692,Z4148,Z692,Z692⟩,Z1559,(R u112 Z2412 112),Z3608⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3870,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1013 u28 28),Z1818,(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z332,Z3965,Z332,Z332⟩,Z1182,(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨(R u11 Z520 11),(R Z4064 u127 127),(R u11 Z520 11),(R u11 Z520 11)⟩,(R u21 Z1467 21),Z2264,Z3467⟩,⟨(R (R Z771 u75 75) u80 80),Z1585,(R Z2511 u50 50),Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1050 21),Z1869,(R Z2858 u127 127)⟩,⟨⟨(R Z403 u80 80),Z3987,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u120 Z1224 120),(R u112 Z2052 112),(R u64 Z3219 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4083,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1511,(R u101 Z2317 101),Z3508⟩,⟨(R Z800 u48 48),(R (R Z1656 u80 80) u128 128),(R Z2616 u59 59),Z3707⟩⟩,⟨⟨⟨Z172,Z3924,Z172,Z172⟩,(R u21 Z1084 21),(R u101 Z1898 101),(R u121 Z2937 121)⟩,⟨⟨Z471,Z4023,Z471,Z471⟩,(R u121 Z1277 121),(R (R Z2143 u44 44) u58 58),Z3325⟩,⟨⟨Z648,Z4109,Z648,Z648⟩,Z1538,(R u112 Z2367 112),Z3563⟩,⟨(R u114 Z925 114),Z1749,Z2667,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,Z979,Z1796,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z285,Z3949,Z285,Z285⟩,Z1154,(R u37 Z1959 37),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z502,(R Z4049 u127 127),Z502,Z502⟩,(R (R Z1363 u28 28) u59 59),Z2252,Z3427⟩,⟨⟨Z702,(R Z4153 u127 127),Z702,Z702⟩,Z1565,Z2421,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1018,(R Z1840 u44 44),(R u114 Z2796 114)⟩,⟨⟨Z343,Z3969,Z343,Z343⟩,Z1194,(R u101 Z2000 101),(R u64 Z3162 64)⟩,⟨⟨(R u11 Z525 11),Z4068,(R u11 Z525 11),(R u11 Z525 11)⟩,(R u85 Z1482 85),(R u112 Z2268 112),Z3488⟩,⟨(R (R Z775 u75 75) u80 80),(R Z1603 u127 127),(R u114 Z2583 114),Z3656⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u37 Z1876 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3997,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u120 Z1228 120),(R u121 Z2093 121),(R Z3237 u59 59)⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z4092,(R (R (R Z614 u75 75) u80 80) u92 92),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,Z1517,Z2329,Z3515⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),Z2630,Z3713⟩⟩,⟨⟨⟨Z177,Z3928,Z177,Z177⟩,(R u85 Z1106 85),(R u37 Z1906 37),(R u121 Z2941 121)⟩,⟨⟨Z475,Z4029,Z475,Z475⟩,Z1305,(R Z2166 u122 122),Z3331⟩,⟨⟨(R Z665 u69 69),Z4114,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1542,(R u112 Z2371 112),Z3569⟩,⟨(R Z930 u81 81),Z1753,(R u114 Z2677 114),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z985 u81 81),Z1800,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z289,Z3955,Z289,Z289⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R u57 Z3111 57)⟩,⟨⟨Z506,Z4053,Z506,Z506⟩,(R (R Z1391 u75 75) u92 92),(R u112 Z2256 112),Z3436⟩,⟨⟨(R Z723 u80 80),Z4159,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1572,(R u112 Z2472 112),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1037 u92 92),(R Z1844 u44 44),Z2823⟩,⟨⟨(R Z352 u69 69),Z3975,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1216,(R (R Z2035 u48 48) u56 56),Z3194⟩,⟨⟨(R u11 Z531 11),Z4074,(R u11 Z531 11),(R u11 Z531 11)⟩,(R u85 Z1493 85),(R u37 Z2278 37),Z3495⟩,⟨Z780,(R u64 Z1621 64),(R (R u114 Z2591 114) u122 122),Z3663⟩⟩,⟨⟨⟨Z155,Z3915,Z155,Z155⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4013,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1245 57),(R u121 Z2106 121),(R u64 Z3277 64)⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,Z1524,Z2347,Z3522⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2643,Z3721⟩⟩,⟨⟨⟨Z182,Z3934,Z182,Z182⟩,(R u85 Z1110 85),(R u37 Z1912 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z480,Z4034,Z480,Z480⟩,(R Z1313 u58 58),Z2170,Z3359⟩,⟨⟨(R Z670 u69 69),Z4122,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1546,Z2382,Z3577⟩,⟨Z944,(R u114 Z1757 114),Z2682,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3791,(R u1 Z7 1),(R u1 Z7 1)⟩,Z962,Z1771,(R u114 Z2688 114)⟩,⟨⟨Z188,Z3941,Z188,Z188⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R u121 Z3040 121)⟩,⟨⟨Z495,Z4039,Z495,Z495⟩,(R (R Z1338 u92 92) u122 122),(R Z2218 u75 75),Z3390⟩,⟨⟨Z684,Z4130,Z684,Z684⟩,Z1554,Z2401,Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3865,(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,Z1813,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R Z323 u5 5),Z3961,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),(R u101 Z1987 101),Z3129⟩,⟨⟨(R u11 Z517 11),Z4060,(R u11 Z517 11),(R u11 Z517 11)⟩,(R u21 Z1456 21),(R u112 Z2261 112),Z3452⟩,⟨⟨(R u11 Z741 11),(R Z4167 u127 127),(R u11 Z741 11),(R u11 Z741 11)⟩,Z1580,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3641⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3897,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1044 21),Z1866,(R u120 Z2838 120)⟩,⟨⟨Z377,Z3981,Z377,Z377⟩,(R u120 Z1221 120),(R u112 Z2048 112),(R Z3209 u122 122)⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,Z1506,(R u101 Z2304 101),Z3503⟩,⟨Z789,(R (R Z1653 u80 80) u92 92),Z2607,Z3689⟩⟩,⟨⟨⟨Z160,Z3920,Z160,Z160⟩,(R u21 Z1081 21),(R u101 Z1894 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z463,Z4020,Z463,Z463⟩,(R u121 Z1268 121),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3321⟩,⟨⟨(R Z644 u5 5),Z4104,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1533,(R u112 Z2359 112),Z3543⟩,⟨Z920,Z1727,Z2655,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,Z1782,(R u120 Z2692 120)⟩,⟨⟨(R Z270 u5 5),Z3946,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z499,Z4045,Z499,Z499⟩,(R u11 Z1353 11),(R Z2222 u75 75),Z3418⟩,⟨⟨Z694,Z4149,Z694,Z694⟩,Z1560,(R u112 Z2413 112),Z3609⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3871,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),Z1819,(R u120 Z2793 120)⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,Z1187,(R u101 Z1997 101),(R Z3155 u127 127)⟩,⟨⟨(R u11 Z521 11),Z4065,(R u11 Z521 11),(R u11 Z521 11)⟩,Z1470,Z2265,Z3469⟩,⟨(R (R Z772 u75 75) u80 80),Z1587,(R u121 (R u114 Z2516 114) 121),Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1052 21),Z1870,(R u120 Z2888 120)⟩,⟨⟨(R Z404 u80 80),Z3990,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1225,(R u120 (R u112 Z2054 112) 120),(R u64 Z3220 64)⟩,⟨⟨Z606,Z4084,Z606,Z606⟩,Z1512,(R u101 Z2320 101),Z3509⟩,⟨(R Z801 u48 48),(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z2618 u59 59),Z3708⟩⟩,⟨⟨⟨Z174,Z3925,Z174,Z174⟩,Z1102,(R u101 Z1901 101),(R u121 Z2938 121)⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,Z1288,Z2156,Z3326⟩,⟨⟨Z654,Z4111,Z654,Z654⟩,Z1539,(R u112 Z2368 112),Z3564⟩,⟨Z926,(R u114 Z1750 114),(R u120 (R u114 Z2674 114) 120),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,Z1797,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z286,Z3950,Z286,Z286⟩,(R u85 Z1156 85),(R u37 Z1960 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z503,Z4050,Z503,Z503⟩,(R (R Z1388 u75 75) u92 92),Z2253,Z3428⟩,⟨⟨Z714,Z4156,Z714,Z714⟩,Z1566,(R Z2434 u127 127),Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,Z1841,(R u114 Z2797 114)⟩,⟨⟨Z344,Z3970,Z344,Z344⟩,Z1199,Z2009,Z3168⟩,⟨⟨(R u11 Z528 11),Z4069,(R u11 Z528 11),(R u11 Z528 11)⟩,(R u85 Z1487 85),Z2269,Z3489⟩,⟨(R Z776 u75 75),(R Z1605 u127 127),(R u114 Z2586 114),Z3658⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3907,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1062 85),(R u37 Z1879 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4003,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,(R u121 Z2096 121),(R u64 Z3265 64)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4093,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1518,Z2335,Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),Z2639,Z3715⟩⟩,⟨⟨⟨Z178,Z3929,Z178,Z178⟩,(R u85 Z1107 85),(R u37 Z1907 37),(R u121 Z2942 121)⟩,⟨⟨Z477,Z4031,Z477,Z477⟩,(R (R Z1310 u28 28) u58 58),(R Z2167 u122 122),Z3339⟩,⟨⟨(R Z666 u69 69),Z4117,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1543,Z2374,Z3570⟩,⟨Z936,(R u114 Z1754 114),(R u120 Z2678 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z988 u81 81),Z1801,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z293,Z3956,Z293,Z293⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R u57 Z3112 57)⟩,⟨⟨Z507,Z4054,Z507,Z507⟩,(R (R Z1392 u75 75) u92 92),Z2257,Z3437⟩,⟨⟨Z724,(R Z4160 u127 127),Z724,Z724⟩,Z1573,(R (R u112 Z2482 112) u128 128),Z3632⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,Z1038,Z1845,Z2824⟩,⟨⟨Z365,Z3976,Z365,Z365⟩,(R u120 Z1217 120),(R u112 Z2042 112),Z3204⟩,⟨⟨(R u11 Z532 11),Z4076,(R u11 Z532 11),(R u11 Z532 11)⟩,Z1496,(R u37 Z2284 37),Z3496⟩,⟨Z782,(R u64 Z1622 64),(R (R u114 Z2592 114) u122 122),Z3665⟩⟩,⟨⟨⟨Z156,Z3916,Z156,Z156⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1889 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4015 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1248 57),Z2112,(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,Z1527,Z2348,Z3524⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2644,Z3722⟩⟩,⟨⟨⟨Z183,Z3935,Z183,Z183⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u121 Z3027 121)⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,(R (R Z1314 u28 28) u58 58),(R u11 Z2188 11),Z3372⟩,⟨⟨Z671,(R Z4123 u127 127),Z671,Z671⟩,Z1547,Z2394,Z3579⟩,⟨Z945,(R u114 Z1758 114),(R u120 (R u114 Z2684 114) 120),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3792,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,Z1773,(R u114 Z2689 114)⟩,⟨⟨Z190,Z3943,Z190,Z190⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R u121 Z3041 121)⟩,⟨⟨Z496,Z4040,Z496,Z496⟩,(R Z1339 u122 122),(R Z2219 u75 75),Z3399⟩,⟨⟨Z687,Z4131,Z687,Z687⟩,Z1556,(R Z2406 u48 48),Z3603⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,Z1814,(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨(R Z326 u5 5),Z3963,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1171 85),(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨⟨(R u11 Z518 11),Z4062,(R u11 Z518 11),(R u11 Z518 11)⟩,(R u21 Z1462 21),(R u112 Z2262 112),Z3454⟩,⟨(R u11 Z742 11),Z1582,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3898,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1046 21),Z1867,(R u120 Z2839 120)⟩,⟨⟨Z398,Z3983,Z398,Z398⟩,Z1222,(R u120 Z2049 120),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u11 Z566 11),Z4081,(R u11 Z566 11),(R u11 Z566 11)⟩,Z1507,(R u101 Z2311 101),Z3505⟩,⟨Z791,(R (R Z1654 u92 92) u128 128),Z2610,Z3690⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,(R u21 Z1082 21),(R u101 Z1895 101),(R u121 Z2935 121)⟩,⟨⟨Z466,Z4021,Z466,Z466⟩,(R u121 Z1271 121),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3322⟩,⟨⟨Z645,Z4107,Z645,Z645⟩,Z1536,Z2361,Z3559⟩,⟨(R u114 Z922 114),(R Z1735 u50 50),Z2656,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,Z1788,Z2693⟩,⟨⟨(R Z272 u5 5),Z3947,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1143 21),Z1957,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z500,Z4047,Z500,Z500⟩,(R u11 Z1355 11),(R u112 Z2250 112),Z3424⟩,⟨⟨Z695,Z4151,Z695,Z695⟩,Z1561,(R u112 Z2415 112),Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3872,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),Z1822,(R u120 Z2794 120)⟩,⟨⟨Z335,Z3967,Z335,Z335⟩,Z1188,(R u101 Z1998 101),Z3158⟩,⟨⟨(R u11 Z522 11),Z4066,(R u11 Z522 11),(R u11 Z522 11)⟩,(R u85 Z1475 85),(R u112 Z2266 112),Z3470⟩,⟨(R (R Z773 u75 75) u80 80),Z1591,(R u114 Z2579 114),Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3904,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1057 21),(R u37 Z1873 37),(R u120 Z2889 120)⟩,⟨⟨(R Z405 u80 80),Z3993,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u120 Z1226 120),(R u112 Z2055 112),Z3227⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z4089,(R (R (R Z612 u75 75) u80 80) u92 92),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,Z1513,(R u101 Z2322 101),Z3512⟩,⟨(R Z802 u48 48),(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z2619 u59 59),Z3710⟩⟩,⟨⟨⟨Z175,Z3926,Z175,Z175⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121)⟩,⟨⟨Z473,Z4027,Z473,Z473⟩,Z1294,Z2158,Z3327⟩,⟨⟨Z656,Z4112,Z656,Z656⟩,Z1540,(R u112 Z2369 112),Z3566⟩,⟨(R u114 Z927 114),Z1751,(R u114 Z2675 114),Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3854,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z982,Z1798,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z287,Z3951,Z287,Z287⟩,(R u85 Z1157 85),(R u37 Z1969 37),Z3105⟩,⟨⟨Z504,Z4051,Z504,Z504⟩,(R Z1389 u92 92),(R u112 Z2254 112),Z3432⟩,⟨⟨(R Z719 u80 80),Z4157,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1570,(R u112 Z2462 112),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R Z1842 u44 44),(R u114 Z2798 114)⟩,⟨⟨Z346,Z3971,Z346,Z346⟩,Z1213,Z2011,(R u64 Z3174 64)⟩,⟨⟨(R u11 Z529 11),Z4072,(R u11 Z529 11),(R u11 Z529 11)⟩,(R u85 Z1488 85),Z2273,Z3491⟩,⟨Z778,Z1606,(R (R u114 Z2588 114) u122 122),Z3660⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u85 Z1064 85),(R u37 Z1880 37),(R u120 Z2908 120)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4006,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u57 Z1239 57),(R u121 Z2100 121),(R u64 Z3268 64)⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z4097,(R (R (R Z616 u75 75) u80 80) u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,Z1519,Z2336,Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),Z2641,Z3716⟩⟩,⟨⟨⟨Z179,Z3930,Z179,Z179⟩,(R u85 Z1108 85),(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨⟨Z478,Z4032,Z478,Z478⟩,(R (R Z1311 u28 28) u58 58),(R Z2168 u122 122),Z3341⟩,⟨⟨(R Z668 u69 69),Z4119,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1544,Z2375,Z3572⟩,⟨Z941,(R u114 Z1755 114),(R u120 Z2679 120),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,Z1808,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z294 u69 69),Z3958,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1167 85),(R u37 Z1973 37),(R u57 Z3117 57)⟩,⟨⟨Z510,Z4055,Z510,Z510⟩,(R Z1393 u75 75),Z2258,Z3439⟩,⟨⟨(R u11 Z731 11),(R Z4161 u127 127),(R u11 Z731 11),(R u11 Z731 11)⟩,Z1574,(R u112 (R Z2483 u80 80) 112),Z3635⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3885,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R Z1039 u92 92),Z1855,(R Z2827 u56 56)⟩,⟨⟨Z373,Z3978,Z373,Z373⟩,(R u120 Z1218 120),(R u120 Z2043 120),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u11 Z533 11),Z4077,(R u11 Z533 11),(R u11 Z533 11)⟩,Z1500,(R u37 Z2285 37),Z3498⟩,⟨Z783,(R u64 Z1626 64),(R (R u114 Z2593 114) u122 122),Z3666⟩⟩,⟨⟨⟨Z157,(R Z3917 u127 127),Z157,Z157⟩,Z1076,(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨(R Z455 u75 75),Z4017,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u57 Z1251 57),Z2117,Z3317⟩,⟨⟨Z622,(R Z4101 u127 127),Z622,Z622⟩,Z1529,(R Z2353 u48 48),Z3525⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),Z2645,Z3724⟩⟩,⟨⟨⟨Z185,Z3937,Z185,Z185⟩,(R u85 Z1112 85),(R u101 Z1933 101),(R u121 Z3028 121)⟩,⟨⟨Z489,Z4036,Z489,Z489⟩,Z1331,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3375⟩,⟨⟨Z678,Z4126,Z678,Z678⟩,Z1550,Z2395,Z3589⟩,⟨Z946,Z1760,(R u120 (R u114 Z2685 114) 120),Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
