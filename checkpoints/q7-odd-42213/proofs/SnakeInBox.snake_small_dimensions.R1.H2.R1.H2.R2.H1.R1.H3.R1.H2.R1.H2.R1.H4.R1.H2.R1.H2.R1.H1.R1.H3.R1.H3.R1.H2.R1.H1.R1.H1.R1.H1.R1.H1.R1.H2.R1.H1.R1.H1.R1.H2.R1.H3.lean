import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2599273 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424585) (lf 155653) (lf 155653)) (node (lf 56628540137479) (lf 16644751446) (lf 56628540137479) (lf 56628540137479)) (lf 118210990497927) (lf 130857387704518)) (node (node (lf 84122371432583) (lf 3539315) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 5302181903) (lf 132507192107217)) (node (node (lf 46732801122323) (lf 13422362652) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 1531274456545656852) (lf 69827243663455)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (lf 68723570745373) (lf 139103053717709) (lf 3473689))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 16107044971) (lf 26940786663461) (lf 26940786663461)) (lf 12101532530700077023300) (lf 1925347)) (node (node (lf 7379454317793297612932) (lf 3473791) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819226767) (lf 62127843434569) (lf 811059)) (node (node (lf 117110136316053) (lf 12215148598) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091763) (lf 122609976631495) (lf 1153061709118554302)) (node (node (lf 85837127663780156267462668) (lf 131953610063926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12819292335) (lf 123710025162959) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (lf 828759099802173604) (lf 12175328519692063703106) (lf 9298240007368015970476)) (node (node (lf 927837190414786694) (lf 126453501706256) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849681) (lf 123709085556937) (lf 2056315)) (node (node (lf 10256777027746147745798) (lf 1925155) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101716973658265) (lf 14832853203) (lf 1157564759124345056)) (node (node (lf 794641) (lf 1597547) (lf 794641) (lf 794641)) (lf 1613893) (lf 6510338141) (lf 3326257))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 14027432133) (lf 140203773452463)) (node (node (lf 5570224147) (lf 117657945423896) (lf 5570224147) (lf 5570224147)) (lf 12148170899) (lf 6107619411) (lf 1711436586065559612)) (node (node (lf 118209782145159) (lf 116559507521576) (lf 118209782145159) (lf 118209782145159)) (lf 16845856923) (lf 68725987057749) (lf 3383707)) (node (node (lf 99517413531813) (lf 138551887888456) (lf 99517413531813) (lf 99517413531813)) (lf 7822338331541218279556) (lf 15906414757) (lf 3522875)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 15033262176) (lf 127005338443943) (lf 127005338443943)) (lf 127008023044231) (lf 1071983720075411622)) (node (node (lf 110512261111943) (lf 3219847) (lf 110512261111943) (lf 110512261111943)) (lf 4228259887) (lf 14027448519) (lf 141303419347121)) (node (node (lf 46732801155093) (lf 15435874332) (lf 46732801155093) (lf 46732801155093)) (lf 846776247694688404) (lf 120960574963860) (lf 1720444884832075838)) (node (node (lf 1270064576834265106) (lf 16644472884) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 138551150198956) (lf 53332690034775) (lf 3195163))) (node (node (node (lf 4630618117) (lf 3473751) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 16912449643) (lf 57727112224777) (lf 57727112224777)) (lf 12101532530700077023240) (lf 68727060930605)) (node (node (lf 112709673787525) (lf 9663905808) (lf 112709673787525) (lf 112709673787525)) (lf 3288719401) (lf 44535388905489) (lf 2056403)) (node (node (lf 954862087250813074) (lf 1597603) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107859607) (lf 122060220809366) (lf 141304359002361)) (node (node (lf 122056126677134) (lf 13422362691) (lf 122056126677134) (lf 122056126677134)) (lf 1144019321196298414) (lf 15101321423) (lf 3424553))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1543577607) (lf 1543577607)) (lf 828759099802157192) (lf 1695939) (lf 62129856897071)) (node (node (lf 114908697059465) (lf 138548129792016) (lf 114908697059465) (lf 114908697059465)) (lf 132503030800529) (lf 123709085556881) (lf 8523833435)) (node (node (lf 10268893319) (lf 16107462768) (lf 10268893319) (lf 10268893319)) (lf 833265998702641304) (lf 16846151899) (lf 3195139)) (node (node (lf 319523) (lf 2031811) (lf 319523) (lf 319523)) (lf 11953832472922519257092) (lf 141302345490653) (lf 3473717))) (node (node (node (lf 22541129293831) (lf 3285391) (lf 22541129293831) (lf 22541129293831)) (lf 3288703013) (lf 14832738501) (lf 9372026984762365821102)) (node (node (lf 12013707411) (lf 15771828248) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 14295916691) (lf 141304224768221)) (node (node (lf 1677910025) (lf 11275165736) (lf 1677910025) (lf 1677910025)) (lf 8389107771) (lf 68725718556749) (lf 3244303)) (node (node (lf 11342749829) (lf 126458065109076) (lf 11342749829) (lf 11342749829)) (lf 56630687899719) (lf 129757540286628) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 138553498501216) (lf 100617059360903) (lf 100617059360903)) (lf 8486466157489704943750) (lf 62129453998121)) (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (lf 91277957943850287122137102) (lf 14966972615) (lf 1085498367919390896)) (node (node (lf 46732801122309) (lf 2031644) (lf 46732801122309) (lf 46732801122309)) (lf 34638307680279) (lf 52232641470535) (lf 141304358985967)) (node (node (lf 1946378261) (lf 13087719478) (lf 1946378261) (lf 1946378261)) (lf 4228309039) (lf 69825498701903) (lf 3211553))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 10920940892388331929608) (lf 16644964464) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 114912455614601) (lf 16175177933)) (node (node (lf 1171471) (lf 98965710602256) (lf 1171471) (lf 1171471)) (lf 7583703085) (lf 62127843385361) (lf 1728691)) (node (node (lf 30238247673875) (lf 14228414548) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 6376104027) (lf 141304358969569)) (node (node (lf 999903581216882830) (lf 14362001475) (lf 999903581216882830) (lf 999903581216882830)) (lf 565315) (lf 17114587355) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3408231) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 936845489248256140) (lf 10939990040) (lf 936845489248256140) (lf 936845489248256140)) (lf 1466419) (lf 132506252353681) (lf 16980598971)) (node (node (lf 118207768879239) (lf 16912769148) (lf 118207768879239) (lf 118207768879239)) (lf 8254873627) (lf 9224371956933029675162) (lf 3293443)) (node (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (lf 112713432342661) (lf 123709958095056) (lf 3408183))) (node (node (node (lf 22541666164741) (lf 3441009) (lf 22541666164741) (lf 22541666164741)) (lf 90673421238059478307602444) (lf 14832738445) (lf 62129856946225)) (node (node (lf 14161207443) (lf 139648178307096) (lf 14161207443) (lf 14161207443)) (lf 1387141674136125476) (lf 8043744303020015894674) (lf 141304224653501)) (node (node (lf 101715094462601) (lf 138549740404776) (lf 101715094462601) (lf 101715094462601)) (lf 4094074909) (lf 105180088500219139439820828) (lf 3178773)) (node (node (lf 6641602578041397330052) (lf 16644735060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 47834057990151) (lf 61029808136231) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 131956831289446) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 40136939708425) (lf 876643)) (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 16040714383) (lf 1007715)) (node (node (lf 117108257235091) (lf 11275624488) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973036711958) (lf 1540282755446358038) (lf 141304358887615)) (node (node (lf 4093878293) (lf 123157516910646) (lf 4093878293) (lf 4093878293)) (lf 69823216672815) (lf 12913288357382577635406) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3293533) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 17047683198) (lf 101716168335497) (lf 101716168335497)) (lf 114362699792520) (lf 16980484301)) (node (node (lf 13892722831) (lf 109960827043856) (lf 13892722831) (lf 13892722831)) (lf 7583703057) (lf 114912858284177) (lf 17181909176)) (node (node (lf 47832447000599) (lf 15033720928) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 8255168603) (lf 141304224686305)) (node (node (lf 6509797393) (lf 15435874371) (lf 6509797393) (lf 6509797393)) (lf 1614019) (lf 17114587343) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3539303) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 7315529805) (lf 132507192058063)) (node (node (lf 1543675923) (lf 10201096216) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 1728595) (lf 9372081034554964132026)) (node (node (lf 118209782145171) (lf 100066832859176) (lf 118209782145171) (lf 118209782145171)) (lf 16845873339) (lf 68725718605909) (lf 3416479)) (node (node (lf 29140078370853) (lf 126457259802696) (lf 29140078370853) (lf 29140078370853)) (lf 14295867589) (lf 140752589652176) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 40134926016521) (lf 40134926016521)) (lf 15906250925) (lf 6376005711) (lf 111225344864161882050265136)) (node (node (lf 1220629) (lf 12080021532) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 12544200348022960848916) (lf 1153060609606779068)) (node (node (lf 101165338640532) (lf 13087703092) (lf 101165338640532) (lf 101165338640532)) (lf 8389107741) (lf 139103053766869) (lf 3277079)) (node (node (lf 30239321546759) (lf 126458199326806) (lf 30239321546759) (lf 30239321546759)) (lf 118211393167559) (lf 13208364209916567142438) (lf 3342661))))) (node (node (node (node (node (lf 548869) (lf 3457353) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 138552827412566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127007083520135) (lf 130857387704486)) (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (lf 15906349229) (lf 7449862223) (lf 141303419363537)) (node (node (lf 29139004497941) (lf 14227767324) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571364) (lf 121510330785989) (lf 69827243532351)) (node (node (lf 1270046982634954770) (lf 12080472116) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 139100906021045) (lf 1135030266232520908) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 16108052592) (lf 22542605918217) (lf 22542605918217)) (lf 12101424440460528091144) (lf 2056427)) (node (node (lf 24740957888517) (lf 3506559) (lf 24740957888517) (lf 24740957888517)) (lf 16040583343) (lf 62128917192783) (lf 679987)) (node (node (lf 117110136283269) (lf 548899) (lf 117110136283269) (lf 117110136283269)) (lf 101717107957927) (lf 118211661586583) (lf 1153061709118423230)) (node (node (lf 10403111055) (lf 16644489270) (lf 10403111055) (lf 10403111055)) (lf 140200551833775) (lf 140202833862871) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 1695949) (lf 1957999)) (node (node (lf 1140973577) (lf 15771762704) (lf 1140973577) (lf 1140973577)) (lf 97318390276241) (lf 132505178579145) (lf 8523849851)) (node (node (lf 10268893331) (lf 1335403) (lf 10268893331) (lf 10268893331)) (lf 136901614280873) (lf 16846135515) (lf 1157563659344281824)) (node (node (lf 1297089471120080912) (lf 16107044931) (lf 1297089471120080912) (lf 1297089471120080912)) (lf 46734412161093) (lf 6510338129) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 14832771277) (lf 131407143362735)) (node (node (lf 82814444134824463330082835) (lf 123155503644696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550856883) (lf 5839151123) (lf 14020088513050138345532)) (node (node (lf 7896026202252887867526) (lf 117659019165736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9224227824150620029082) (lf 53332555767837) (lf 3178761)) (node (node (lf 11611218085) (lf 139651399532616) (lf 11611218085) (lf 11611218085)) (lf 1630279) (lf 15839543492) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 15772418144) (lf 100616656707719) (lf 100616656707719)) (lf 7896134315035445444742) (lf 62129454243913)) (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 14966989007) (lf 141303419117745)) (node (node (lf 29139004465157) (lf 876572) (lf 29139004465157) (lf 29139004465157)) (lf 846777897163456660) (lf 117112082825364) (lf 1720444884831944766)) (node (node (lf 12550627475) (lf 138550545711156) (lf 12550627475) (lf 12550627475)) (lf 1564735) (lf 69825498701915) (lf 3293467))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 10920688686960707141640) (lf 16913358972) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12101532530700077006856) (lf 13429734148749316948012)) (node (node (lf 112711552868493) (lf 9663963152) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688745) (lf 62128917192781) (lf 2056371)) (node (node (lf 954862087049461892) (lf 13422362659) (lf 954862087049461892) (lf 954862087049461892)) (lf 855785096552530086) (lf 118211594469526) (lf 141304359002353)) (node (node (lf 122058542629014) (lf 13423370312) (lf 122058542629014) (lf 122058542629014)) (lf 516157) (lf 17114603743) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 1794255) (lf 69826572574799)) (node (node (lf 792713258540826760) (lf 139647641436176) (lf 792713258540826760) (lf 792713258540826760)) (lf 797232803100295312) (lf 132506252353737) (lf 8523833403)) (node (node (lf 12282175639) (lf 2031651) (lf 12282175639) (lf 12282175639)) (lf 1116994424628740264) (lf 14967070875) (lf 3227907)) (node (node (lf 417827) (lf 16912449603) (lf 417827) (lf 417827)) (lf 11953868503918561476612) (lf 141302345490641) (lf 3506485))) (node (node (node (lf 22541666164743) (lf 3342703) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 14161191059) (lf 131951596797976) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 14698602707) (lf 139105067180221)) (node (node (lf 1677893641) (lf 15771959336) (lf 1677893641) (lf 1677893641)) (lf 68723570860085) (lf 51132995575837) (lf 3358995)) (node (node (lf 12148121765) (lf 14227955796) (lf 12148121765) (lf 12148121765)) (lf 47833655336967) (lf 15839297700) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 139653010145376) (lf 127005875364007) (lf 127005875364007)) (lf 1646665) (lf 1621353597059530792)) (node (node (lf 110512261111941) (lf 3473789) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 16040714439) (lf 9445818464107209818288)) (node (node (lf 83417800140907063963435012) (lf 16912449564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 30239992635415) (lf 52232641470487) (lf 141304358985951)) (node (node (lf 6241361947) (lf 109963377180726) (lf 6241361947) (lf 6241361947)) (lf 8523341879) (lf 69825364451415) (lf 3244321))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 138554572243056) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 114362699792580) (lf 16175177901)) (node (node (lf 1216014781417381894) (lf 100065222246416) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 3288670225) (lf 62128917192721) (lf 137454121795762)) (node (node (lf 47830433718291) (lf 14362001443) (lf 47830433718291) (lf 47830433718291)) (lf 855784546461073558) (lf 6241869907) (lf 141304358904033)) (node (node (lf 237593) (lf 14362894422) (lf 237593) (lf 237593)) (lf 581699) (lf 140202699579599) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3424615) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 1679437) (lf 110620845065368920025317422)) (node (node (lf 936845489248256136) (lf 92369177608216) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691421747) (lf 8855446076609906966728) (lf 17114816731)) (node (node (lf 118209782161559) (lf 17046683683) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124558541550665754) (lf 1810525) (lf 3318163)) (node (node (lf 1466531) (lf 116561655005256) (lf 1466531) (lf 1466531)) (lf 14295834821) (lf 140752589668572) (lf 3424567))) (node (node (node (lf 40133852209157) (lf 3457393) (lf 40133852209157) (lf 40133852209157)) (lf 11879686309) (lf 15906480269) (lf 62129856913489)) (node (node (lf 12013756563) (lf 286748) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125460) (lf 1744981) (lf 141304224522429)) (node (node (lf 101715094446217) (lf 139649252048936) (lf 101715094446217) (lf 101715094446217)) (lf 8389107765) (lf 105181121531399715726917660) (lf 3227925)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (lf 56630151012359) (lf 13208364209916567371846) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 16644882534) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 57729796874311) (lf 1007723)) (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 8781650092566125265038) (lf 1007699)) (node (node (lf 117110136283283) (lf 12080021539) (lf 117110136283283) (lf 117110136283283)) (lf 1396146124410372118) (lf 1540278906820018198) (lf 140204578824415)) (node (node (lf 6241361941) (lf 126456051843126) (lf 6241361941) (lf 6241361941)) (lf 12819325111) (lf 123710025195735) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222821) (lf 139654889193596) (lf 101716705222821) (lf 101716705222821)) (lf 114362699776136) (lf 16980484269)) (node (node (lf 11745222791) (lf 116557896908816) (lf 11745222791) (lf 11745222791)) (lf 91882494582086001678942224) (lf 132506252353743) (lf 2039992)) (node (node (lf 47832446984211) (lf 15435874339) (lf 47832446984211) (lf 47832446984211)) (lf 101717107875993) (lf 8255135771) (lf 141303956250849)) (node (node (lf 794653) (lf 15436636262) (lf 794653) (lf 794653)) (lf 1630403) (lf 9371954918371161194702) (lf 3457325))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 6241755205) (lf 132507192058031)) (node (node (lf 1812111379) (lf 13087473688) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 5839167571) (lf 2072701)) (node (node (lf 12282159239) (lf 11274838056) (lf 12282159239) (lf 12282159239)) (lf 12819325083) (lf 51133398294557) (lf 3449251)) (node (node (lf 29139809902597) (lf 13422649416) (lf 29139809902597) (lf 29139809902597)) (lf 117111747289221) (lf 1859683) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 7449747535) (lf 13577312605488242360368)) (node (node (lf 46730922074131) (lf 12214255644) (lf 46730922074131) (lf 46730922074131)) (lf 101716973740181) (lf 1531274456545771540) (lf 1139548160517701820)) (node (node (lf 828746454143238280) (lf 109963242962996) (lf 828746454143238280) (lf 828746454143238280)) (lf 33538661785629) (lf 123709890928845) (lf 3293463)) (node (node (lf 56628540153895) (lf 14362173526) (lf 56628540153895) (lf 56628540153895)) (lf 127007486189767) (lf 13208364209366475784230) (lf 3342663))))) (node (node (node (node (node (lf 548871) (lf 3490121) (lf 548871) (lf 548871)) (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (lf 127008023109831) (lf 127008761233574)) (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 7449731087) (lf 141303419363505)) (node (node (lf 46731190542357) (lf 14362001436) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163571348) (lf 117112149942421) (lf 69826438225983)) (node (node (lf 1270064574820999186) (lf 15772057652) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 139100905971885) (lf 1135028616763703500) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 2031723) (lf 57727649128487) (lf 57727649128487)) (lf 99135754491495030974873608) (lf 1941613)) (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452239) (lf 53331750395977) (lf 1666398938913718322)) (node (node (lf 810731505810817156) (lf 1597475) (lf 810731505810817156) (lf 810731505810817156)) (lf 105015777091751) (lf 122609976533143) (lf 1153061708313116862)) (node (node (lf 14966513807) (lf 138550679928886) (lf 14966513807) (lf 14966513807)) (lf 17114325175) (lf 15101321431) (lf 3375401))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 828755251310133384) (lf 1679555) (lf 69826572574823)) (node (node (lf 3288473609) (lf 131951059927056) (lf 3288473609) (lf 3288473609)) (lf 132503030833321) (lf 114912724066449) (lf 8389615707)) (node (node (lf 100615582834835) (lf 1925283) (lf 100615582834835) (lf 100615582834835)) (lf 136901614280857) (lf 14832853147) (lf 3162371)) (node (node (lf 1335331) (lf 16107724912) (lf 1335331) (lf 1335331)) (lf 42336097181701) (lf 6510321745) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 15906513101) (lf 9372026984762366017742)) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 14430150867) (lf 1711436585126035516)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 68725987057741) (lf 3211529)) (node (node (lf 99517145063557) (lf 117661971955796) (lf 99517145063557) (lf 99517145063557)) (lf 47834058006599) (lf 15839543460) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 131956428636256) (lf 127005875314855) (lf 127005875314855)) (lf 8486430125394151096454) (lf 62129454243881)) (node (node (lf 110510650499205) (lf 3391869) (lf 110510650499205) (lf 110510650499205)) (lf 7449468967) (lf 16040730831) (lf 1153054011731837136)) (node (node (lf 46731190509573) (lf 1925148) (lf 46731190509573) (lf 46731190509573)) (lf 1499191) (lf 120960574849172) (lf 1720444884026638398)) (node (node (lf 14698111123) (lf 139650057355316) (lf 14698111123) (lf 14698111123)) (lf 4228341815) (lf 53332690001999) (lf 3326235))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 17046683755) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 114912455614661) (lf 13429788191944845393964)) (node (node (lf 112161729937549) (lf 10939924496) (lf 112161729937549) (lf 112161729937549)) (lf 7583703087) (lf 62128917192777) (lf 1859795)) (node (node (lf 954862087250813060) (lf 13423108168) (lf 954862087250813060) (lf 954862087250813060)) (lf 855785096552530070) (lf 122060220711062) (lf 141304359002337)) (node (node (lf 122058542629006) (lf 14227767363) (lf 122058542629006) (lf 122058542629006)) (lf 175926021685296) (lf 140202699612375) (lf 3506473))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (lf 368675) (lf 1925327) (lf 69826572574767)) (node (node (lf 936828446616682632) (lf 10200776728) (lf 936828446616682632) (lf 936828446616682632)) (lf 1080961229026328744) (lf 123709085524113) (lf 17114833147)) (node (node (lf 14429659287) (lf 2031779) (lf 14429659287) (lf 14429659287)) (lf 4228358203) (lf 14698569883) (lf 3252619)) (node (node (lf 811043) (lf 16913031292) (lf 811043) (lf 811043)) (lf 117111747322053) (lf 141302345474257) (lf 3522869))) (node (node (node (lf 40133852209159) (lf 3375473) (lf 40133852209159) (lf 40133852209159)) (lf 7315234853) (lf 13758931085) (lf 1974385)) (node (node (lf 10403111059) (lf 16644243480) (lf 10403111059) (lf 10403111059)) (lf 33538661834773) (lf 14430134419) (lf 139105067049149)) (node (node (lf 1261021641035644936) (lf 131952670539816) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570860061) (lf 68725718556701) (lf 3391763)) (node (node (lf 11611185285) (lf 15772319828) (lf 11611185285) (lf 11611185285)) (lf 56629748359175) (lf 1892455) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 1335431) (lf 1335431)) (node (lf 127005338427527) (lf 15435915366) (lf 127005338427527) (lf 127005338427527)) (lf 44535120453701) (lf 893035)) (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 13893165199) (lf 1153054011731607728)) (node (node (lf 83418980732527781374738436) (lf 17046683676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638307581975) (lf 52232641372183) (lf 141304358985919)) (node (node (lf 33537051025429) (lf 116560447045686) (lf 33537051025429) (lf 33537051025429)) (lf 8523341871) (lf 69825364418639) (lf 3293473))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 139654083887216) (lf 101716168335525) (lf 101716168335525)) (lf 936859236700815496) (lf 139104396091597)) (node (node (lf 9731956871) (lf 9664225296) (lf 9731956871) (lf 9731956871)) (lf 7583703081) (lf 123709085573321) (lf 2097401)) (node (node (lf 30238247673863) (lf 14362632278) (lf 30238247673863) (lf 30238247673863)) (lf 101717107974313) (lf 6241869851) (lf 141304224751857)) (node (node (lf 6509797401) (lf 15033172035) (lf 6509797401) (lf 6509797401)) (lf 680003) (lf 14967038159) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3457383) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 5436448837) (lf 110621361578709332567638062)) (node (node (lf 936845489248239752) (lf 98966247473176) (lf 936845489248239752) (lf 936845489248239752)) (lf 3959857203) (lf 8855378520966094717072) (lf 17114816699)) (node (node (lf 12282159251) (lf 17046986878) (lf 12282159251) (lf 12282159251)) (lf 12819341499) (lf 53332555817045) (lf 3326211)) (node (node (lf 1859747) (lf 117661166649416) (lf 1859747) (lf 1859747)) (lf 117111478853765) (lf 1153045214564942032) (lf 3473719))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 40134925950981) (lf 40134925950981)) (lf 12685025453) (lf 8707854109071898083468) (lf 13577312605488510992464)) (node (node (lf 14161240211) (lf 1335324) (lf 14161240211) (lf 14161240211)) (lf 1387137825643986964) (lf 51132995510293) (lf 1153060609606910172)) (node (node (lf 828746454143238280) (lf 100067638165556) (lf 828746454143238280) (lf 828746454143238280)) (lf 4094009373) (lf 123709890978005) (lf 3293461)) (node (node (lf 30239724216359) (lf 139652204838996) (lf 30239724216359) (lf 30239724216359)) (lf 56630687883271) (lf 13208364209916567371814) (lf 3260741)))) (node (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 138553901154406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 44535120453641) (lf 1941739)) (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745419407) (lf 1712209) (lf 1007667)) (node (node (lf 99516071190661) (lf 12080930868) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036613654) (lf 1540282755446259734) (lf 140204578824383)) (node (node (lf 6241361933) (lf 12214689846) (lf 6241361933) (lf 6241361933)) (lf 140200551866551) (lf 140202833862875) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 101716168319113) (lf 647235) (lf 15906480301)) (node (node (lf 13892706439) (lf 117657408552976) (lf 13892706439) (lf 13892706439)) (lf 97318524493969) (lf 123709085573265) (lf 17181909176)) (node (node (lf 47832446984199) (lf 15436374118) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297257) (lf 104576584825608357357961242) (lf 1157564759124410608)) (node (node (lf 204817) (lf 876611) (lf 204817) (lf 204817)) (lf 1728707) (lf 1843297) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 7315497029) (lf 140203907735759)) (node (node (lf 3422724115) (lf 109961363914776) (lf 3422724115) (lf 3422724115)) (lf 12282405043) (lf 6107603027) (lf 1711436586065690716)) (node (node (lf 14429642887) (lf 13087604776) (lf 14429642887) (lf 14429642887)) (lf 16845889723) (lf 68725718605853) (lf 3514795)) (node (node (lf 10773096719422698307588) (lf 131954818023496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13758931077) (lf 13060772241828601151522) (lf 3391803))) (node (node (node (lf 79790579942186610048679940) (lf 3391859) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11611185293) (lf 6375989319) (lf 13577312604388730732592)) (node (node (lf 29139004465171) (lf 548892) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447589) (lf 1531270608053633044) (lf 1153060608667254972)) (node (node (lf 101165338640520) (lf 116560312827956) (lf 101165338640520) (lf 101165338640520)) (lf 68723570810925) (lf 139103322218709) (lf 3375385)) (node (node (lf 56627600613383) (lf 15772336214) (lf 56627600613383) (lf 56627600613383)) (lf 113812943986823) (lf 127008828350631) (lf 3375433))))) (node (node (node (node (node (lf 548883) (lf 3539273) (lf 548883) (lf 548883)) (node (lf 96218610196615) (lf 126458870415456) (lf 96218610196615) (lf 96218610196615)) (lf 127007486173319) (lf 130857387475110)) (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (lf 3288719399) (lf 100949364644900102929432590) (lf 141303419347153)) (node (node (lf 46730922074117) (lf 15033171996) (lf 46730922074117) (lf 46730922074117)) (lf 828761849185206420) (lf 120960574963908) (lf 1720444884832075870)) (node (node (lf 1270064576834273307) (lf 131953475846196) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 103916332548268) (lf 1826911) (lf 3162395))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 2031851) (lf 26940786647049) (lf 26940786647049)) (lf 12101532526851584983048) (lf 68727060930637)) (node (node (lf 95117487743109) (lf 83572547584016) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 62127843418185) (lf 2056419)) (node (node (lf 954846693886673028) (lf 1335363) (lf 954846693886673028) (lf 954846693886673028)) (lf 105015777091735) (lf 122060220809414) (lf 1148555359906676926)) (node (node (lf 104463940632718) (lf 139650191573046) (lf 104463940632718) (lf 104463940632718)) (lf 17114325167) (lf 140202833862863) (lf 3408169))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (lf 828759099802173576) (lf 1794253) (lf 62129856897103)) (node (node (lf 79724190736521) (lf 16644177936) (lf 79724190736521) (lf 79724190736521)) (lf 132503030833297) (lf 132506252353741) (lf 8389615675)) (node (node (lf 118207768879251) (lf 16107044899) (lf 118207768879251) (lf 118207768879251)) (lf 136901614182553) (lf 14967070931) (lf 3187075)) (node (node (lf 303139) (lf 2031683) (lf 303139) (lf 303139)) (lf 46734143692805) (lf 1585320401457348688) (lf 3424565))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 14027432077) (lf 8855513644349823500462)) (node (node (lf 10403094675) (lf 10201423896) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 14698586323) (lf 141304224768237)) (node (node (lf 1677910037) (lf 126455112319016) (lf 1677910037) (lf 1677910037)) (lf 4094124085) (lf 68725987057693) (lf 3293453)) (node (node (lf 12148088997) (lf 123159530176596) (lf 12148088997) (lf 12148088997)) (lf 56630151028807) (lf 15168209060) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 127004935774343) (lf 16644833376) (lf 127004935774343) (lf 127004935774343)) (lf 8486466154191170060422) (lf 57731273269289)) (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 14027448463) (lf 1153054011731837104)) (node (node (lf 46732801187861) (lf 16107044892) (lf 46732801187861) (lf 46732801187861)) (lf 34638307680295) (lf 1761367) (lf 14093884496544365527102)) (node (node (lf 119859250946194) (lf 12214362166) (lf 119859250946194) (lf 119859250946194)) (lf 8523341883) (lf 69825498701911) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 17047576702) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 110514274869385) (lf 16980517101)) (node (node (lf 112161729912964) (lf 92368640737296) (lf 112161729912964) (lf 112161729912964)) (lf 3288703017) (lf 53331750363153) (lf 1859763)) (node (node (lf 1237015) (lf 14227767331) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 999917328870719638) (lf 141304358969585)) (node (node (lf 122058542596238) (lf 14228676692) (lf 122058542596238) (lf 122058542596238)) (lf 1597507) (lf 14967070935) (lf 3522857))) (node (node (node (lf 4764917767) (lf 3359079) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 1794243) (lf 69826438291535)) (node (node (lf 7674638247921714299016) (lf 10200834072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1080961229026328720) (lf 132505178546321) (lf 16980599003)) (node (node (lf 100615582834823) (lf 16912449571) (lf 100615582834823) (lf 100615582834823)) (lf 8254890043) (lf 16846119067) (lf 3260675)) (node (node (lf 1351843) (lf 17046683715) (lf 1351843) (lf 1351843)) (lf 13758963909) (lf 1153045214564942032) (lf 3359031))) (node (node (node (lf 40134925950983) (lf 3408241) (lf 40134925950983) (lf 40134925950983)) (lf 7315365933) (lf 15906611405) (lf 62129856946257)) (node (node (lf 12013723795) (lf 138548666662936) (lf 12013723795) (lf 12013723795)) (lf 33538661720085) (lf 14698569875) (lf 141304224653533)) (node (node (lf 101715094462613) (lf 16644374568) (lf 101715094462613) (lf 101715094462613)) (lf 4094074925) (lf 68725718491165) (lf 3490067)) (node (node (lf 12148056197) (lf 131955623329876) (lf 12148056197) (lf 12148056197)) (lf 56630687948871) (lf 57731273252903) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 15772467302) (lf 127005875298439) (lf 127005875298439)) (lf 57729259987013) (lf 909419)) (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (lf 11879702671) (lf 16040845519) (lf 1153054011597390000)) (node (node (lf 99516071190675) (lf 11274616867) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036711974) (lf 1540282755446358086) (lf 141304358887647)) (node (node (lf 51129237069845) (lf 117659958689846) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705591) (lf 12913288357932669026382) (lf 3326241))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222823) (lf 16913465468) (lf 101716705222823) (lf 101716705222823)) (lf 110514207752328) (lf 139104396091565)) (node (node (lf 11745239183) (lf 13087408144) (lf 11745239183) (lf 11745239183)) (lf 62125695639569) (lf 132505178595529) (lf 17181909176)) (node (node (lf 47830433718279) (lf 15033172003) (lf 47830433718279) (lf 47830433718279)) (lf 101717107974297) (lf 6376087635) (lf 141304224751841)) (node (node (lf 237585) (lf 15033983072) (lf 237585) (lf 237585)) (lf 811075) (lf 17114587351) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3506535) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 6241787981) (lf 140203907735783)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 8855446076609906966672) (lf 16846119099)) (node (node (lf 14429642899) (lf 98967321215016) (lf 14429642899) (lf 14429642899)) (lf 12685107355) (lf 68725987057755) (lf 3350935)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (lf 13490495621) (lf 140752589668560) (lf 3506487))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 22541666230281) (lf 22541666230281)) (lf 11879686285) (lf 1695823) (lf 13577312605488510992432)) (node (node (lf 7748434236364146507923) (lf 11274616860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 1153060609606910140)) (node (node (lf 84122707067016) (lf 12080144436) (lf 84122707067016) (lf 84122707067016)) (lf 8389107757) (lf 139103322218715) (lf 3211543)) (node (node (lf 56628003282983) (lf 123159664394326) (lf 56628003282983) (lf 56628003282983)) (lf 98531217785703672605851654) (lf 13208337187768711561254) (lf 3293509)))) (node (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 139653412798566) (lf 1384489) (lf 1384489)) (lf 44535120437257) (lf 1958123)) (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452263) (lf 53331750412361) (lf 811091)) (node (node (lf 117108257235077) (lf 12214255651) (lf 117108257235077) (lf 117108257235077)) (lf 11437260579116744491030) (lf 12617996332616565440534) (lf 1153061709118554334)) (node (node (lf 6241624093) (lf 15772074038) (lf 6241624093) (lf 6241624093)) (lf 17114325179) (lf 15101321435) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 745539) (lf 139104127393965)) (node (node (lf 13892968591) (lf 123154966773776) (lf 13892968591) (lf 13892968591)) (lf 132503030849705) (lf 132505178595473) (lf 17181909176)) (node (node (lf 10256632912558071889926) (lf 876579) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 136901614297241) (lf 14967087323) (lf 1157564759124410592)) (node (node (lf 794649) (lf 1925187) (lf 794649) (lf 794649)) (lf 1859779) (lf 53332690051153) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 7315628109) (lf 140203773452495)) (node (node (lf 1812127763) (lf 116558433779736) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 5704933395) (lf 1711436586065690684)) (node (node (lf 14429905047) (lf 109962437656616) (lf 14429905047) (lf 14429905047)) (lf 12550824091) (lf 53332555767885) (lf 3547567)) (node (node (lf 10773132750418740527108) (lf 16644636744) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14295801989) (lf 1892579) (lf 3440955))) (node (node (node (lf 79791760533807327459983364) (lf 3506547) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218149) (lf 7449731143) (lf 141303419363565)) (node (node (lf 46731190509587) (lf 1597468) (lf 46731190509587) (lf 46731190509587)) (lf 101716973625493) (lf 12544200348022960848916) (lf 2089087)) (node (node (lf 101165338624136) (lf 123157382692916) (lf 101165338624136) (lf 101165338624136)) (lf 68723570810909) (lf 139103322218701) (lf 3408153)) (node (node (lf 56628540203047) (lf 131955757547606) (lf 56628540203047) (lf 56628540203047)) (lf 127008023060679) (lf 131407143297191) (lf 3408201))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x145a51ec3e90a2d 0x244251fc3ef0b1a 0xb741964a4186e2 0x2916361870a9487) (w 0x13da523c4db0a31 0x1c2a524c6dd0d36 0x24400e4a4b8d36 0x4241794a4d810e)) (q (w 0x16cc2934a4f85a6 0x294e44d882294a3 0x109c28e8a558ffa 0x1f3a52bc3e90c1e) (w 0x223c4464a599136 0xe640fa831694b7 0x1e643da81dd04a2 0x1d143a587470e9a))) (q (q (w 0xa940604a5d8012 0x2986357860294bf 0x1c7a531c6450e11 0x18bc37a4a658d52) (w 0x1df2534c6cf14cf 0x1a7418c4a6b94a6 0x1d7444f87d70e16 0x29b6413882b0eb6)) (q (w 0x21446382b312dd 0x1a8c28c4a6f8102 0x29ce36686f494e3 0x14a253ac4db09f5) (w 0x226c44c4a77829a 0x14b253dc88b14f3 0x142a53ec5a107f2 0x21ba53fc12307aa)))) (q (q (q (w 0x19d436e8a8194b6 0x2a1608182f29507 0x2a1e17282e3031d 0x27ca544c72914e5) (w 0x1aea545c9ef0c5e 0x4842844a8d8686 0x2a4644d8816951f 0x145c27c8a939046)) (q (w 0x223c3f344f989b6 0x2a5e444880a952b 0x20fa54cc6cd0df1 0x21ec3524a9b9136) (w 0xd144b7487b8ec2 0x1ca435a4a9d8682 0x2a8644287c6953f 0x192551c8890f65))) (q (q (w 0x21d44144aa58802 0x29643e14aa790aa 0x2aae1d2832c9553 0x2104556c88f1031) (w 0x2ac631785e2955f 0x181254dca9b1045 0x21144214ab387fe 0x2ad654a87c49087)) (q (w 0x62629d83510311 0xd463ac87c505e9 0x206a29dc3ff0a55 0x16942944ab7910a) (w 0x145c34d87069573 0x2af61e685069577 0x2a744ab83471311 0x2b0636686f6957f))))) (q (q (q (q (w 0x1c2a561c4010a59 0x168c5614ac58726 0x2b2644d87e4958f 0x1e22565c72d1531) (w 0x1ddc09f47899112 0x2b3e52c87e4959b 0x2b46488834711ed 0x21b2569c2d305e9)) (q (w 0x2b5e4278ad59136 0x2b664c4812113e1 0x1dea56dc62f0df9 0x1d743c747538ea6) (w 0x263409089f48ef7 0x1edc41e88108f1f 0xcba56ec2510882 0x121455d4adf8416))) (q (q (w 0x1d5c3dc44818902 0x1394284448584a2 0x2aee52585168f73 0x10e253bc5b714ed) (w 0x992570c43708c2 0x223c3e24ae384e6 0x25344e4801c95cb 0xcec1a389a29393)) (q (w 0x2ba631a86fc95cf 0x2bae40f88450f95 0xb4c576c4fd05ea 0x2bc643a881c95df) (w 0xcc2579c4010a55 0xe741324af5840a 0x2b265648898873b 0x1ada57bc845103d)))) (q (q (q (w 0xd0c35b4af98e52 0x73c0e8824495f7 0x2bfe2d2852c95fb 0x1a32580c89b109d) (w 0x1ac41974b038c5e 0x2c1e2bf85ce960b 0x942584c6a309f9 0x16ac2eb47b78f6e)) (q (w 0x25941a38a0e9617 0x2b5656a8898961b 0x1142587c5450ba5 0x17ca588c53f08d2) (w 0x1a5a589c761109e 0x146258ac637058a 0xcbc4904b179496 0x179a58cc1d103a6))) (q (q (w 0x2a844484b1b807e 0xbe458fc6e1163b 0x2c8e2b386e09643 0xf3421d84630a19) (w 0x139c2748451149a 0x2c961e9850a949b 0x72526c3bb149a 0x2934593c11f0232)) (q (w 0x25c0bb4a4d8776 0x2cae04b817c9653 0x22f40698171035d 0x2c442844b2d8382) (w 0x1b62588cb270a16 0x97c12e85490e26 0x2cbe52c888a964f 0x2cc62728b110a51)))))) (q (q (q (q (q (w 0x16dc53b86a90e4d 0x1b8459783169667 0x178a597c6c30726 0x2cde2308b3588ca) (w 0xd144be44d389a6 0xce446b497d91be 0xd144ba4b3991aa 0x233259ccb39067e)) (q (w 0xcfc4ca4b3b8376 0x1ba43594b3d91be 0x5bc0a3850905d2 0xc5a374c4e51662) (w 0x2a544464b3f8726 0x1f1444787a6952b 0x2d0e0dd89029683 0x69c248854b0b75))) (q (q (w 0xfec5264b45835e 0x1ec2526c06303a2 0x4541288771110e 0x2d261e985e6968f) (w 0x225a5a5c6d70d65 0x2c7c1784b4d8ebe 0x2d461bf8567169f 0x6ba5a9c6a305e5)) (q (w 0x2a5c4324b55825e 0x8b254bc6530882 0x20ac55d4b5783ae 0x1f5c3ad875d113e) (w 0xe4c2c783170fa6 0x2d660eb85e49577 0x227c5adc885104d 0x2b145afc51716bb)))) (q (q (q (w 0x163c55d869d0d46 0x2d8644288009577 0x2d363ec8b4d0dbd 0x1f4a5b1c6cd0e3d) (w 0xc5c3e9c89f110a 0x1e44534b658e16 0x2da6441874a96cf 0x19025b5c0090f6a)) (q (w 0x2db62f185e704fe 0x1aca5b7c5671199 0xe141324b718db2 0x1ea644287a896e7) (w 0xe0c5b94b7590e2 0x4bc1c58b4496e7 0x245b4880c96ef 0x1aac3934b698882))) (q (q (w 0x1d6444686e096f3 0x2df60c781b096f7 0xbc25bfc3df16d9 0xb741834b8185a6) (w 0x2e162c785169707 0x2e1e40c888f0ffd 0x178a5c4c5631199 0x18e42f24b8b8c72)) (q (w 0x2e3e1698316971b 0x6bc0d4835b0751 0x1d563ab87549723 0x9923abc2e101ed) (w 0xc1c182839b04f6 0x23325c9c2dd1486 0xb8c3594b9586f2 0x2e665ca83ac972f))))) (q (q (q (q (w 0x20aa5cdca531115 0x2e7e3eb8b9d908a 0x23421d4ba18a2e 0x1d1c3f883c89747) (w 0x2e9e2208809174b 0x9925d4c54d0d65 0xeac5224bab85c6 0x1d6c445889f0dc2)) (q (w 0x145c41188270ec2 0x1d862b086c309b6 0x179a5d6c393171d 0xe4c5b24baf83ae) (w 0x2ece36786b29763 0x2ed62b1810f09f5 0x2ede14e829b035d 0x1b0c3704bb98432))) (q (q (w 0x2ef644586e09777 0x145a5dfc373149d 0x6fc59d4bc189b6 0x1a5413c868c9787) (w 0x2f1e1bc88f8978b 0x8625e4c5671205 0x99211bc293046e 0x4bc5a24bcb8daa)) (q (w 0x2f3e5cf831a979b 0x20125e8c6290dbd 0x1eb63d68bd3908a 0x12b45eac2310852) (w 0x1b7a5ebc2b50c22 0x40c48a4bd98ce2 0x1e163af878497b7 0x22425eec10511f1)))) (q (q (q (w 0x1a6c27d4bdf956e 0x224440f8be18dc2 0x1f1c3e5875b0eba 0x1d343a580088ebb) (w 0x1d6c40d84fa8e97 0x1b8417988910d46 0x2e1c211474d8eba 0x75c2f5475b8a02)) (q (w 0x2a4c5c247c78c4a 0x2f8e26d84fb1037 0x2d2a5f2c3730e99 0x10c0f84b4b89d6) (w 0x2f960848be497cf 0x1b725f4c48510d5 0x21743154beb88ba 0x2fb622088090e8e))) (q (q (w 0x7441098bab0659 0x2fc616e830297df 0x1f623d7c75f0f5d 0x2fce18b87d98ebe) (w 0x10a25fac20904c9 0x1ec5fbc4ad0c22 0x2b4e0848ad297f3 0x9423e6c75f0f99)) (q (w 0x1d741794b6b96d6 0x4245fec69d17f7 0x15845f2cbe506e6 0x3006256842097ff) (w 0xc5a3dac7b504a1 0xe2c3934c038d42 0x1ec2134c05862e 0x20364068440980f))))))) (q (q (q (q (q (q (w 0x302627b869b0dc1 0x302e3ac8819111a 0x28ca439c87510e5 0x28d2606c7290e5e) (w 0x30366068a3b0e6a 0x1fb433e875f10f1 0x303e13d83048ebf 0xbd2608caa9167d)) (q (w 0x21d44014c138212 0x2f760848bdc982b 0x13f260bc0f305d1 0x12cc45c4c19970e) (w 0x20642804c1b895a 0xce45f84c1d8eb2 0x308631d85e4983f 0x179c611c3c109f9))) (q (q (w 0x1d6e082875a984b 0x1dfa613c69d0e15 0x157c27b4c29955a 0x1d1c3a280089857) (w 0x30b62b189128e8f 0x30be3ac881909f5 0x1eaa618c1b51225 0x2e943a247ab90ea)) (q (w 0x29ac28d47458012 0x30ce5e7851a974b 0x2f2a3b0c58f0ec1 0x16c43934bcb8c46) (w 0xdc448a4c358da6 0x23ec55d8914986f 0x30ee36687209873 0x2e1211bc1d1046d)))) (q (q (q (w 0x158c47d4c3d89b6 0x310634e8706987f 0x1422621c2d30635 0x14a2622c0f90aa6) (w 0x1a8c18d4c4789ca 0xf7c2f34c498a36 0x3136351851a9897 0x1f3e3e788231891)) (q (w 0x20ea624c3a50e4d 0xc6a551c2511546 0x1b825bbc31716ee 0x2234627c2f30d3a) (w 0x1e1a3acc7590f8a 0x4bc18d4787910e 0x223654d8b848f8b 0x10ea628c3df0a19))) (q (q (w 0x15242dd4c5387a6 0x141a389c4910e26 0xb943594c5587a6 0xe7c3934c5789d2) (w 0x316e5e5826518b3 0x317644a87cb189d 0xd1462fc1bb11f1 0x34c4594c619786)) (q (w 0x318e5eb806700f2 0x19c03c80d31195 0x318435d4c6597ae 0x43c2b18be298c3) (w 0x31a619f86ba98cf 0x22c0664c6b9786 0x31be1698bb098db 0x18e45c68be70bc5))))) (q (q (q (q (w 0x7c41f085e698e3 0x1b3c35982e9001a 0x1142639cc7108a2 0x31c66388c7309d6) (w 0x31c2639c89b0f49 0x94c12e825f0dd2 0x1aec35a83470432 0x18c1dd81d1080a)) (q (w 0x31841758bc30bfa 0x6ec61c46e998d6 0x31c637f83e303e6 0x34a63ac1bb1209) (w 0x31c463a4c77812a 0x2dda638c6e918d6 0x2ed461c4b7785a6 0x31e61a386ba9873))) (q (q (w 0xa4c6324c7b9786 0x278c63d821912e6 0x7440f98729181a 0x12542448c6b07c6) (w 0x1ad403183bb0816 0x2d52374c6e918e2 0x20ac5e0851b0b0e 0xf8c5bb87d7108a)) (q (w 0x2d5650284db0b7a 0x31d25bbc9a713ea 0x205c61c4c6587fe 0x136c61e88231136) (w 0xf8c6328abb132a 0xa6c12f8a4d16ee 0x18c0e88219053a 0x1ad435d83470e52)))) (q (q (q (w 0x318463586e907fe 0x244a374c1f31786 0x3d43594b778376 0x1ba45bb4c39831e) (w 0xdfc0878bfa8dd3 0x318607381a897f7 0x1aec5dcc3471771 0x31ac632c06303a2)) (q (w 0x23ea638cbc30b0e 0x1acc1688bfb18de 0x8646328521164e 0x7440f986bb068e) (w 0x158436186db00c6 0x3194637899698cb 0x2fa2632c6c303e6 0xa3c3528653039a))) (q (q (w 0x19bc1b582ed08f6 0x1c1c522861504de 0x21fc36e86e10b8e 0x2114445883f113e) (w 0x209c415889b110a 0x136c61e8be31046 0x3192337c5610d86 0x17b4638866f18d6)) (q (w 0x1ba45e185fd07c6 0x208e36c8c388cdf 0x208e411854f1751 0xa7414d81b1182e) (w 0xd1c10c825d04be 0xbac03181d10d76 0x2cc46378994904f 0x2792598c1d103e6)))))) (q (q (q (q (q (w 0x151c58889951576 0x7440f98b310b76 0x16f403183bb07c6 0x31e410c4b118922) (w 0x209c588825f1663 0x17f403181d118d6 0x1ba436186db1786 0xcfc5dc466f8cde)) (q (w 0x74433785870d76 0x2dc2337cbc300c6 0xba4411482785d2 0xa7414d8143035a) (w 0xcfc1a3821904ba 0x208e17586db03a2 0x2c461b0835f0d65 0x17f403188230d75))) (q (q (w 0x208e33786e91786 0xba41a3825d0431 0x52c0a186b30d76 0x124438985bb0a8e) (w 0x149603181d10a4a 0x208c12f814b1661 0x18c0e8866f0a4a 0xbac5e185bd0bfa)) (q (w 0x18a41be86de8a4b 0x2d140978c328cdf 0x1aca389c3e3140a 0x6bc60b8521164e) (w 0x148612e814d034e 0x2934413844b0815 0x1c4c4fa814309b2 0x7cc2908b55168a)))) (q (q (q (w 0x17f403183bb03a2 0xb4c51782eb0b7a 0xa6c14e825d134e 0x74419f83470432) (w 0x1ba436d8bc300c6 0x2a6c2e345258a4a 0x207c4228c5c8e27 0x149629286ba903f)) (q (w 0x19c04a8bd711ed 0xa4c13b8c5a9047 0x7cc41180d3019a 0x3162411c1bb03a2) (w 0x208c45448278daa 0x11342488489092a 0xeec1f184130816 0x11360e081bb00c6))) (q (q (w 0x5fa411c29d0181 0x22a254dc3470136 0x1142598c1c10376 0xa6c06984c5186a) (w 0x25c12f8293053a 0x5fc19f8218898b 0x13ea5aac1d11536 0x13145aa80f9103e)) (q (w 0x18c1dd83fb012e 0x1ba42b08bc30bfe 0x17fc2268b311202 0x2f0c2928c7509b6) (w 0x243c0dd86e906e6 0x1136292872f0376 0xc7e18f8b9f0a35 0x142444d85531779))))) (q (q (q (q (w 0x6bc097816f0f9e 0x1c9c35486c11686 0xd1c10c829d0536 0x18c1f181d103e6) (w 0x11342928bc30bfe 0x1aec18686e906e6 0x1ba603380d2898b 0x102c4c9848918c5)) (q (w 0x8644ac829d149a 0x8dc59e89a1133e 0x131435d833f068e 0xeec1f181d103e6) (w 0x1cbc5e1816500c6 0x2cb2262c44d0a4a 0xa6c526840b0912 0xd1c11b8219053a))) (q (q (w 0x27944fe86bb067e 0x18c1dd81d1098a 0x2d0a262c44d1786 0xd1c10c825f149a) (w 0x102c22681d1067e 0x18c1dd84c50922 0x2cca226c6bb1786 0xcfc1a382190536)) (q (w 0x113403181d10d76 0x11365e185ff0a4a 0x317a262c3450d75 0x7bc183444d889a) (w 0x94c12e83888a4b 0x207e1648c768f9f 0x11365e184c50899 0x19da526c3470d6d)))) (q (q (q (w 0x2cf63838b2d95aa 0x1ad25aac33f0d6d 0x2aa4179444d889a 0x2e7e19c86b696e3) (w 0x7c25d4c1b31229 0x178c2f380350c7a 0x2ee626083cf0876 0x17925f1c5430ba1)) (q (w 0x30e62f38be988d6 0x110c5dc85210815 0xcfc39b82eb0776 0x1792290c6bb068e) (w 0x2ee63208b6d17ce 0x94c14e829b0a42 0x1aec19f83470432 0x1cdc517806303a2))) (q (q (w 0x2ea447882eb0e76 0x1ad42268a130bfa 0x1eb63d684268a43 0x13145f3cba911e1) (w 0x148462dc98d18b3 0x318e5ef84f68a43 0x1194632c0910875 0xf3c2f385e303e2)) (q (w 0x31bc599840a98df 0xeec0e88bb90886 0x131410f8a0b00c6 0x31a410c82530536) (w 0x17fc2fe806303a2 0x1134397821f0e52 0x17f635a85210e62 0x238c599c1b3120d)))))))) (q (q (q (q (q (q (q (w 0x148439885fd1773 0x142a2fec44d0d6a 0x11345994c6f89ca 0x31c635a85210e62) (w 0x31c44718b0d0d75 0x1ad42908731089a 0x15b45fd45218bfa 0x2c3616989070bfb)) (q (w 0xcb25fdc7311665 0x1d32638c33f0296 0x1b8263bc37f0ada 0x15b453a8c7b97be) (w 0x8c263ec37f021e 0x32063088c7f80f6 0x1c3e2f986990e1d 0x320e082856d14e9))) (q (q (w 0x1bdc35582730605 0x31ec27d4c8584f2 0x1b0c643c56d18f7 0x322e05b80d29913) (w 0x13ea646c6450e0d 0x2b5433d4c8f8ada 0x227a649c7071923 0x1cec35b4c95910a)) (q (w 0x32662ef8604992f 0x149a64dcb870855 0x166c2934c9d8b42 0x2a4c27d4c9f89d6) (w 0x1dc45c4ca1948e 0x211442b407780f6 0x329641585f91947 0x146a653c5ab0e45)))) (q (q (q (w 0x2012654c5f9154e 0x41464448059946 0x32ae44788509947 0x32b60308063065d) (w 0x19a2657c5850b9d 0x194456e4cb18926 0x1a7c2fb4cb38c9e 0x19dc56b85f2996b)) (q (w 0x32e652a8426996f 0x21c265dc5df0c05 0x214c33b8cbd910a 0x3306436867a997f) (w 0x5f265fccbf0be9 0x2a4c28d4cc380ae 0x2a4e26d83e914ea 0x4740bf8035060d))) (q (q (w 0x211442b85f6998b 0x145a415c82b0d42 0x17ca652c645194a 0x15b43704cc78d32) (w 0x146c415831e9993 0x69c2cf818e863f 0x15fc26085d89057 0x33365ef86e29997)) (q (w 0x175a64acc9510a5 0x334624e8ccf8b0e 0x324a44cca911131 0x21d442a4a918d86) (w 0x2066655881890ab 0x175a649c4bb0bad 0x54c58c4cab8b4a 0x12ec2d085d699a7))))) (q (q (q (q (w 0x213e639884e99ab 0x31ce32183e30c11 0x5e266bcaeb09fd 0x142266cc17d0066) (w 0x32f44004cdb823e 0x12c4215867d1003 0x32d428d4cbd80f2 0x337e31285e899bb)) (q (w 0x2b8a670c62f0ded 0x323c4884ae3852a 0x1643024ce381f2 0x339e2c381ae99cb) (w 0x19f2674c1210a15 0x1c82540c6dd1502 0x1abc1814ceb8d4e 0x10aa677c5e519db))) (q (q (w 0x1abc1834cf18962 0x33d62728ce899e7 0x2267bc473015d 0x168c29647558eaa) (w 0x200c57884f699f3 0x2bc603c842a9007 0x232a67dc217065d 0xc7a67eca35056e)) (q (w 0xfa42fc4cff87d2 0xe761d1839c9a03 0xb74521829b065d 0x341636882651a07) (w 0x191433d88010851 0x100c21c48018962 0x303e60783069a0f 0x109a684c5a30a51)))) (q (q (q (w 0xe2c1984d0b9832 0x191433b4d0d83e6 0xad415988c49a1f 0x344e1ac86b29a23) (w 0x6ba3f6c7ef0fd9 0x34561d08331053a 0x109a5c9cd031725 0xfa46544d1787d2)) (q (w 0x136c6444d198c8a 0x32543864d1b820a 0x214e44288529a3b 0x1422442c30d19a5) (w 0xf3c2f14cd38afa 0x161c2e94d1f8c62 0x348e0878c8e9a43 0x3282692c5df0c01))) (q (q (w 0xdc2854ca189b6 0x34a60a581789a4f 0x1c8a695c6c30e11 0x1a7436083190716) (w 0x34be3138ba69a5b 0x34c616e814b1555 0x2f2c132839f0e45 0x297e24c8a5e9a67)) (q (w 0xba2411c05b1045 0x188c36c42e983a6 0x19ae30f866a8db3 0x1042332c61f0cc9) (w 0x187c33344118776 0x10361dd840c8ccf 0x13c2205c3bb0815 0xee41f044f1877a)))))) (q (q (q (q (q (w 0x8660e8821887c3 0x86a10ec1d10439 0xeec207421b83a2 0x19a630f8668881f) (w 0x7c2320c61d0c81 0xd7c60b41f1839e 0x305e19b8d3086bf 0x32c2571c1cf15c5)) (q (w 0x18543164cb18c3e 0x18ae30a862a8c5b 0xf2a101c1c90405 0xec41e443cb8762) (w 0xfde1d983f68793 0x194a32ac6170ca9 0x18642ee46538c2e 0x7760e381dc8bbb))) (q (q (w 0x1aea0efc1c703bd 0xe146424d31867a 0x31de0878c76990b 0x32f2240c5950901) (w 0x18546974cbd856e 0x34663058d189a5f 0x2002659c6171965 0x71c52e48018c16)) (q (w 0x1d463a8800894bb 0x223a4c7490011 0x1dac07140098e9e 0x1dae3b680e28e9f) (w 0x942071c76f01c5 0x1ecc128476d8f62 0x9c63dd827084a3 0xa423b7c7bd0521)))) (q (q (q (w 0x1f6c1a942918f7e 0x1ece3ee83528f63 0xd4a3ddc7df06a5 0x202422043538fc2) (w 0x1efe40584408f7b 0x11023edc80f0881 0x204c22047dd9022 0x121e40a84868883)) (q (w 0x14f23efc82f0a79 0x20c429e47e19066 0x202642485dc8a7b 0x1772405c84d0bb9) (w 0x212c2ee480f908e 0x204643e86a48bbb 0x1a92409c8810d49 0x226c3a746a590fe))) (q (q (w 0x1dbe44d876e8e9f 0x121a3d8c89b0f61 0x223c3b544879136 0x1ece44787b28ed7) (w 0x20423efc88f0fbd 0x21d41384811911e 0xa4643a829084e3 0x38a3c1c8450f05)) (q (w 0x21143f040e3908a 0xd4e3f783528fc3 0x1ef23b6c8870ed9 0x22243a447bd910e) (w 0x94644482508e93 0x203a3dfc8890f7d 0x220c3b947ef9112 0x1e6e441879a8ee7))))) (q (q (q (q (w 0x1fca3d0c8830f41 0x220c40447f39106 0x1fd643487f49013 0x1f6a004c8690011) (w 0x20f43b347db90d2 0x1dd641e87748ecf 0x1e523c5c83d0f15 0x20f43fb4795907a)) (q (w 0x203e41e88388fef 0x1f723a8c83d0ea1 0x1f8c3c647dd907a 0x1e5e3f187968f1b) (w 0x723e0c7e30f81 0xef400e44498892 0xee61dc801c877b 0x723f1c9250039))) (q (q (w 0xebc00e48159382 0xeee1dd801c875f 0x721dfc3bf0039 0x113c00e4445888a) (w 0x20be4ae801c889f 0x72418c9ab0039 0x273400e4833935e 0x20f64e8801c9073)) (q (w 0x72422c9c50039 0x264400e48479366 0x212e4dd801c9093 0x72426c8db0039) (w 0x25e400e4869936e 0x21f645b801c90eb 0x114200ec8ff0039 0x24a4228401b8036)))) (q (q (q (w 0x46008845090ff 0x21fa00bc01708a1 0x74c1af4451928a 0x1f8e0e287e286bf) (w 0xeba40ac9431029 0x7541df43af924e 0x202e0e6880a877f 0x1fba2eec1cd0bb9)) (q (w 0x73440447ef839a 0x20be48c882e9013 0x20ca418c92d1061 0x254441c48339262) (w 0x20f64aa883c9073 0x211a422c9491089 0x24844244847926a 0x212e49e884a9093))) (q (q (w 0x21a2426c8d11099 0x247443a48699272 0x21f6456887c90eb 0xcc200ec8f50039) (w 0x184465e487f97de 0x220e1d88d2e9103 0x154c3568cdf0dc9 0xef2443c50d0a16)) (q (w 0x142428684e907aa 0xdcc48948898afa 0xb545b5488f86e2 0xbcc0ed889b85ae) (w 0x132c62948ad85f2 0x5c00d89c8916f 0x10ea46dca270022 0x23fe26588f587ae))))))) (q (q (q (q (q (q (w 0x24760a781451391 0xc62492c20d0c09 0x24b645289298fb2 0x24c631884c70d19) (w 0x25162ce85a7002d 0x1b5460783890609 0xb84183495d8d56 0xe74196497983ce)) (q (w 0x138c1f5874a9323 0x2f1a4d5c5190a3a 0x12ec2e749af86e6 0x2a3c27483b89367) (w 0x29b452349b78a1a 0x270610686029377 0xc0a4e2c5df0cae 0x13745b449cd807e))) (q (q (w 0x12b421549d189be 0x2ab458482f296d3 0x2ff43a64b0995ca 0x7dc0fe8b6a8e9b) (w 0x2fbe3668722978f 0x1d2a5fec1f30459 0x12ac2204cbd8262 0x37c0c244a38946)) (q (w 0x616354852a81bf 0x12ae30a86170ced 0x34be0e481c70459 0x18b269ac5550881) (w 0xc6269bc7dd10c2 0x4c60988d3985b6 0x6ba69dc5ad11b5 0x2d41dc4d3d816a)))) (q (q (q (w 0x35060fd85f69a7f 0x350e08d8123075d 0x1be26a2c3fd0869 0xfe45284d4788de) (w 0x2af62c08abc9a93 0xc6a6a5c1230a11 0x5c41e4d4d83f2 0x17ca6a7ca2f0022)) (q (w 0x2a406a4d518c8a 0x32f609a8cbc8153 0x28a2561c15d1585 0x354e30a861b0dbe) (w 0x2bca6aac61b0db9 0x16d42964af382ba 0x356636386e09aaf 0xa2c384436d86da))) (q (q (w 0xec427b42898512 0x1cac5b14d5b876a 0x357e1d28bee9abb 0x35526b0c6a10bed) (w 0xda46ac4d558c2a 0x359602785f69ac7 0x35926b3c4830be5 0x16dc51d4d65809a)) (q (w 0x1a5632b86949ad3 0x1c1a6b5c07b045d 0x18026b6c61b0c2e 0x1ec2144d6f87fe) (w 0x35ce23d87069ae3 0x8ba6bac0430771 0x38427d4d778056 0x18ac36e40e181f6))))) (q (q (q (q (w 0x35e61c5870a81f7 0xcca6bac1cf1ae9 0x161c2964d7b82be 0x1b2c3844d7d87c6) (w 0x360632e8b629aff 0x194a6c1c01b0775 0xabc3db4d8590d6 0x84c3014d878552)) (q (w 0x5c4234d898cb6 0x27f64fe801b0022 0x13da6c5c6a70e4d 0x29e43854d8d89ba) (w 0x36460fd822e9b1f 0x1eda6c9c6cf11b5 0xf8c2964d958732 0x366622585829b2f))) (q (q (w 0x109a6cdc6d10ded 0x5c6ba4d9d8782 0x36863ec88589b3f 0x162e2c8858b1019) (w 0x353a6d1caad09f9 0x205a6a7ca2f0036 0x16dc4f14da590f6 0x36a6321870c9b4f)) (q (w 0x2b026d5c5b7139d 0x1ca45f74dad8e52 0x36c624987269b5f 0x36ce29786ad0c09) (w 0x360a6dac1230039 0xc626c1c3f90802 0xeea6dbc7e514b2 0x139453f4db98236)))) (q (q (q (w 0x36d608d8db49b77 0x1814300829f0431 0x10e401b84329b7b 0x370608d850a9b7f) (w 0x199a4e6c9cd0609 0x2fbc5b18dc38546 0x351e6a38dac9b8b 0x14b26d6c5430db1)) (q (w 0xef26e3c40102c2 0x1b0c3834dc989da 0x18d42c08a729b97 0x373639786b494e7) (w 0x359a6e7c48d0cd1 0x356c4d64d6787ce 0x1ed43d082029ba3 0xf243fb88608f43))) (q (q (w 0x7fc18b47f78c56 0x80418d4dd38722 0xec421089a89bab 0x118446d4dd78766) (w 0x376e2d685269bb3 0x1a6439386430be9 0x180a6eec6e10d82 0x1bfc6efc6010a42)) (q (w 0x378e1b986de9bc3 0xeea6f2c4930819 0x15ec2ba80e50022 0x379e03085070a16) (w 0x37a638a835d0db1 0x3440698031015d 0x16a425a85d681a3 0x6a415080c09bd7)))))) (q (q (q (q (q (w 0x112c2cf82a18356 0x37be408889c9bdb 0x2cf632286c31679 0x1ae26f8c7370d71) (w 0x11c40574df38e62 0x33406982770072 0x24408e817e9beb 0x37e62be850c9bef)) (q (w 0x13fa6fdc8a30e19 0xfa44004dfd95ee 0x37fe1ab818e9003 0x1352700c14d1571) (w 0x15c6724e038116 0x381631885ea99cb 0x381e3618b7b1139 0x38262b3837f148a))) (q (q (w 0x18c14f85ff0435 0x3836045817e9c17 0x1032707c0870779 0x14ac708c5290922) (w 0x5f270ac4ed1c27 0x38660408e178292 0x386e32383e70be5 0x5f270ec6450e19)) (q (w 0x1540bf4e1f82a2 0x33cc2f34e2182f2 0x19343658adc9c47 0x145c386870b08fe) (w 0x17e2712ca5314f2 0x32d451e4e2795ae 0x18cc0f585e4996b 0x180422686029c53)))) (q (q (q (w 0x37ee5ce8dfa9c57 0x1792716ca3d0c8a 0x1cbc35b4e2f8bbe 0x38ce2ef85e29c63) (w 0x13942954e358c4a 0x38e61e9850c9c6f 0x1ada71dc2171931 0x17c10d4e3d8e6a)) (q (w 0x39062ef8e2a9c7f 0x192c1f28481090d 0x17ca240ca7914a6 0x390e28e8487954e) (w 0x141a722caa70bed 0xa643924e4789ca 0x392e3fe84289c93 0x3936198805b035d))) (q (q (w 0x175a727c4db1a31 0x14dc27d4e518996 0x4e428d45378a62 0x39562ef86b29ca7) (w 0x236272bc2d305e5 0x396e47e8e598366 0x152c2a68529029a 0x397e1c989ce9cbb)) (q (w 0x398628380410a11 0x2362731c1bf1369 0x6d447e4e65837e 0x39a62b08d5a9ccf) (w 0xc2c18282e11ae9 0x39b66a185089cd7 0x1b0c1c986730e11 0x1cdc4e789c31396))))) (q (q (q (q (w 0x12742ea87310e76 0xec41d98423084e 0x19cc0b584fc8ce7 0x30544128aad0762) (w 0x394c5ce88a31052 0x39b44d683b3076a 0x26d42a2854b0a9a 0x174c3988e5e82d7)) (q (w 0x5ac4bb82d30632 0x20b43ec8e67136a 0xed41d989a91ca6 0x26c409c85450a96) (w 0x13340de88b482d7 0x19ce2a585450ba2 0x397e08285630a01 0x398428480e7075d))) (q (q (w 0x29b2733c5450a9a 0x273c737c58f0726 0xed472981390e52 0x397c47e4e718766) (w 0x20945568e67135a 0x5ac33989b51ca6 0x26c41d883b50766 0x19ce1a2838682d7)) (q (w 0x1bd414186b706ae 0x397e2a785450df2 0xebc2fe8cdb1359 0x25dc169818d11fa) (w 0x15142a686b7068a 0x5ac46c8e5f1396 0x23f266dc98f1cba 0x37f462e4e5f8376)))) (q (q (q (w 0x1cdc4e589af0ada 0xec41da8e5f136a 0x399c4d6897711fa 0x236407c811d19b6) (w 0x37f64c78e5d02d6 0x2f661d68bd90e11 0x21ec3f3889d1116 0xed416983731022)) (q (w 0x399e1c986c3076e 0x37dc2e88e0302fd 0x272c7338977068a 0x1cec39b89cf1386) (w 0x397c4da4e038e62 0x37f466d8e031ce7 0x15142a584470896 0x263c72e816b11b2))) (q (q (w 0x152e3218e4082d7 0x6341d74cdb8e1a 0x318c5dd416b82d6 0x394a631c56d06f2) (w 0x356a6fec3b50766 0x2bac1794d5b8ada 0x1c9415281ae9c07 0x39d608788fc9cbb)) (q (w 0x173a6adcd5b11f9 0x13442ea4e778996 0x2ab46ad4e798e72 0x5ae0b589c69ab7) (w 0xc2a73dc3fb0c01 0x1c7a73ec34103ce 0xde447e4e7f8cae 0x3a0e2728a769d03))))))))) (q (q (q (q (q (q (q (q (w 0xb4c1b9887b1779 0x17425dec3b7076a 0xecc28d4e85893a 0x1b345334e87876a) (w 0x6c00883ae9d13 0x2c2a746c4bb1d17 0x335c1794e8f8e66 0x3a461eb843499af)) (q (w 0x175c247c48f035d 0x3a5608782f29d27 0x7c274bc5df1b79 0x39d427e4e9984fe) (w 0x350273ac3b1076a 0x3a3274dc3b70766 0xffc21b4e8d898e 0x3a7e3cd81dc9d3b))) (q (q (w 0x1bea494c9291059 0xd144e64ea18c72 0x12f40db88b49d47 0x44752c5a90bae) (w 0x63c1b086f90afe 0x26d439b8dff11fa 0x271c0b589bf1cbe 0x12442954dff875e)) (q (w 0x15fc7394ea78a52 0xd141824ea19d42 0x1cdc75288fc9d53 0x3a8400d8e5f136a) (w 0x1f0c1794e5f937e 0xdc40878ea190f6 0x3a961db83b505a6 0x3a944bb8ea91cb1)))) (q (q (q (w 0x396466989ac9cb3 0x39c07980f511fa 0x3ce72f86c11ce6 0x5e272cc09502e9) (w 0x39ca72fc0ed01ce 0x3aa607a80e719a6 0x1bd457b855309fd 0xbcc36087370f96)) (q (w 0x319c0878ea5136a 0xed41d98ea9135a 0x25dc16983650762 0x43c66b4c67868a) (w 0x273a66bc3b1076a 0xe1c1418c67153e 0xd5c47e8e5f068a 0x3d455c8e7298cf))) (q (q (w 0x3cc63389b101da 0x3ce584882481db 0x263c6ff80ed1cb5 0x142a076c9c702d6) (w 0x26e2633c50908d2 0x183c74d4dff9932 0x3a965568e689cbf 0xd1447e810f12ed)) (q (w 0x256a754c0f902f6 0x26fc7464eab868e 0xd841ad87229d1b 0x3ab63618ac486c3) (w 0x270c2a98e8d0ba1 0x25dc757ce67177a 0x3aba758c6c3068a 0x1cc435a4eaf8d86))))) (q (q (q (q (w 0x3ab275ac9cf1d67 0x273c75bc6c31bde 0xedc1da85870b56 0x3ac475a4eb985a6) (w 0x3ac61a289771d72 0x19145318c950be5 0x1aea64ac3b70766 0x3b44e58e731d62)) (q (w 0x3ac64c7816b138e 0x3ab275dc2d31021 0x1ad275ec8551142 0x1cec2eb4ebf8e76) (w 0x3a0674083ac9d83 0x272a761c3930fda 0x26c2740c0ed1d02 0x320409c89a907fe))) (q (q (w 0x1fa452c87a9063a 0x180c0f98e810fca 0x3b0c45287090c86 0x256c15a85df1b7a) (w 0x32544bb89b90686 0x270c35d83931d5e 0x39cc75888d91d7e 0x3b44e586c302d6)) (q (w 0x147a740c98f138e 0x2d6c2d289b10272 0xed41d98ead113e 0x39cc74085871396) (w 0x3b44c78eb111b2 0x3a066fe89b08a3f 0x256c761c2b51d85 0x3ab44bb88a50686)))) (q (q (q (w 0x3b1635d85871d72 0x3b14763cebf1385 0xed416986a49d8b 0x3b02764c6c3076e) (w 0x3b0c4e14ecb9d1a 0x3b141a1895b1d96 0x2e747648977105a 0x15ec2864ec38d76)) (q (w 0x36f41ff8e809d9b 0x18444dc89a90bbe 0x3b2c4ad89c30c1a 0x147c7618ec50686) (w 0x23640b580ed1396 0x271c4c78e731d62 0x25da28fc9c70d76 0x263c762851f1d5e))) (q (q (w 0x3b44e589c702d6 0x271c7398eb51ce6 0x149c030852881db 0x131c25d801682d7) (w 0x300228fc9bf1d82 0x26a2600c3b10766 0x26d44e18c011586 0x215c5e987370e6a)) (q (w 0x1aec1a38e649803 0x1cdc740c9b51ce7 0x13940b54eaf8d6a 0x183460085fa9d63) (w 0x1ca44e189cf0c8a 0x1ad41db83b30e6a 0x3006757895b03f6 0x2efe41087cd177d)))))) (q (q (q (q (q (w 0xec41da810909fa 0x3b063068c949d6b 0x205c4d48b011cbd 0x26d42b08dd11586) (w 0xe4c76089c30a3e 0x13ac75889ad0d86 0x206474d451f82d6 0x270c2b0860d1ba2)) (q (w 0x273c3988dcd136a 0x25dc1a1895b0a3e 0x272c35d86b51d6a 0x147e75889ad1802) (w 0x21643e68ea905e5 0xb4c1b989a91cbe 0x25dc4ad840100b2 0x54426283470a5a))) (q (q (w 0x272c35d851f11b2 0x147e75889ad1802 0x26d42b08b2f1b55 0x25dc1698eb906e6) (w 0x398a40cc1fb098a 0x206446c4c018b4a 0x397c4d448199802 0x13946d58af31d7a)) (q (w 0x20662c38819135a 0xed41698eb71b55 0x25da579c587076e 0x256c5798c01951a) (w 0x17ca40cc51f1032 0x273c32283931a3a 0x2bce39a87291386 0x36ae1db83b30d6a)))) (q (q (q (w 0x374635d8eaf0691 0x3742754ceaf12b5 0xe4c64a4dd182ca 0x270c306895a992b) (w 0x1aec39a83431d5f 0xecc5794eb58d6a 0x3ad46d54af3876e 0x36ae2c3898f1ba2)) (q (w 0x1cd457983471d5d 0x36ac46c86b50d76 0x147c2c388191396 0x19a228fc0ed131e) (w 0x18143008215092e 0x122c27580169033 0x10e4570852b0a5a 0x2062570c05700be))) (q (q (w 0x17c67c852d1d7e 0x3ab2579c4090c0a 0x1cd44e58e691132 0x13942c386b5135a) (w 0x179244cc52b0a5a 0x22644e74cf98c5e 0x179a44cc6010cae 0x1c5c35a4dab87c2)) (q (w 0x26d444c852d1032 0x1814300805f15e6 0x147c4dc84090bbe 0x63a28fc0ed131e) (w 0x2c3c39883610026 0xd862d580ed0e62 0x179c44cc63d03e1 0x13c400b83d90bc6))))) (q (q (q (q (w 0x13141af86b30a9a 0x1c440df88d9068e 0x1aec2ef8e410cbe 0x3b40058013137e) (w 0x1ad41b089b50a3e 0x2c3e764897686c3 0x2e74451839319b5 0xecc66dcb850b1e)) (q (w 0x373c21c4dd1876a 0x32646728601042a 0x394a757c4030bbe 0x1ec75ac42714aa) (w 0xd144ad88d90c22 0xec41da83b30686 0x3abc4d486bb1d6f 0x272c4e18e6712ee))) (q (q (w 0x37444da87370e76 0x263c1b086b5139e 0x3b628f89b101da 0xb4c1b0c3930631) (w 0x3ae61a286b69ba3 0x270c361860b1929 0x1cdc39d89cf1396 0xbf42f24c958e62)) (q (w 0x3b0e042817c9d7b 0x3b1638f8dc30e45 0x3b267608a8d12b5 0x1b0c733839312ee) (w 0x1cec4e789cb1386 0x2cfa765c7310e6e 0x3b4642c8ecf8fb2 0x191476085fb0d3a)))) (q (q (q (w 0xe4c0fd83b70766 0x26d476586b48bf7 0x3b0607689b9131e 0x3ab255dc1fb1575) (w 0x1cbc4e78ecb8b1e 0x273c4e58b8516ba 0xed41d9872f0e6a 0x221c07c82f29da7)) (q (w 0x25dc1e982d306e6 0x375a76ac9cb098a 0x75c76a89a9095a 0xad4734822d135a) (w 0x23644e787291396 0x2f4c5ce8dfd170a 0x1ebc3e68aad14b6 0x3a6c42c885110ae))) (q (q (w 0x7ec76989c30c1a 0x3b0435a8e7312b6 0x147c4d880ed1372 0x3b64c783b50766) (w 0x63a28fc4e51579 0xbca55ec6d10a9e 0x15142844ec186fe 0x100c21b4ed38a9a)) (q (w 0x3b66354816a9daf 0x2bfa561c5a51585 0x26c276dc1510802 0x3b7609781511d0e) (w 0x3b0276fc14902e9 0x3b44e34ec185a6 0x3a3600b8e8c81db 0x3a2a770c4e90a11))))))) (q (q (q (q (q (q (w 0x18bc6cd4e8b802e 0x12ec4df8e8c9b37 0x3a2e4df8e8a9d1b 0x5da47fc09111fd) (w 0xa143204ee381f2 0x3b9e2cf85509dcb 0x179a774c4e91649 0x16a42e84eeb8bbe)) (q (w 0x380e70184fc9ddb 0x3bbe2ce86d30aa1 0x3bc6245848d0e49 0x16a4779c59f1d15) (w 0x3bde1e984329deb 0x335a5dec6c31779 0x272c47e8cd786fe 0x1bd277cc5530afe))) (q (q (w 0x118423285070d52 0x25dc1698ef89df7 0x17442bd89ad098a 0x272c1698cd69df3) (w 0x335c75c897699af 0x17244d68cd791fa 0x3be42a9857b0afe 0x272c73389c29df3)) (q (w 0x1cc439b873b139e 0x13144bb85d91dfb 0xad43d04ef99df2 0x144de89230562) (w 0x1e861bb8bd0800b 0x263c4e38ef91cb5 0x396e09c8dd097a3 0x329a77cc6b5138d)))) (q (q (q (w 0x12c433d4ca78d9a 0x2ef44e74eff8572 0x3c061418640977b 0x272c3618ec91385) (w 0x3abc1fd8e969d93 0x1aec1a18eb71352 0xe4c76489b91386 0x273c4c78efd12ee)) (q (w 0x3be439b873b0e62 0x2f8c3594f03938e 0xf5c1d782e109de 0x3adc74589a91d5e) (w 0x26fc2ef8b6d1e06 0x26e44e18ef50d76 0x3bf44bb83931d92 0x2f4439d8731139e))) (q (q (w 0x271c77c8737131e 0x10145f18e8a9d6f 0xd0c2ef8af31b7a 0xe4c76489b90d76) (w 0x26c439d8efd12ee 0x273c39b8ef51d6e 0x2f444e38ef90e62 0xde46514be3931e)) (q (w 0x15442ba89ad11fa 0x101474584eb17c6 0x3adc4d88af31b7a 0x13141a188d90bbe) (w 0x3bd476489b90d76 0x273c4e589770726 0x1cc439b873b1dfa 0x263c1da8bd11df2))))) (q (q (q (q (w 0x23f25e8c9c701da 0x154c2ba89ad0eb6 0x1ffa3adc3b10766 0x2f4424e84231ab6) (w 0x2f8e03d83b30762 0x3bbc7368b0f139d 0x2f4c5f189ad09ce 0x263c1d883b30846)) (q (w 0x127403d875b01da 0x13ac0b5475b97a2 0x394c52a8422961f 0x1ec3ad8b0f1362) (w 0x263c1d883b50766 0x18123adcbd1093a 0x26e40d4805b00ba 0x294c5808edd1cbe))) (q (q (w 0x2f8e4c789a901da 0x375a651c6111d8d 0x2f4424e8be30ffa 0x142408c83ae97c7) (w 0x356e2ba84e71cc2 0x335e2a985cd19ad 0x174c77e84c512ed 0x26b466b89c7131e)) (q (w 0x23646518be31ab6 0x271c4c789a90eb6 0x36f23adc6db17a2 0x26e45b68eaf085a) (w 0x1ad439889cf0bf6 0x26fc3ad84cb1386 0x87c5e889c7131e 0x18244dc475b8db6)))) (q (q (q (w 0x2c041188e5f03e6 0x109440387fd0f5e 0x22d430882b700f2 0x123424489c31352) (w 0x3a2c74684b5097a 0x263c1d883b30eb6 0x37fa3adcbd1093a 0x2c041188e5f03e6)) (q (w 0x109440387fd0f5e 0x22d430882b700f2 0x12f424489c31352 0xecc7458e8d096a) (w 0x1ad25f1c49d0762 0x1a9c35685510b9a 0x2f445f180ed0eb6 0x1ad22a8c98f138e))) (q (q (w 0x15444e5875b8e6e 0x122c7794551938e 0x30022a8cbd10aa2 0x271c4c78ef91dfa) (w 0x375a2a8c55112b6 0x182c2f9885717a6 0x325471989b897c7 0x118423289a91df2)) (q (w 0x263c5e885510982 0x2f467318551938e 0x19ea600c60d1d35 0x336c4dc4c95856a) (w 0x1aec1a3895b0bf6 0x39c446c83b50766 0x26d433686ff0e82 0x328e4c786b50aa2)))))) (q (q (q (q (q (w 0xeba66bc2b512b5 0x10ec01f80eb19ca 0x11bc2328e390a0e 0xf4c5a48e3316da) (w 0x19b44df8e69135a 0x15444da85df1396 0x1ad465189cf0e52 0x356e1b982f099b7)) (q (w 0x336e4128aad19b5 0x375c46c86111d55 0x336c4d484ad037e 0x26d435d8829182a) (w 0xecc28b8cdb8aa2 0x21546004dff876a 0x145c739882912b6 0x26d44c783b50766))) (q (q (w 0x30066ff89b90aa2 0x75c4d68ed511b1 0x2e741168e691bfa 0x1ebc3e68aad14b6) (w 0x3a6c42c885110ae 0x256c15a81fb0c1a 0x1ca44e5898f1ce6 0x26d465189cf0d6a)) (q (w 0x4bc0d548578aa2 0x30042c380ed1d0e 0x26e466d8e410e32 0x328c4e786b510ae) (w 0x6aa42bc551136a 0x201c3f683ad0716 0x256c1b986111bae 0x1aec262834712ee)))) (q (q (q (w 0x1aec1a38cd71352 0x37f474388d9025e 0x30042c389cb01da 0x15444da89a9095a) (w 0x328c4e7872910ae 0x26e2076c98f0d6a 0x3054210860b19b6 0x26a425680ed1052)) (q (w 0x26d41d883b310ae 0x7645a340ed8aa2 0x39a40dd838d0722 0x205c1d682f105e6) (w 0x26f449187e50f86 0x15444da80070006 0xe1b9898f05a6 0xe442cc81d91545))) (q (q (w 0xeb42e382f11ac6 0x1f9c42087cd112a 0x39a4605882115ee 0xad474189ad0ac2) (w 0x248c21e895b0692 0x26d421f83b1137a 0x1d0437f80ed1362 0x1ad433685510db6)) (q (w 0xdcc4c782d305d6 0x263c5df8e68800f 0x1a21ec551136a 0x1e2a889b51ce6) (w 0x5ac23785ad1d15 0x141c17f8d430bd6 0x13941e98d49164a 0x16662628e64887f))))) (q (q (q (q (w 0x26d42cc800712ed 0x2142003c5510d76 0x10fc2fb89ad1d4a 0xd0c4ad81fb0c1a) (w 0x1aec3a083b70766 0x12b44d480ed1362 0x154436d89b5000e 0x10fe4c786b50cda)) (q (w 0xd244d6809918a5 0x22d424e8165087a 0x12b44d486bb0966 0x25dc2a889b5000e) (w 0x17da21ec9b9087e 0x7ec30680031602 0x236463c895b056a 0x26e421f8977087a))) (q (q (w 0xe4c783b70766 0x10e404c80831d2d 0x22d44d4800307fe 0x1c24e84b3095a) (w 0x3b44d88551136a 0x32645708dbc8007 0x10f6276853a800f 0x177c003c3ff000d)) (q (w 0x2f4446c8c79087f 0x3b607689b1137e 0x17ec4ad85511d01 0x1ca44e780ed1372) (w 0x263c00189cb0d6a 0xecc3228be281db 0x2cfa259c9a9076e 0x19ec34e82ad000a)))) (q (q (q (w 0x263c1c987091afe 0x1f6453c88770a96 0x375c40387fd17a6 0x26a425684b31372) (w 0x273c0768551136a 0x1ad400189cb0e52 0x143088ea8800b 0xc4e580ed1352)) (q (w 0x163978bbc8007 0x23f2076c7350d69 0x13144bb80050ace 0x272c2a889b5131e) (w 0x1ad400189c30e6a 0xe2a889b51cca 0x3bda002c36519c1 0x5da259c3f9096e))) (q (q (w 0x1034293453b810e 0xe00189c68aa3 0x391a2ccc1210f71 0x16bc29445fb87a6) (w 0x7cc118485789d6 0x256e2758528916b 0x178a4bbc6ad0bc5 0x1ab44c7c5e71d32)) (q (w 0x26b6265843a9353 0x26e6001833f138d 0x3ba24dec20d0489 0x21c0be49c38232) (w 0x1aec4e349cf829e 0xe9419949b99372 0x2b862be85069547 0xc1a5a3c20d065d)))))))) (q (q (q (q (q (q (q (w 0x5f25dec1e7022e 0x169c6c04bbf8136 0xedc1d98d5097a3 0x2f8e13e81f097a7) (w 0x2e0e19a81e71705 0x7cc3218b791545 0x20ca551c5f70be6 0x27b400b80110036)) (q (w 0x45c08e883293db 0x14a42048dc89803 0x3645b54ca38a5a 0xc5c6e9831b071a) (w 0x2cbc2e08b6496d7 0xc0a2e0c3930d86 0x110266bc1e705be 0x2b7266dc45f0a62))) (q (q (w 0x7c26a1c3970732 0x178c13d8d498086 0x1bd43538d518bca 0x360639a862f15b6) (w 0x386a6e4c5df1249 0x4443aa4dd78c16 0x15846054dfd8202 0x5c00d884c9bff)) (q (w 0x318270dc8e90022 0xd6c0c74c6181ca 0x12d426080169cbf 0xa0c1aa82649cc7) (w 0xba2732c6f90dea 0xcc2734c0e905f6 0xc411f4e6d8296 0x226c17940318076)))) (q (q (q (w 0x376e2758dda9137 0x2c8a72fce5f0351 0x14b2591c6c306fe 0x35340ee4e7182a6) (w 0x1ed43a8879b027a 0x9b43724e738f6e 0xa9424c86669d03 0xdf474082f09d0f)) (q (w 0x2c5a740ca5b15ca 0x356a745c3930b1e 0x2e4a6adc1c70396 0x23ca0e2c941038a) (w 0x71448d8b5196a2 0x7160e381cb067e 0x24cc29484d91021 0x1f445b285870b1e))) (q (q (w 0x71448f8b3f0726 0x1b0c0e681cb0392 0x3a363df8acc838b 0x1eac115806702ed) (w 0x247c15a8b3f0faa 0x7241a3833f122e 0x245a74bc1c70396 0xae415a88ab012a)) (q (w 0x3a5e74b86ba9d33 0x253c39a894701f2 0x5e20e2c0f9038a 0x2d046ad4e9b81f2) (w 0xd1c48d89170456 0x3a6c0e381c9068a 0x1cbc4a380671d32 0x7144a98729129e))))) (q (q (q (q (w 0x254a0e2c0f902ee 0x1cec39889471d2e 0x71607c81c5126e 0x2ec60a58bb1123d) (w 0x1f5448b87ab0455 0x247c3f1831b011e 0x72c0e4814b0286 0x154033812f038e)) (q (w 0x24cc2c78bb08fc7 0x24dc4a986c3029a 0x1cd439d872f129e 0x7243f18e99128e) (w 0xd140bf47e38396 0x2ec64a78d5b1236 0x2b9474589530e52 0x22943eb8b9d0fa2))) (q (q (w 0x72c0e4831b0fb2 0x24dc39b8bb09d17 0xc6c3e88ae51d16 0x52c0a6891f1266) (w 0x1f8c09781cb0392 0x23ca0e2c0f9038a 0x6fc49b47e38366 0x1f8c26288ce9763)) (q (w 0x3a5e19c86ba9d17 0x35ae0e381c91ad5 0x91274cc5a31ce1 0x32ea74dc1e50066) (w 0x1ce45814cbb8426 0x3a960af852e9607 0x24ba754c4d101a5 0x38ba755c4db18a6)))) (q (q (q (w 0x1ac41834eaf8c5e 0x3b1e09c831a9d6f 0x30825e7cbcf0a31 0x13945924ec983d6) (w 0x33be0f38cee9dab 0x35ba76ec8191b79 0x34742fa4ee98bbe 0x3bbe3e987089a3b)) (q (w 0x11ac1f04ef38726 0x1c9c354852e9deb 0x3be658085f48a5f 0x1c1a77ec5871919) (w 0x29d2781c6c30b1e 0x6ec4794f058ac2 0x3a2e745894a9e0f 0x102a784c37f11e5))) (q (q (w 0x3c363018f0b8926 0x2b940e38f0905e1 0x3c260e58e8b1236 0x6fc35a8731126d) (w 0x251c2678eaa9e1f 0xad449580671156 0x34bc6b5822f0566 0x21ec3d381c70392)) (q (w 0x1b0c3e181cd0396 0x22ae745891b1ab6 0xf942ca8d730845 0x217471987bd0782) (w 0x183c308862b1276 0x93462a892b00f6 0x22ac312893f1246 0x154c299845f09b2)))))) (q (q (q (q (q (w 0x1b0c5dd887b0dbe 0x7340e58f0f12a6 0x1f0c1b9889d0ffe 0x252c6ad87cd112e) (w 0x24bc745891b1e12 0x7364a5833d122e 0x7240e68ec7123d 0x73678487d10396)) (q (w 0x1ad43988f07126d 0x246c5d689531296 0x3c243e8891f1d16 0xcfc4a5424d8392) (w 0x7360e688cf049a 0x9362f184650875 0x7364a581cd0d75 0x246c0e585fd11e5))) (q (q (w 0x299a0e6c1cd1d16 0xcf435b45338e72 0x248e19f8df09157 0x24be0e6875b129d) (w 0x2ec2479c37111e5 0xd443e8492f925e 0x71c0e581c9167e 0x247a0e4ce8b1236)) (q (w 0x233c0e281c918d2 0x1ad43948953125e 0x246a0e4c1cd129e 0x322a0e6ce8b11e6) (w 0x26c0bb4351857a 0x122e24585d891e7 0x252a48fc6c91021 0xf0471941c98392)))) (q (q (q (w 0x24fe57584fa925f 0x2ec636188970dc1 0x24dc4a986c316a1 0x1cd439d872f129e) (w 0x3a2c48d81c70396 0xf8c21b41cb8d6a 0x71c0e682f8926f 0x24ea0e3ce8b1236)) (q (w 0x1844306892b087e 0x71c3e487ab1a5e 0xcfc0e28917056a 0x233c35a86bb068e) (w 0x72449989410fc6 0x10f20e2c1cb128e 0x10c1f041c7828e 0x18d426386968393))) (q (q (w 0x73626885d68397 0x23620e2c1c51295 0xedc2ee443d9372 0x1f8e1db88088bbb) (w 0x1fba404c3b71015 0x11cc77243b7876e 0x202e0908c008fdf 0x336a467c4631df5)) (q (w 0xd045de48d98c2a 0x246e2bc8a68922f 0x3852495c6cd12b9 0x1b346a349338026) (w 0x250609089b69277 0x36624a3c6151a6d 0x1654240494b8886 0x4a4006812c8903))))) (q (q (q (q (w 0x4b617089168253 0x120248bc7291275 0x34d427b44818942 0x127c03789d11bfa) (w 0x4442108427094a 0x157c220493b838a 0x6c6cf494f8aaa 0x1dc5b388dc92a7)) (q (w 0x1ed465987e280ef 0x1c1c137828f069a 0x228c6aa86dd148a 0x2e7452d88110fbe) (w 0x4ec06d8a47104a 0x136c186800305b6 0xd343da40db838a 0x2914383826f051e))) (q (q (w 0x296c4518d550dba 0x4f428d8825173a 0x1dc43b9874707d6 0xa3e0e2830d0006) (w 0x2914137834d1b29 0x296c4518d550dba 0x1dce0e28825173a 0x35b436e826f0f69)) (q (w 0x204443d889d1116 0x714188834d0732 0x44c0ca87e08fbf 0x20446aa82ed0882) (w 0x1c2c44e88a314b6 0xf941f488090fbe 0x1d443aa87730a2e 0xc09e81390e96)))) (q (q (q (w 0xa3e0e2828f061a 0x1f7429e81950305 0x1db442e862b0c96 0x1c1c137834d0732) (w 0x1e2c6aa86dd148a 0x2d6c3b98a5b1146 0xa3c5238825173a 0x136c186800301b6)) (q (w 0x36e0e283c3078e 0xc443aa880910f5 0x29141f583e90276 0x294c53c85170a32) (w 0x60e0e2830d0006 0x205c37080db09f5 0x136c1e381831116 0x1a94242880881b7))) (q (q (w 0xc441a6839904de 0x35b436e86e107d2 0x225428b8519148a 0x205c57b8a5314f2) (w 0x71426d80db09ee 0x60e64d84f681b7 0x2d8a0cac1c50e89 0x2bac17c428f8e5a)) (q (w 0x1bdc2a9836509f6 0x11ac37e43118dea 0x5b45358e528a7b 0x1a9609c807b07d2) (w 0x146a3a2c4690391 0x1dce1f484e30266 0x1a8c3708bdf191d 0x300c2fa47df8d3a))))))) (q (q (q (q (q (q (w 0x25761f485f28fc3 0x1aca4dbc13902d9 0x168c0e649b98d9a 0x4c005812a94d3) (w 0x1efc41d85968257 0x20ee1f4851a8b2f 0xc6a535c1231b71 0x13da5a8c13b05b6)) (q (w 0x296c556856917d6 0x1d1c3b8811296cf 0x1e640ef4113838a 0x2ef608e8e0c83bf) (w 0x1aca600ccf31895 0x19843934c038e22 0x336e103823e9967 0x34be16983730b81))) (q (q (w 0x5c008801b10f9 0x122c2e948c39186 0x34d63948b628917 0x4e409d813d0225) (w 0xa1c146867a9a6f 0x19ec13589469a8f 0xddc3704d558cea 0x35ae6db83ac9ab7)) (q (w 0x5026b9c39305a6 0x50618c8317009a 0x365602f80630a59 0x366602a80590a59) (w 0x342d281571945 0x32443864d9f8032 0x1b242c987069923 0xfde3fd83f69b6f)))) (q (q (q (w 0x7142c9859515b9 0x36e63968d5e8ff7 0x22b2706c63b0de9 0x7145e348ad838a) (w 0x1d1e0e28746978f 0x1d22004c1c50011 0x7144e84749838a 0x1d560e2875493a3)) (q (w 0x1d423a5c1c50e95 0x7143db4751838a 0x12160e284848f6f 0x1db23dac1c50f69) (w 0x714128476d838a 0x26ae0e289aa84a3 0x361a56ec1c515b9 0x71465e4d87838a))) (q (q (w 0x38560e28e24997b 0x350a5b5c1c516d5 0x71444d4d43838a 0x37f60e28dfc9137) (w 0x91a0e2c1c51ce5 0x2302105c0850416 0x27ba712c8e5012a 0x80a739c9f30e6a)) (q (w 0x1eda3d1c7510f46 0xfb42fb4e8b8ea2 0x27062ef89c09d57 0x992763cdfd0881) (w 0x1aac368832f040a 0x9fc13986909dcb 0x7743a8879c9df7 0x3c262ca870c9e0f))))) (q (q (q (q (w 0x19ea787c4ad1921 0x5c4344f11895a 0x3c4e505801b0022 0x108278ac7550881) (w 0x17d278bc49f07ca 0x1f64580831b0d42 0x13b40ac85289e33 0x3c7631786969e37)) (q (w 0x90229ec4690a79 0x1bd278fc247006a 0x40c4814f218d56 0x1a742fe4f238212) (w 0x7445fa4f2598fa 0x340e19b8d0297eb 0x3c9e07a854d031d 0x5446ca8d991549))) (q (q (w 0x3ca60a98c46954b 0x15c63de88350ae1 0x3cae651840d0a59 0xbc4179802b1e0d) (w 0x3cbe0f685ea9e5b 0xfa41f58dfd1011 0x2b363a48acc9e63 0x3cce129825d070d)) (q (w 0x18125f8c33517e1 0x203279ac20f0812 0x194a79bc58d0b12 0x8145d54f398516) (w 0xcf4198832d1757 0xcc45d589909e77 0x15b40878c4e9323 0x14925d5ca5b15ca)))) (q (q (q (w 0x1c9a627c11d066e 0xdc474a4f3d873a 0x3d061e18f149e7f 0x3d0e1ea811f0a19) (w 0x1c2411687a9113d 0x1b0c322860d03f6 0xb4c09c83189e8b 0x2dd65ba82329e8f)) (q (w 0x3d2630e86230ded 0x3d2e30180630c01 0xcba7a6c6210c3e 0x163c06d4f4f82a6) (w 0x7ec5c740db8d86 0x3d4e3618a629ea3 0x5b27aac10902d9 0x13942a84f578f0a))) (q (q (w 0x365c2fc45519d62 0x3d663148adc9b2f 0x28ba7adc6a112b9 0x38fc1964f5d8e42) (w 0x31041794e3f8656 0x3d7e1f484209883 0xbc27b0cb410465 0x3d961198f639682)) (q (w 0xfda7b3c3e30c0d 0x38ac78943f78eaa 0x17946a485e29ed3 0x188430e82591a93) (w 0x3db609d85189ed7 0x4c030805d16f9 0x17c02d8b7c9edf 0x4640bc4f718026)))))) (q (q (q (q (q (w 0x3dd62728e009ee7 0x34da661c05f1985 0x1472016c4f7005a 0x243269bc58f1cde) (w 0x13947304f778376 0x2c142944f798afa 0x3dee0a5817c960b 0x8ec2f24f7d8136)) (q (w 0x39b619d8e6c8477 0x243647481b31219 0x1c7a7bfc1bf11d1 0x282c3988f818b56) (w 0x3dde30f86231eee 0x39b27c1c1bf1415 0x292c51e4f858716 0xeb2525ca5314f2))) (q (q (w 0x8ec35d4ab5956a 0x8ee51386210c3a 0x8043278dfd11b1 0x2b1417986df1776) (w 0x2b9452d8b8f0e12 0x1f943f38a5914f2 0x1b0c1c982d3075a 0xe2418148d986e6)) (q (w 0x1ad439d8f829f0f 0x3dac35d834511d2 0x3e0e12f8259059a 0x3e2616a82d7178d) (w 0x14b211dc23b1f05 0x8ec5134f8382be 0x32d61f48cb48477 0x33761fa813d19b9)))) (q (q (q (w 0x2c046b0cd61062d 0x5342964f8b8fb2 0x3e3e03d82329f1b 0x32d27c8c1011599) (w 0x2b727c9ca531602 0x18742f24f958c92 0xcf47b54f978c42 0x3d3410c4f99973e)) (q (w 0x9643394f4d8c06 0x28ac7a4890d04c6 0x97c30f8f4c84b3 0xe4c7ae425f8c42) (w 0x98e30f86230716 0x3e02339c3471219 0x3e5a311c61f0c46 0x188c5178f4503ae))) (q (q (w 0xd1447481bf1416 0x97c15a8a171ed6 0x964131867312d6 0x187c11d868f1446) (w 0x1adc7cc899f0c3a 0xd1c1a28f6a8477 0x282c12ccf7f0d76 0x3cb2131c23b0e6e)) (q (w 0x3d44179831901b2 0x2eb43d0820105a6 0x1f343ec86c306e6 0x3d4c44e8a5b114a) (w 0x7cc5d6461d8726 0x19ce30e8a168c47 0xe4c50b82b51e89 0xd0c4cf825f12d6))))) (q (q (q (q (w 0x1aec1318a2b0672 0x1cec5118f77145e 0x75c11d82591416 0x180c339425f9f2e) (w 0x3dac19e8235133e 0x288c7cb825f130a 0x28bc12c8a0b0e76 0x98c51586bb1eee)) (q (w 0x26fc310861f0476 0x28f434f895c8477 0x3c0c44f8b5b10a6 0x163c2e342598b1e) (w 0x424584425f895a 0x187e56b895c84c7 0x24b2310c5830a0d 0x19ce7568a6d14e2))) (q (q (w 0x23a61c9868f8272 0x328a486cb5f1919 0x2572496c14d19b2 0x227c34f896b90a6) (w 0xfa43228c8d121a 0x3d4c56483ac921b 0x267e02e840c930b 0x1ed24dfc1d70bd1)) (q (w 0xb541784a0b997a 0x288e16c8316942f 0x17da515c76d10b9 0x16544064a2f978e) (w 0x13342e84a6d8b26 0x1ed40fc874a94e3 0x32f615a83ac95af 0x3d1609981370ea9)))) (q (q (q (w 0x3d26363836b0dbd 0x3d361bb82b10759 0x19f27aec0f91705 0x57c6234f6b88ae) (w 0xe541c787b69eef 0x3e066638a629eff 0x136c5b34f978c8a 0x3e6e0f985f89f33)) (q (w 0x17d27cec3910389 0x19146468f9f8d32 0x3e8e0fd8f929f43 0x1ed27d2c13d0e95) (w 0x3a7c3da4fa7871a 0x33761008cdc9d3f 0xeb45c7822105e1 0x3ea63f687d90f9a))) (q (q (w 0x260a080090ef1 0x6a20a0c03707c1 0x4443a5477980ba 0x8ee11d8a269f57) (w 0x289e035813702d9 0x3eb624184790cf5 0xeb26dcc5ab1b71 0xfd428d41998332)) (q (w 0x3c227a2cf450eaa 0x11fc6e54faf9efe 0x15ca7d8c5950a2e 0xaea3edc7db106e) (w 0x14411742bb8f82 0x3ece1c987088f83 0x11f40138419174d 0x291c29b851b02da)))))))))) (q (q (q (q (q (q (w 0x136c27d84fd08b6 0x1b0c7cc84409f6b 0x1eda7dbc5930b2a 0xf9478a4fb985b2) (w 0xd3c43d4fbb878e 0x3e846868e1c869f 0x341611d8d049a1b 0xcb27d0c2170c09)) (q (w 0x3c526bcc6c11af2 0x3ef6086855b0ad6 0x11026bbc0231aed 0xdbc17c4fbf8786) (w 0x4447c84fc183b2 0x1b242204f91887a 0x11fe386870b08fe 0x2b327e1c26b0465))) (q (q (w 0x1b2443d4acd887a 0x136c1e18fbb1e62 0x43c4664f318202 0xb4c0ec8a5c9f8b) (w 0x3f2608789069f8f 0x1c2a7e5c7551011 0x34921a6c6cb069a 0xf941e44fcd8cae)) (q (w 0x20d441b87bd0fea 0x21ea1e4c45b0ae6 0x156440647f58bba 0xdac50b48358ad2) (w 0x17c62f88674906f 0x13ec27e845b0329 0x3efe7df84f6942f 0x3eee1e183eb1f75)))) (q (q (q (w 0x3f3e0d784990e4d 0x8ba3e0c04b0f81 0x1f0428d804d0092 0x1f6c22f8f6a8093) (w 0x2f8e01d8be28f83 0x1f067d685310f81 0xbe27b5c45d128d 0x38a1bdc1d906f6)) (q (w 0x195c30140e38276 0xfac03784269fa3 0x3f560fd85f89fa7 0x1c0638086450fe9) (w 0x3ef23fac6a70bc5 0x6ec47d4fbd81fe 0x34e609d8d389faf 0x19f27ecc63b03e1))) (q (q (w 0x8ec1324fdb856a 0x2dfe11d8b7e84cb 0x2e4a43fc23b10fd 0x8ec5b64b938476) (w 0x2b8e11d8ae296db 0x2dca1cec23b0739 0x8ec6994b738476 0x4611d80109a67)) (q (w 0x6a00bc23b002d 0x8ec4a2401b8476 0x379e11d8de6928b 0x39926c1c23b1b05) (w 0x8ec0034e658476 0x10fe11d843e800f 0x254a731c23b1cc5 0x8ec79d49538476))))) (q (q (q (q (w 0x3cf611d8f3c9e77 0x26425fac23b17e9 0x8ec77249918476 0x3b9616c887a8477) (w 0x3b921a7c2d9069d 0xe443db4ee58d8e 0x350e6a185969fbb 0x3f7e008801b1091)) (q (w 0x20e27f0c56b0b2d 0x4144834fe38036 0x3f1446a4fe591c6 0x18cc2f24bdd97ba) (w 0x43c4874fe783c6 0x3fae7408f2c9fd3 0x3fb60f186330bd5 0x26427f7c10f1229))) (q (q (w 0x1aac3914991874a 0x3fc60a583a51556 0x1a6429c8d670b2d 0x359e43986768a73) (w 0x6ba7f9c3a704c9 0x2f60a480bd1cbe 0x235a560c63b1581 0x1b927fac9750212)) (q (w 0x12c28d4ff786e6 0x388e0f38e228097 0x22e27fcc69d05e1 0x5c7f14ffb812a) (w 0x9a41d64fe38022 0x1eda134c2f11e5a 0x25fa3dbc36706de 0x1b82796c8e30212)))) (q (q (q (w 0xfac28d4ff99ff2 0x74c0e783069ffb 0x2dcc1d38bee9fff 0x400e7ff8e7d2003) (w 0x3972802ce87035d 0x4244c34e5d874e 0x24dc28d500791d6 0xe9c6594937825e)) (q (w 0x402608788fa9967 0xae403e500b92ea 0x397672e8d32a01b 0x2fc27fec13d1ff9) (w 0x79c775500f83ce 0xafc1628264a023 0x199c2258b7ca027 0xe6c1324b7d9d0e))) (q (q (w 0xbc50b439b8742 0x6c00b801ca02b 0x15b446650178022 0x23c096887ca033) (w 0xbd243ec085012a 0x3c8280dc4fd202a 0x4247e24f218c72 0x407677f81c29f8b)) (q (w 0x3f7a80ad01505f1 0xdbc7834fdf802e 0x192433d4f07805e 0x2d1c3578924a03f) (w 0x40861b18264924b 0xe145b9839b15e9 0x3ef43aa8fbea047 0x3b7e0428ede9f7b)))))) (q (q (q (w 0x3ef608680ff1f79 0x3d02146c28d0405 0x19343844f41878e 0x40961cd8e6c9f7f) (w 0x409e4ae869914c5 0x40a65b98295047d 0x247a815c20f0489 0x6cc47d491f9012)) (q (w 0x323436487daa05b 0x32c44e0502f87de 0x12746aa49c19b92 0x40ce07c8174a063) (w 0x26ca136c26d05e1 0xa241d650358e72 0x40de32686768513 0x404088874b1069))) (q (q (w 0x145a81cc4fd09ee 0x1fd265cc3e91972 0x20c23faca670c5e 0xa34386503b810a) (w 0x1d5448f428d971e 0x333248fc3c71e82 0x3336691856d06fe 0x272281ec14b1725)) (q (w 0x181281fc15b02aa 0x32c43014f0d9e1a 0x410e3ff8426a083 0x4116488810511d9) (w 0x22ae4c587371155 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1153060609606950973),(3,8523413693780588937384),(4,51509329287318229683920247373133037572),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(22,462799306899207946952516221462738133770261),(24,6789194545579405975685),(36,846840451219166216171825692679),(37,12617964804666367746055),(59,900803498021822473),(84,7674768869353539567749),(94,8191336267255530012807),(104,7674764365755724210318),(109,314474552489432276285918879799),(111,1270064574820999191),(112,12544200348019135275027),(113,1062178850868946647605405974547),(118,16980582641),(121,12654849277920501211156),(125,940944446718709459338985570348),(137,163423802254450952530827460612),(148,116560313385109),(149,116560313360519),(150,99517144965267),(152,1396149973036507155),(160,954875284611965065),(181,122060220809351),(193,257519336601526065335468851208),(194,138003139313814),(196,155039394127890),(202,22972247214609227875139588),(204,1441185968840482837),(226,3456759799952514301659015063176339587286056964),(227,1040449724912705683),(228,954875284611965093),(229,9445872508951267483824),(230,1153054010859307153),(238,1315075283132653572),(239,1747425245675167748),(248,810742502202318980),(257,10847144907794660253702),(261,6789226074625289691271),(268,819750800968704134),(269,1035923583082487942),(270,1035927981531652230),(283,833265998501306502),(285,626473526762809309505936179350),(294,1017926229218066568),(296,1769972931565568044),(300,314474552969101674194794111049),(303,106390158108042179981795401),(305,15384967400829514850329),(306,102266259734690),(308,53175366976981385380365088319374245894),(310,11363685274753373192237),(312,128452353101016640017170444),(324,115464222261428487344062511),(326,520002970203373528736757681221962320642054),(327,1148557009174143198),(328,128452426897000134244352014),(336,8191282194922742087814),(349,123616797346970017514979344),(372,837769598330101906),(392,5192923331761277002917761473871892),(399,2109625640725028670359478737354774),(422,1720444882952626235),(423,15237452002731642806327),(424,936844941103079560),(425,130870721258093759498174490),(431,100067639189659),(432,1396185707164614678),(438,1711436584052023325),(445,11363433064927097757716),(461,105015642783906),(462,1148522920622260386),(471,80273342496835),(475,26374619235),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(484,168797668211071234015058216751266124759044),(485,1459212463857246212),(496,954875284611965060),(507,252563344724350999821138575364),(517,963883583378350214),(518,1035941177416278150),(519,1035945575462789254),(520,1035945575865442438),(542,548888),(543,1040449724912943272),(544,15053020595190753755202),(546,923326993851793540),(548,932334193106534532),(550,1121523314164293729),(551,986377388634980484),(552,119860593524899),(575,8276168942867201469388755357417534),(576,15237582624165011775561),(578,1842030525603495980),(579,12654961887705280823366),(581,140752589652175),(583,999914030134444182),(593,123314603042287727034376258),(597,1657386792460812336),(601,1085485721992159433),(610,16711590041),(617,8855455092055700259016),(632,981902380739747986),(636,28413151353713249686683668),(655,1139528917520589001),(656,1121523314164293758),(658,828761849185075333),(663,77077802650529023699435670),(665,1139548160853287132),(667,1531276106215890964),(668,487305287266716348077906407224620857499714),(669,905307647808536711),(670,1153060606586691772),(677,136904700715105),(680,8486502191235465855176),(696,2150173130585465956269840052797468),(709,119688342092277903713206338),(715,311992929976338370547801489474),(716,990910129817165977),(736,38388006895665056579993638),(750,27112816739),(760,911158025053409146512668680231),(765,120960709206217),(766,562996686222671901),(782,38388006967746290856157237),(783,111527465611576750140743753),(784,76170591758968490735272132),(785,1396207702229049397),(789,1639371844329504812),(790,1639378441399271468),(800,1135039063399170220),(809,13503521126143398363182),(810,13503584177088541343790),(818,1144046262788341966),(819,1080995317645164718),(820,1144046262788145326),(821,1144045712428351662),(823,14020088513050473570349),(825,38388006882169101574660118),(839,38388006882169101574660121),(842,9445881516150924902576),(850,255041945254959775914255392788),(876,1144052860663316666),(884,936845489248256009),(896,1022660578643487147122712264754),(903,7748766872050519959116362566647870),(905,1544788004811014224),(930,995412079304810661),(931,1751936540138848260),(932,1769950938648330244),(933,1787965337157812228),(934,4612100396326377136148),(935,124824616366432827151122451),(936,1823994134176776196),(937,3318039),(938,1842008532686258180),(939,7748447747163028619411),(940,15385147558008749203476),(941,16980582625),(942,11400650838089163833364),(943,11843318661460032880688),(944,4686035998007800537158),(947,3318029),(949,126033542186047456325828627),(950,1751958533056086060),(951,124825649438156246720233486),(953,12618036865012607426579),(954,3318037),(956,999908529019207815),(957,3514653),(961,3514649),(962,3547417),(963,3186971),(964,3219739),(965,3318043),(966,3350811),(967,9371635122109512581172),(970,3318049),(971,3350817),(973,3252517),(976,1711436586065731629),(977,252559716987521837668862312452),(980,3449129),(981,3481897),(982,10957834394281592782856),(983,3547433),(984,124826092160020613624643610),(985,126035017979635242799349786),(986,1783483730447679532),(987,1819512527668027438),(988,120960709206164),(989,126941712344346214680379418),(990,14352044320389790793794),(991,14499618272979467206722),(992,500916249433730844350698202408922258997276),(994,1396198901304148006),(995,13154230309),(998,3547445),(999,16912982191),(1001,3137847),(1004,3547447),(1005,2515281263158786803703400460992540),(1006,14942340130748496445506),(1007,37782326446705681365180436),(1008,886458763938104537795170590758),(1009,26643054691),(1014,3547457),(1015,138554573168781),(1017,3252549),(1018,1153060609002799300),(1019,33853944681730844303654916),(1021,2576128491667288936085707345477676),(1024,314470925933311835585707646984),(1025,1481734860644696132),(1026,2941257),(1028,27381252195),(1029,815235655193903188),(1030,14610298737421724516418),(1031,3318109),(1032,1878068121400131634),(1033,1945622115810689074),(1034,80273342496875),(1036,76775645023140106882039943),(1037,12581251468754743345222),(1039,8892267485169498333326),(1041,113260906021007),(1043,140203706269883),(1045,68010305456965959386546318),(1047,756685010740740136),(1048,900800198816596040),(1049,954843394345042004),(1050,119688268305299409180672066),(1051,1387177408666705956),(1052,1134987379439861884),(1053,12618036865013211799574),(1054,1143994578694602878),(1057,3514721),(1058,1080944183911415920),(1059,963850593599782998),(1060,819735405523927094),(1061,1035908187637710950),(1062,684627416702812184),(1063,2941225),(1065,3449191),(1066,3481959),(1067,14698602646),(1076,1008886589873487968),(1081,3481969),(1082,810728206269186100),(1085,1860053722890649650),(1086,815244451555385360),(1087,8523251547150365327510),(1088,4169450589554852831249),(1089,309519165997544756919897989124),(1090,968375087236669593),(1091,114855812059160868717305916),(1092,76472860084835697019748486),(1094,13023973326523772584006),(1095,16911933493),(1100,8744680027829260558468),(1101,51177427936563469212387987540404125700),(1109,75263934130101534621401140),(1110,51177427936563469212387987541813526534),(1114,10921224649951651635208),(1115,1085491219550249096),(1121,981897982155816976),(1127,1153060607123661005),(1132,314474552710761668426156384304),(1133,136354073264332),(1140,4686035996358532849689),(1145,905316444102901908),(1146,114362699284613),(1151,1085491218744549509),(1158,314473646385417427664969064521),(1163,1148557009912176828),(1165,1153060609002791125),(1166,1116993323170717828),(1167,38091802664553436955885051710210602767118512570374),(1169,1139547610023387289),(1170,8523287575947384266902),(1172,1544768760739938326),(1173,1148555906038276244),(1174,8523395679380938440857),(1175,15839584325),(1176,1153054011731747021),(1177,1035946125218201747),(1179,103370574050956974897160274),(1181,31060567259791251540050830394205915729809016954901),(1183,1391662868097286164),(1184,66498779207020608142491780),(1186,1148541615004549255),(1187,37480722203628425615786028),(1189,138553499295951),(1191,123314344747336099095494722),(1193,981897982156251301),(1197,122060489285782),(1198,108202919607636519910301769),(1205,127243501266566929411924041),(1211,15839420612),(1212,828761848581095571),(1214,9187433413538822389784),(1218,38388006967746290587762736),(1223,1017921280006226052),(1224,77075810226505036154028182),(1231,1035941177416278159),(1236,950367285595668612),(1237,983027757818548728225922727940),(1238,1085491218744901768),(1239,12080619581),(1241,9445818456959444811983),(1243,10330568524683177787400),(1244,1148557008368713906),(1245,38386863152510234679238678),(1246,8523224525001905701000),(1247,129757540286501),(1248,9372026980360896495785),(1249,117111478493331),(1250,1148550411634270377),(1252,136349240836228),(1254,846777897163571333),(1255,905324692453400711),(1256,262468981064678267941168398340),(1270,981901280825409620),(1278,981902380337037398),(1285,2150098843603716468584700197396484),(1291,6896229739833882389283882276012036),(1297,1396149973305188390),(1299,10330568516986596392967),(1301,1643872141999194156),(1303,3991977687542609296293890848450006720660520964),(1310,12618036868861838114889),(1311,12618036870511105556559),(1312,16643498037),(1313,855785096552554646),(1314,1720444885033271358),(1315,1540282755446382614),(1316,114860497212369227316109380),(1317,124826276812127629019258942),(1318,140754199847065),(1319,11363577188362450542617),(1320,1148536116574019782),(1321,3383639),(1322,2810185),(1323,255044061059611549399232200712),(1324,3383607),(1325,3416445),(1326,3456788386828252150479121184780894575161032708),(1327,131401304367238),(1328,130857387319462),(1329,14093884496544566927422),(1330,1153061708313116883),(1331,1153060609606951132),(1332,9445881516150522306705),(1333,7859209291242790887558),(1334,119688342092276803664707650),(1335,1116976829422428209),(1336,1013431976714641553),(1337,9445881522748665798861),(1338,1531274456680013844),(1339,140202162667673),(1340,3383679),(1341,3137917),(1342,1013428127551529110),(1343,959382182841196677),(1344,309521886228293921513503588400),(1345,309521886228302930912586989648),(1346,11363464594523139842073),(1347,119859049816219),(1348,1148557009912430812),(1349,1067469668241768532),(1350,16711590057),(1351,990909030104211609),(1352,314474553079809160784370073648),(1353,31133234447846165530722324),(1354,3121473),(1355,2271904730338006202848682145497134),(1356,1153061709319733436),(1357,1121506819476496532),(1358,101716973527080),(1359,17114833145),(1360,3449141),(1361,59488125375526724659727937540952178758),(1362,8191322753158112985223),(1363,2941271),(1364,2548021),(1365,1148519072331612310),(1366,3416405),(1367,2892117),(1368,139104396001476),(1369,1040455773166575782),(1370,169878707732528),(1371,3449173),(1372,123709488251030),(1373,38387195238940657773371433),(1374,139105066508434),(1375,101715093651496),(1376,1153061709319471277),(1377,123709488177287),(1378,1720444884831944759),(1379,9408852905719019782279),(1380,3137857),(1381,1148557008301686972),(1382,1992356458997280194564),(1383,2629943),(1384,101715093553180),(1385,11363577185613537116185),(1386,3137905),(1387,17613609726801645310645872814238875652),(1388,1116976830227316788),(1389,1153060609002799292),(1390,262470492037476332793191841836),(1391,6789226075724801294471),(1392,1139534415078768836),(1393,105015844151461),(1394,3416373),(1395,101716168220726),(1396,9445872508950931939516),(1397,2793781),(1398,25692699239112873404039188),(1399,25692699239113973116993556),(1400,99135754491495030840434705),(1401,9187519004481194483847),(1402,7010591510958125162646),(1403,3514709),(1404,140204713124024),(1405,140754199945385),(1406,101166412488840),(1407,123709488152726),(1408,3383655),(1409,1139543212849635536),(1410,8191322743814277611670),(1411,9445872500154973159629),(1412,15384967400829514850324),(1413,140754602959056),(1414,8264704347757563273269),(1415,122060489285767),(1416,124258908332187),(1417,15237506058024618049606),(1418,9445872508950126370985),(1419,115465033918152339079282710),(1420,101166009729078),(1421,124257968496773),(1422,3121461),(1423,1391681012522254396),(1424,37783433282875301464145940),(1425,14020097521897922011165),(1426,117112082866324),(1427,1157563659545469103),(1428,905307647808536721),(1429,905324690440110225),(1430,14130714927699797540912),(1431,38388006873147058443141158),(1432,1179745),(1433,15033171993),(1434,124258841370820),(1435,15168315597),(1436,1121498015665127448),(1437,10201341976),(1438,314474553079800153585719427120),(1439,1396185707164614694),(1440,2531625),(1441,14227873876),(1442,76775054650753708889129102),(1443,8523224525002509721750),(1444,124259109773476),(1445,1017933926738911410),(1446,1400688211777126460),(1447,37783433282875301464260644),(1448,1396163716931960851),(1449,1387154318989631508),(1450,140754199961753),(1451,10921215642752396894246),(1452,15839543333),(1453,3449175),(1454,3137879),(1455,1724930340168548422),(1456,3449161),(1457,1153061709319880926),(1458,38387896201690914952200230),(1459,15385147574503101579341),(1460,99136086640987943144554504),(1461,421967749342159458715783104809592705564676),(1462,1135039062660972740),(1463,684615869347373080),(1464,1400652473018236948),(1465,1139514621721690274),(1466,13614165527149926449160),(1467,16912449633),(1468,1148548761762906291),(1469,1878069772278267964),(1470,4868370109736605151514842136494226),(1471,9298240001319292731525),(1472,1387141674270367780),(1473,100617462030484),(1474,12618144956902162448454),(1475,2793801),(1476,684600475916083224),(1477,139103389196484),(1478,139103389196452),(1479,1396149973036736550),(1480,9371945888628964769934),(1481,6789226077373598974100),(1482,83571272818712),(1483,1126024165750956215),(1484,11806600823041111228440),(1485,3121495),(1486,3514711),(1487,140754199961781),(1488,1400671166997872710),(1489,936859236566179973),(1490,1265559329550417942),(1491,262470492037476336092465086468),(1492,17046683673),(1493,15385147554160458506269),(1494,1396185707164639270),(1495,15168208933),(1496,1945624866401779772),(1497,1139534965237235890),(1498,12544222866021097578525),(1499,122057536102550),(1500,15033630816),(1501,1711437685778513980),(1502,828761847507329157),(1503,905324691513876630),(1504,1540282755446382662),(1505,1245281),(1506,1153054011731607725),(1507,2150190453584585897409895756611588),(1508,954831846989602900),(1509,1148555905367113890),(1510,76775054650753708889063447),(1511,28412966863738020437475350),(1512,9445881522748665897167),(1513,13208440776058102145091),(1514,257515709381291302889053274120),(1515,34155733401264832295256072),(1516,7748821399743546596138860742688828),(1517,1143983578141630485),(1518,98966247743509),(1519,3121493),(1520,114860497212360430753120276),(1521,98967322140813),(1522,563000536660877337),(1523,17046896766),(1524,124258572869796),(1525,14020088513049064480837),(1526,277331515939624790701357154348),(1527,1153061709319749822),(1528,846777347407683748),(1529,1950092727203282982),(1530,1040433780048076967),(1531,99136086609449551411879944),(1532,99136086609449551411879961),(1533,1157565308677652505),(1534,10921224649951651635236),(1535,563003285439946777),(1536,7859141737248514539653),(1537,9482775003198496850098),(1538,767599902602380218662916603942),(1539,99135754459968184181399577),(1540,114860497212360430753185852),(1541,15385147558010427047996),(1542,1157562001888608368),(1543,828761849185280148),(1544,1391682107537244198),(1545,11363577184513824161817),(1546,3481929),(1547,140200014946457),(1548,1481731012152557588),(1549,900799097895395409),(1550,1878051627853185044),(1551,1121499673590669476),(1552,139103388934308),(1553,1531332180906229780),(1554,12544803873803939233812),(1555,1720444882952634419),(1556,2793753),(1557,12544222866021097775172),(1558,1134975282328608853),(1559,1878051627853299732),(1560,138546787393561),(1561,26297162157928486757777430),(1562,140203706245310),(1563,139646432944181),(1564,15168282788),(1565,1153061709319880894),(1566,12618144956902162473030),(1567,819708464737198134),(1568,945879281988109298831693619220),(1569,1396146124611698710),(1570,117112081981461),(1571,122060220833942),(1572,1148555359906676919),(1573,124259109470341),(1574,1540278906014556182),(1575,824258249557745797),(1576,120960574455941),(1577,117111948648584),(1578,120960574963913),(1579,1126024165952250003),(1580,139654688317566),(1581,139654687866932),(1582,15790975927630359339028),(1583,12080390196),(1584,122055791108238),(1585,4686035991410395086877),(1586,936859236566245509),(1587,117112082899092),(1588,16711606425),(1589,16711606369),(1590,7674534665130284777605),(1591,118211795779732),(1592,1121500773102272665),(1593,1040455769877504071),(1594,14362091606),(1595,563017029335293981),(1596,16711491737),(1597,37783433282889047305846804),(1598,4612235505416387600413),(1599,89464347903039054343880729),(1600,89464679944432381115809817),(1601,12544348967910376710169),(1602,9445872477612233072813),(1603,37783433251362199170162708),(1604,38388006841633956014825492),(1605,936845491261546632),(1606,14093884496544566927454),(1607,12544348966810663755796),(1608,314470926191642825358326612016),(1609,1153054010859307215),(1610,13577312605488242360361),(1611,136905372737720),(1612,15503769766),(1613,12581147876616525348872),(1614,1013428127752904902),(1615,123709756727494),(1616,3468402264857574031380),(1617,8523395679379461947524),(1618,2576145825548512402429170057527334),(1619,1153061709319774398),(1620,272378244514514778272773226518),(1621,140752589611216),(1622,896317493198864519),(1623,633901470742785174533928779980),(1624,1144046262788087982),(1625,1148555359436914863),(1626,886468435123296017398301794342),(1627,279807698323500495343442247728),(1628,257522661479593917990119702536),(1629,130857387352239),(1630,1441214007326769193),(1631,279807698323500495343442067494),(1632,15200626083974682902576),(1633,101166278189191),(1634,828761849185116293),(1635,13208422760010325221446),(1636,14020088513048594579485),(1637,1153060607928934601),(1638,37783433354946641343717405),(1639,140752589553759),(1640,140752588628049),(1641,1139534415078768788),(1642,1153054010859249871),(1643,846779546632364201),(1644,101165338640517),(1645,55617081744409742328004743),(1646,108211478896886720403791879),(1647,124257968619629),(1648,1153060609606951100),(1649,12544902944752088555602),(1650,127008760733831),(1651,104463672131679),(1652,959382182505652377),(1653,1153061708313157822),(1654,1022420481855627428),(1655,1062952878501961897),(1656,99136086640974748669059080),(1657,1022418282630906004),(1658,968391031027835033),(1659,130303671771268),(1660,139104396001444),(1661,8523224525002509566087),(1662,9372026932528314458153),(1663,2109625640725028683870277619466262),(1664,108202919607636519171989542),(1665,824258249356419222),(1666,626473526762809314453939830934),(1667,1040445876621869191),(1668,1148541614467727510),(1669,257517220870620737397615394824),(1670,63477898356985088577031112086896042078),(1671,111225861386506744800010288),(1672,131951059410985),(1673,1017928977191755954),(1674,999900284628361366),(1675,99135754595085519187116040),(1676,314470925933311840535187865622),(1677,38388006850642804537008153),(1678,314470019275912684102266372134),(1679,132506319429833),(1680,140752589652063),(1681,12544348966810663952413),(1682,15973802182),(1683,959382179284066437),(1684,101167351931028),(1685,1720444885033402430),(1686,93701196901639459355156502),(1687,4686035998005652791334),(1688,16711606441),(1689,9445881505701738938530),(1690,1148557009912447198),(1691,4685909891719534927894),(1692,1396163717401862163),(1693,9408956492909435797708),(1694,999903580948406407),(1695,7268746828455278141572),(1696,108202698242201285109932073),(1697,17614218290707897049534109230584750124),(1698,7674777890300112208007),(1699,13577312602188096593959),(1700,1062973768954380456),(1701,990909030104211589),(1702,11437229051169969717255),(1703,1144034165945630846),(1704,1062973769558425768),(1705,208924121587772),(1706,61147003104704681136571173945312116802),(1707,118211393142934),(1708,1711436584052031547),(1709,1711436586065559597),(1710,1148557009375576286),(1711,1153061709319749815),(1712,886458763716739087169086742566),(1713,208915598639163),(1714,13208337187768711176199),(1715,15680241429891399876656),(1716,1135029716073300092),(1717,2287666511357552230422),(1718,210015244607582),(1719,1071983720075550921),(1720,99135754491495030974652441),(1721,4685743240939995267094),(1722,108312969494662),(1723,10920940888539839766533),(1724,945862056898437423727169757278),(1725,968378385771675814),(1726,118207567093831),(1727,1720444884026376251),(1728,9335174030110164943016),(1729,65894390187793823386845316),(1730,15053047628335000698926),(1731,1819512527466668073),(1732,1085494518957400239),(1733,1148548762098712766),(1734,1531274456948449348),(1735,1860056473280430142),(1736,89464348038150891455676424),(1737,1139548711078707404),(1738,122060220457095),(1739,886432171444096440866301599782),(1740,122060220211335),(1741,1153060609002537147),(1742,12101951378659562012680),(1743,127008694263955),(1744,2941239),(1745,1878047779361161236),(1746,1535794549719973938),(1747,1004420927826411592),(1748,1720506457818644542),(1749,8338883196601329025156),(1750,1144052860663341242),(1751,1148557009912316094),(1752,9408965499558397796542),(1753,8523395679381877997718),(1754,959366236432547868),(1755,1720444884026613847),(1756,140204712927415),(1757,968391031363379333),(1758,8523413684433464918150),(1759,114362699792517),(1760,959382182505652371),(1761,1080995317645164735),(1762,77380661434356521609445582),(1763,999917328266616967),(1764,127006882062505),(1765,1720444885033402462),(1766,17114800369),(1767,1144046262788169902),(1768,1396185707164639254),(1769,1396172513025081391),(1770,11437445226701466550279),(1771,13208377720165357969481),(1772,1117012568382750917),(1773,140202431144134),(1774,517288685845201991186849101755144972238886),(1775,1121527164602957950),(1776,1148554810150936802),(1777,1711436586065690677),(1778,1076486768202145926),(1779,557137400726875964603970633879),(1780,1157563659545428159),(1781,140752589545673),(1782,8302021206160155213958),(1783,1724945734069534770),(1784,139104932864184),(1785,140204444491960),(1786,8154397711225463095432),(1787,905324692319182981),(1788,1139534415078654100),(1789,1544804498559189054),(1790,15089819494550180372486),(1791,15385147560759206117436),(1792,123709488251033),(1793,25692699239116721896177684),(1794,132504910069924),(1795,1724948484660625468),(1796,38388006895683748747452445),(1797,131404995559591),(1798,1153060609606779053),(1799,63778253305456582278062212),(1800,69521167673658758919274630),(1801,8486470663288422318214),(1802,4605276765716465124106420426129301742576713772),(1803,101165338525831),(1804,101165338599559),(1805,981897982155882520),(1806,14093884491596093440062),(1807,968375085223182471),(1808,101165338624135),(1809,882806694182461588),(1810,8486263457566811160592),(1811,13614192579538177277990),(1812,132506319233197),(1813,1121527164602957921),(1814,314470925933343368481962795070),(1815,15839584420),(1816,140204444623032),(1817,15839584452),(1818,15503753325),(1819,118211795796118),(1820,120960574890132),(1821,127006882062471),(1822,139104932995256),(1823,69520245219352135872135336),(1824,136905171460193),(1825,272378244514564324466885181462),(1826,12654934865557425012774),(1827,120960709206212),(1828,9445881505702812721327),(1829,15200585535083281694728),(1830,8191210153823593218183),(1831,314470925933311842184455307286),(1832,1153054010859307209),(1833,12617964804669589348377),(1834,137454457340082),(1835,1387141674270367764),(1836,6789163011584847675537),(1837,11437553330685045284889),(1838,9445881505701604638870),(1839,8191336258459235664014),(1840,120960574963845),(1841,1013429776953188487),(1842,77380587633858430155210914),(1843,4686036006802551136309),(1844,837771247731761301),(1845,7268863942938726662278),(1846,855784545857093785),(1847,12655038445049581330454),(1848,999917328065290393),(1849,9482747966750479745108),(1850,186922681524277),(1851,9445818456959444811977),(1852,9335137992517187502225),(1853,1071983720075485385),(1854,846776247090618516),(1855,9445881521099398504670),(1856,15385147558008279416877),(1857,140202162692249),(1858,123709958094929),(1859,131957436235919),(1860,1153061709319905500),(1861,262463237744553761983627837444),(1862,17614096554156082120619024945135108102),(1863,140203907621072),(1864,936859236700323973),(1865,9445746397715132563606),(1866,11363577188362316300317),(1867,16711606453),(1868,9408852905718818726041),(1869,6789217063577542893701),(1870,1040449724913057928),(1871,32038674249289998237212676),(1872,36875853429412795251048468),(1873,9187325324955051303045),(1874,999917328870719671),(1875,118211594543254),(1876,8892344050210917433480),(1877,108202698242201285311119367),(1878,1720444885033271351),(1879,139104396042404),(1880,122060220833927),(1881,17114800353),(1882,2109586025132282222282367259844616),(1883,950360688592978068),(1884,140754199945369),(1885,15385134050509878386741),(1886,1062973769558466741),(1887,16712081633),(1888,11363757329598631878676),(1889,828755250437603463),(1890,77380661420845722727334094),(1891,2150158272886700134584118252052486),(1892,139103388999853),(1893,14093884498192760496183),(1894,1013427027905642644),(1895,1950128461331185702),(1896,1616862088905768998),(1897,120410818699412),(1898,118211795820692),(1899,1040442027995627655),(1900,138003609215111),(1901,1013428127148482695),(1902,628946084029563755577671598248),(1903,828755250437587079),(1904,120960574455955),(1905,84122706968597),(1906,15237573608719084118071),(1907,9224385467731911786650),(1908,130857387614409),(1909,15503753380),(1910,123709823779023),(1911,1400689311288770622),(1912,1153061706366836926),(1913,1400689311288770615),(1914,1067469673342738564),(1915,117111948648646),(1916,15237506058024618049574),(1917,1085498366040055973),(1918,14094316844858177626215),(1919,13577312605488242302993),(1920,1135039063399170237),(1921,14093884498193632993367),(1922,12544348973408069525524),(1923,170855674948147609082993459206),(1924,14093884489945752133694),(1925,1076477972109123718),(1926,8523413693230765883526),(1927,2576145827361938038853907807453232),(1928,111225344864159682557190192),(1929,1008926177124515936),(1930,262470492037476332790507159556),(1931,99135754568063921825587268),(1932,1072180899670766655730818007062),(1933,122060220588179),(1934,1153060609002700976),(1935,828759099802173573),(1936,1153060607593390259),(1937,116551789518869),(1938,562997787881807901),(1939,14161494171),(1940,999917329071923353),(1941,549710364806472495737670254724),(1942,8264952076524132671509),(1943,129755526832261),(1944,37726427255218218923819748748294928732881879736326),(1945,12685050031),(1946,1040455773166313607),(1947,119687567288493311217205314),(1948,13503521126143398363185),(1949,75262642858011976906588310),(1950,77078245444448234050519202),(1951,1387155418031472669),(1952,2150158272886700121074969509773318),(1953,990909029500002437),(1954,8296352310013454361379438493581316),(1955,11437373172956055117849),(1956,1711436585125765173),(1957,130857387704455),(1958,1441220607819104301),(1959,7932928714643804045465),(1960,11437445230550093045801),(1961,14093884498193834369086),(1962,10330559516384411435016),(1963,1950072384023330824),(1964,20771479616327491572077834781940203566),(1965,108202919607636519171989555),(1966,100617462030357),(1967,99135754595085519656919108),(1968,11400556238304780255240),(1969,1337602078235050020),(1970,257509664014233394802250252296),(1971,130857387212871),(1972,616566079173800146065191190732),(1973,37480722203628425146023980),(1974,12617996332616565317651),(1975,8191336262859966857351),(1976,8191336257911895941255),(1977,959367885968556179),(1978,123709488275609),(1979,122060220833975),(1980,1139534415213011077),(1981,101167351931016),(1982,905324692453531801),(1983,1819524075560099884),(1984,7748766872050630666602952947974206),(1985,122060220711095),(1986,824251651682672703),(1987,76169189653278907144962212),(1988,2150190453584401461496005454520324),(1989,1072180899449401205105204060198),(1990,122060220711065),(1991,89464347903039054343864345),(1992,25691666153874806527926278),(1993,124825428261900238379884582),(1994,18777597050402363529304283675741339692),(1995,945894393560867997995703517246),(1996,15385147574503235821645),(1997,13208620918393929523270),(1998,3456759799952514314039322334880308443763326980),(1999,13208422760010325221414),(2000,1040455772025577607),(2001,1022569908321486752808014635049),(2002,119989097627488584571437060),(2003,14610298722576773791788),(2004,130868507639794965915516969),(2005,119989023840511190087385094),(2006,13577312602189103489072),(2007,1000371008844328908165869068332),(2008,115465033918169381509677135),(2009,1720444884832075831),(2010,56831393532348856878730946588411346964),(2011,8458775002182810373307018299220034),(2012,14905446623357811671084),(2013,2150158273491421285300415744196626),(2014,462801633109047799366691617327194348625926),(2015,14093884496544566591535),(2016,1387137825308483604),(2017,89464532510089730620424200),(2018,83568588398613),(2019,3456788386828252150479121295447848218536230916),(2020,1008859098793811989),(2021,3763581683684949934084),(2022,140203907670214),(2023,9408965499558397722774),(2024,1148550411634622630),(2025,99135754523020228232028167),(2026,108202919607636518030991401),(2027,12214607926),(2028,9335119953376042066052),(2029,13577312604388730732585),(2030,14905446627756328017964),(2031,981897982156128310),(2032,20937491106743615037808528242502025245),(2033,1135026966690889852),(2034,1008889885857849365),(2035,132506319167657),(2036,1080925488924762133),(2037,567642165837492077691192826380495274262534),(2038,132504305901737),(2039,1143983580289343509),(2040,9445881505702410117273),(2041,1148522920823586978),(2042,6715425574331791884309),(2043,1711436585126035509),(2044,114859316620739711664037924),(2045,7379458821942680289296),(2046,12617964804669790674951),(2047,101167217795220),(2048,77380661434346623252996258),(2049,5192928284427612446226565804794004),(2050,8855513642150263242902),(2051,8855247886883912065045),(2052,819701865049923605),(2053,819754093932625941),(2054,653666494705045974824297480196),(2055,103366375415977),(2056,127006747828393),(2057,1085469776657326242),(2058,3791545925750963321334511633167865868978372614),(2059,119860593524764),(2060,684615869078872088),(2061,462835196014521889811231013078949565710342),(2062,7464639821762656251287563359453208),(2063,111225344837137533896097839),(2064,619027450555899340452879679642),(2065,626454788412605287701530558614),(2066,6752283043033477562521),(2067,63477898215838766420811390550945636414),(2068,42040709774929214065692443350622552200),(2069,8523224517304988532871),(2070,12214255641),(2071,285857938287773657948969905083253330908931347651772444),(2072,61148727136756579308624271258189135938),(2073,828746454143139861),(2074,9335137992517187502287),(2075,111225861386506744799559727),(2076,56494725384528362084999568864028565510),(2077,60452526669359389095264328),(2078,6789226077373598998676),(2079,136351724003460),(2080,76775645023140105271230630),(2081,15348159483824466067464),(2082,136349643087893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599273,get4 s2599273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112553caa71075 0x32c2823c5eb0fde 0x2d1c53083310546 0x34a2492c20d124a) (w 0x25fa530cbdd01f2 0x3d7453050498376 0x3d7622d87da94c3 0x2722814c3012051)) (q (w 0x52c08e811715be 0xde46434adf85ba 0x81474d4c878d86 0xb7481f89cd16e6) (w 0x136c6438a37129a 0x341457a90209d37 0x49c0f080e70736 0x3a6c81189cd17e2))) (q (q (w 0x2b7c4a682dd09e6 0x136c4888c87146e 0x3772093ca611706 0x2bdc2c38b01112a) (w 0x15b46478ca1102e 0x136c1b28b73146e 0x83450d900f129a 0xe9419581f3040a)) (q (w 0x2aac48882dd025e 0xb7453081271472 0x3d0427e41278d76 0x8160d9890883c3) (w 0x2a62195c1b31225 0x22ac4bf4a998e52 0x22ae26d81bb190e 0x22ac4c68df32091)))) (q (q (q (w 0x49c4c48a6111f2 0x22ae0f18c20824f 0x49c19e83351311 0xcd60a489c8824f) (w 0x196c3014a618286 0x12f426488da95bf 0x2e0e7228e5295eb 0x277c4768df714c1)) (q (w 0x24440d988ec97e3 0x236c5b98ae89bbb 0x207c2d4859f016e 0x253473c873909a2) (w 0xc426480ae903f 0xaf410480d30196 0xc65b98385016e 0x2ba64ef8bf1177d))) (q (q (w 0x40d25f8c5a911b5 0x336c4e44e458b52 0x5d408b811d0602 0x336e0c68dec8603) (w 0x272466d81cb11b5 0xafc180808f010a 0x28dc39c894d16e6 0x1b3c31a88da8397)) (q (w 0x39140e586f90dfa 0x2ba20e5ca370e72 0x207c0e5430182ca 0x6cc48841cb946e) (w 0x2ba605a8df4903f 0x291a6f6c5b111b5 0x231a73cc58f1cde 0xaf411f4e9b8572))))) (q (q (q (q (w 0xaf60f388c710fa 0x2ab43c18b9d1f69 0x244243ec7d10fae 0x164c7de500f8ada) (w 0x23c13a8248a047 0x3b7c16f89c90712 0x40d609681e7060e 0x272450d80852055)) (q (w 0x40d407c811d1526 0x1b6c09681e70602 0x1b943128ceea06b 0x244457b8379112a) (w 0x136c81a8e7d19c6 0x2722677d00f1bba 0x39f676f8175011e 0x14e47a084590841))) (q (q (w 0x1a64362895d0906 0xde41f486e10dca 0x40ac50d83e90a2e 0x294c5808c15112a) (w 0x2bdc2b68c87010a 0x24444e48817103a 0x39f407c811d19c6 0x4f44768301025a)) (q (w 0x33bc09781390276 0x79c4d1800309b6 0x33be0dd89108a73 0x392a29cc1270a72) (w 0x286a725c48107ca 0xaf401881f31c9e 0xc044a68b73118e 0x39f4530808f036e)))) (q (q (q (w 0x28c4185812d1222 0xc1c35585330063 0x331a15ec55303ce 0x228c7cb4cc78c8a) (w 0x20a45ce8a3110aa 0x298441d83e90396 0x2148158a1b0602 0x154c15e811d1392)) (q (w 0x4b451b81e709b6 0x33e401841cb8726 0x286a018c1e719e6 0x294c81583011076) (w 0x13ec4e48817010a 0x72c01880f9023a 0x4b451b81e709b6 0x236c2bf8f208063))) (q (q (w 0xc1c80185a70b3a 0x39220e5c72d03ce 0x81c4a2823f2052 0x2b2c37a8b730c72) (w 0xaf639686cd03ce 0x277c25a83fd0871 0x15dc2bf8a9311b6 0x40ac50d82bd0aa6)) (q (w 0x3e408e89c9010a 0x268c0188a390396 0x4b451b81e7129a 0x33bc50740319bba) (w 0x2722018c0310397 0x4b473e811d1d86 0xc066108264857b 0xf8215ec12f0579)))))) (q (q (q (q (q (w 0xaf4476494588d2 0x268c29c80310272 0x33b41804031824e 0x9241498b7319ae) (w 0x79c04d8127848a 0xc06800830a857b 0x36a29cc1431091 0x33743aa40db8ac2)) (q (w 0x1902610ca3f0882 0x179c2f28cd788d6 0xc067ff83009c93 0x180a76fc7ed10f1) (w 0x2abc12f4f218c86 0x2236446825e955f 0x49e0f38afd024d 0xfda57ec08f2075))) (q (q (w 0x1f4418c405180a2 0x20ec5ae8a62a003 0x1cc32687a2a007 0x29e40b68ffd0e12) (w 0x208440b878514a6 0x3d5c41647858272 0xc7434e87849eaf 0x4e41c981310632)) (q (w 0x3bd2098c8210fb2 0x1e162f385e50082 0xc7a018c6bb0061 0x1c2277ac3f50402) (w 0x2bea814c3190d3a 0x2c046104afb8e52 0x189c7ac4c2194a6 0x40ae0df8b329eb3)))) (q (q (q (w 0x40d645381b71199 0xc601886bb1311 0x25fa81dc1b311f1 0x12645c8503f837e) (w 0x1843bc5049892e 0x136c09884fc8ef3 0x19f423d8676a097 0x17ac0a0824288f7)) (q (w 0x1744343868b098e 0x1a2e27984130ba6 0x412a826c3431bb9 0x165480187db08b6) (w 0x6cc2e9872d1472 0x283c51b813909b6 0x28c429885870aa6 0xc640f9869d0d16))) (q (q (w 0x4e410f887d063a 0x161c2a98a0f11da 0x3d9c50d468b83ce 0x2afc82647db8c86) (w 0x2db27b3c21f0062 0x40ec46a504b87c2 0xc410f8abf2077 0x228c38740319ece)) (q (w 0x145c4148b9d10aa 0x1c3e1f785950c9e 0xefa7b3c1171391 0x49c67c808f010a) (w 0x17aa67cc1e7025a 0x236a826c631079e 0x992827c59d0b4e 0x16e46f6505185be))))) (q (q (q (q (w 0x33e61a08cf89bdb 0x2fd61328bf515bd 0x1f6442a8f5b0631 0x3d6e41d882d1052) (w 0xb941058f1f1391 0x52c8128b47058a 0x40e2105c20d129a 0x16545568b9d1ffa)) (q (w 0xc644dd87d10fae 0x2f0278fc2d30726 0x16541f28ead16ba 0x3c7e26d8f1e96bb) (w 0x2112144c3950511 0xab481b50258286 0x2b741f88516a06f 0xb5481b889b0ff6))) (q (q (w 0x1b40b643f185e6 0x293c5548f46a06f 0x28d447589a10726 0x10ec2448410a0a7) (w 0xfbc7215055886e 0x3d646f14e438b2a 0xe541c7859514b6 0x20ec801890d104a)) (q (w 0x21f47a350578d86 0x244243ec3930272 0xc482cc6c318fa 0x3a1c5bc505b946e) (w 0x39b40d7832d041a 0x1ccc1d285ab0296 0x39b632f840a96f3 0x41760d78e870e4d)))) (q (q (q (w 0x23b4807d00f17c9 0x416c51c8b7920bf 0x417a5bcc031146e 0xc451b8b790676) (w 0x203441d87e296f3 0x16542c98811173a 0x26ec3e887d70786 0xb4c26d83191e3e)) (q (w 0x3faa78fc3930d86 0x417e3e88feb95ca 0xc641788d631f39 0x1f643e68a5b1d02) (w 0xb4c1b9882d104a 0x1fb43e682689ac7 0x2eec2ac8f4084d3 0x9a441088972072))) (q (q (w 0x3c7c09e813b16ba 0xb4c1b984db0726 0x3e7655088709e3f 0xbcc2ee8cdd1bf9) (w 0x3e6442a8b9d0fba 0x164c5728fb71022 0x1f443ea87d70b2a 0x1b0c1c983191376)) (q (w 0x2046169837309b6 0x294c3c18af71f69 0x244266ec7c30f96 0x268c1698fb58bfa) (w 0xc451b8b791f6f 0x40e663c88f096f3 0x189427e8bdf1bc5 0x2f7e2f385e50782))))))) (q (q (q (q (q (q (w 0x94584877f02d9 0x2e9c0795061805e 0x390c22090611e8a 0x2f7c2ef899b0c8a) (w 0xbe435082d703ae 0x33742b4855905e6 0x3ce46b8ff517ca 0xb4c721c5fd1229)) (q (w 0x25ac44f4f45934e 0x75c2ef8bde92d7 0x337482b82f91336 0x1b0c001837309b6) (w 0x410a82bcbe50ab2 0x3d043a5826300e6 0xfa44868595106a 0x2f942ac86c306e6))) (q (q (w 0x120457b81e084c7 0x75c17c87c30f96 0x98c4cd85df17be 0x156482b8133026e) (w 0x3c7c46b8ff517ca 0xdcc175821f09b6 0x78636180030062 0xbac26d881101e5)) (q (w 0x3ce361800306e6 0x9a46fe88091025 0xb4c1c9861d027a 0xbac26d81011fea) (w 0x98e361800306e6 0x225c45287e717b1 0x4ec179826915ca 0xdcc1698393027a)))) (q (q (q (w 0x98c64388fb0d86 0x31e482981e101e6 0xc41b9821f09b6 0xc46988f450006) (w 0x3ce5bc873b0e62 0x25741c586992005 0x20a40f988550662 0x191426d883b1c9e)) (q (w 0x34c443e89a483c3 0x28ec63c88ef0212 0x2de439880f31396 0x26f482a40f38062) (w 0x24740a781e907ae 0x2442131c09b0676 0x52429c4269821e 0x5240a1883c8a73))) (q (q (w 0xc6c23e80509023 0x14626d851b148e 0xfa44ef83d7126d 0x146c1f18fcd1436) (w 0x4445308d63011e 0x52c4d1874d0202 0xdcc4e384db025e 0x21f65ff88ed0ac2)) (q (w 0x26c3ff8d1713bd 0xf041248dff00ce 0x286c1628fed03c6 0x253419d89c51322) (w 0xdcc476887d1f6e 0x1d0c507873f17fe 0x1cfe0798031146e 0x163c5dd8b9b148d))))) (q (q (q (q (w 0xb4c02847438ac2 0x21f665683ba80a3 0x2ed449bcaeb1e7d 0x34c439f49bd85a6) (w 0x26645868030938b 0x8724e5c9c501e6 0x924122821d8526 0x2c3613c864095d7)) (q (w 0x17c25bccc790e7d 0x128c220831b0c4e 0x3fac6fe87d110de 0xb4c2b0821f07ea) (w 0x3fda2f8c0310202 0x1f4452d8dff1106 0x1d34088810100a2 0x16242c6856106e6))) (q (q (w 0x417c18d4051948e 0x326402881f31ffa 0x16342c485f111ca 0x358c28d8a4707c6) (w 0x1d3447581010222 0x235c47882d30e5e 0x87c26d874316f2 0x271400183730e7e)) (q (w 0xc44e58bff0ac2 0x7044544051825e 0x1d3407c83471cb2 0xdcc26d8fd7137a) (w 0x23322f8c5610062 0x17c446b8743937a 0x27144e58bff00a2 0x14639f803109b6)))) (q (q (q (w 0xf0412480671971 0x17c61628fed03c6 0x27144d289bd1225 0x136c01880f31422) (w 0x2c747fb405180a2 0x2b72079c56d1e7e 0x286a39fc5690ab2 0x28ac31549c59b92)) (q (w 0x12b43898a3c9397 0x5d454d8ffa8e27 0xfde32583f69457 0xfa451e8699090d) (w 0x19142c78487921a 0x21544518d0c9537 0x286a5bcc829173a 0xb9415c8b471002))) (q (q (w 0x21404a89c9118e 0x16ac7f8480180ce 0x283c028833b168f 0x2f66476905b1472) (w 0xb4c49bc9371a45 0x32e625d88da97bf 0x2f644d18bdf1221 0x2f660188a3709b6)) (q (w 0x268c68bc9bd1221 0x2eec53d8eca9ac7 0x2f666778bd89b93 0x28da1d0c3a10665) (w 0x2f660188bd9201e 0x236a72cc4c70bb1 0x52c4d14f1f8b3a 0x3ede5ef88cc9e8b)))))) (q (q (q (q (q (w 0x31c27e6cae51e7d 0x1ad45ec4feb874a 0x17f4466405180a2 0x2da660c8b6897b3) (w 0x1a640f98f8514c5 0x2c0453c895d0bf2 0x200260cc64507d2 0x28e40a5817d19b2)) (q (w 0x200639c8a310e5a 0x2de61f48b790a2d 0x28e45bc89251435 0x20040e549259462) (w 0x109a400c9df11da 0x1f6460a8a5d004a 0x208440e836f06ce 0xb4c57784fd1c06))) (q (q (w 0x164c364890c96f3 0x4f409d8b791e82 0xfa4322870f1eb6 0x1d525bcc39309b6) (w 0x294c2208d391ffa 0x1f0c1e383c314b2 0x24441b88f3f1c06 0x271c26d85950b26)) (q (w 0x277c134839305a6 0x29e43cf828c9f0b 0xf1c3e1874914b2 0xe4c1698aef05ea) (w 0xf840068e7c9fdb 0x75c2f38b8d0f0a 0x26ec09e813b1fda 0x2de450d85df1f0a)))) (q (q (q (w 0x87c26d84f304d2 0xe4c39c8a31138e 0x39f64ef803100a2 0x2b947c2cf3f1221) (w 0x4bc7f8c3190fa2 0xc416983931cfa 0x14440089a30396 0x345c5074e7d91da)) (q (w 0x39f451c872d1ff7 0xc426d88011346 0x3f343e8480180a2 0xb4c1c98ff09cfb) (w 0x143c09782631346 0x2ab480d4263977e 0x98c0184fcd95ca 0x179c2ef8aea84c7))) (q (q (w 0x29840a483d703d2 0x2aaa7f8c09b0296 0x18ec0f185e50d5e 0x1e62801c94d1322) (w 0x7742aa81870f0e 0x4ec3b5836f06ce 0xbcc17a84fb0002 0xb4c5728aad1f9a)) (q (w 0x358a3c3c4db137a 0x1cb45078ff12006 0xc402882631472 0x98e476880109b6) (w 0x34a3afc75f0759 0x193480e48018172 0x2d9445087a310e6 0x1d2c3c98393158a))))) (q (q (q (q (w 0x1f4444e828c9ac7 0x22844398d469fe3 0xe4c5d6828d0f46 0x19f2146c7490f3e) (w 0x3054439842b201a 0x117c22b828d0faa 0xb4c48f844109ee 0x1d1c3b18dfd155a)) (q (w 0x2e841464d478222 0x136c6a384a107ca 0x26ec09d813d043e 0x3fc401881110726) (w 0x1d246b1879f0d92 0xc4169821f0222 0x38b44dd813b027a 0x13ea5d0c4db0726))) (q (q (w 0x34e47fe8f410ab6 0x2964529848115ee 0x3cfc70187c30f96 0xe4c488810f06e2) (w 0x1cb439c8a391462 0x271c02884db141e 0x23b41318ae705a6 0x7726a3c9df0062)) (q (w 0x358e17982f506de 0x351a7f8c5551f75 0x98c57384db1a2e 0xf226a3c03111da) (w 0x13f427d851b005e 0x2ab45ce8f3f05ea 0xc643e887d715ca 0x380a1e4c2d309b6)))) (q (q (q (w 0x403616990039482 0xeb433e836f1ed5 0x127426688c70572 0x21bc80683c10876) (w 0x4f409d8fcd0fce 0x16542c982690792 0x271c02886db09b6 0x26c209803105a6)) (q (w 0x1f6a7b5ca0f0726 0x2f0470e870d03e6 0x1f44412889d175a 0x4f409d82691f9a) (w 0x28c41c98f6b1376 0x283c39687391472 0xb4c4e3805109b6 0x104c018826315ce))) (q (q (w 0x2b9c68b88ed1a8e 0x136c018826311da 0x30f42af847e84c7 0x2ab45ce88a509ee) (w 0x136c3e887d70fb2 0x1f6e4948a4688ff 0x1dfc412804b02d9 0xf8c4e2404b826e)) (q (w 0x13ea494c51b1076 0x98a4e2c4fd1eba 0x3c1c6094263903e 0x3d72609c10905e6) (w 0x203c7d74c3d8366 0x345e7ae85730c96 0x345c325836f1881 0x228c27e845b1eba)))))))) (q (q (q (q (q (q (q (w 0x20945ce81b3155a 0x136c5238ca119ba 0x15fc46d4c418212 0x15dc46d4cdd8aee) (w 0x277c66585d31bd6 0x8041fa8c329a2f 0xe341c88e8a9a8f 0x3c1e20586089d17)) (q (w 0x332e5078ccb13bd 0x2e86018810f1741 0x37ae6f5859f11b5 0x192c78487d30519) (w 0x87c2aa894f0946 0x128e3aa83930062 0xc2784c38d1fb9 0xe4c1e44f5d84d2))) (q (q (w 0x11f47f043c98b26 0x2bdc28d853709f6 0x3cfc3e187cb14a6 0x271c26d8f6b9222) (w 0x3d141e48f4505a6 0x286a7d7c9c70db6 0x1fd451889c103c2 0x13f427d83c10aa6)) (q (w 0x24a44128aad1a2a 0x7862c384db1472 0x2a4c46d865f1435 0x39942a985770afe) (w 0x26441478bef04a6 0x2efc4ef81e10d9a 0x2b9c4d18587129a 0x78602888ed04c6)))) (q (q (q (w 0x78416983c91ed5 0xc426d8f5d1f5e 0x14447689c70db6 0x131c6c941e1941e) (w 0x3552494ce450a66 0x1ff443684210786 0x286a4c8cc190c8a 0x24a451889911382)) (q (w 0x271c36d85d5093a 0x12640d749919472 0x12ec58a868d0736 0x306450d4b158c5e) (w 0x205c58a8a311382 0x15dc2bf84fb11b6 0x164c68a89910aa6 0x253426d8a390b2a))) (q (q (w 0x2d1c5df89df0b0e 0x4bc4d18ae704d2 0x345c50749918a2a 0x30663668e0c9383) (w 0x154c2ca8a391cba 0x2bdc29b84fb1e82 0x1d443ce8d630f96 0x3d7480189c1078e)) (q (w 0x2644169813d0276 0x136c2c381e1025e 0x25344e38031043e 0x283c02888ed04c6) (w 0x14de7a288ec83c3 0x154c1e087f51249 0x2ab41348ca109fa 0x3df44ef8a47104a))))) (q (q (q (q (w 0x268c50784db1b72 0x14de476853715ce 0x2ab42a9826909f5 0x145c11d88250dea) (w 0x82c50d83e90be2 0x3df44ef89250c5e 0x4bc4a684db1b72 0x23b44d18ae70a6e)) (q (w 0x1f347c2420b941e 0x4bc29bca47105a 0xb4c29b45f185a6 0x1a5c36890128a6f) (w 0x253431789290a66 0x27046658dea8d2f 0x380a492ca0f13be 0xdc42f389298782))) (q (q (w 0x3fb448885df03ae 0x28c47ae8b791436 0x271c10f84db0d2e 0x249409d813d05a6) (w 0x7841058a0f0a6e 0x14de02882630062 0x2444087893f1e7d 0xa0c72e493f8aa6)) (q (w 0x1b342d58acb0dea 0x17c449f85371472 0x136c0f0820b05a6 0x144131894d0062) (w 0x2c220f0ccef141e 0x82e5728aad202a 0x293a0f0c81f03c1 0x1f6c1d5882d0f9a)))) (q (q (q (w 0x98e09c82d3148e 0xc229bcd3103c1 0x78402887371f92 0x3d045df89d68be3) (w 0x4ec48383711c06 0x17c41e4812f027a 0x26d426d88e3068e 0xc416985930b2a)) (q (w 0x284c36d85371332 0x78402887370e52 0x42409c83c88be3 0xc429b89990be2) (w 0x1ca450989b50db6 0x17c60f080510e6e 0x2e84819809b13ad 0x98c4718347136a))) (q (q (w 0x3d024c8c1e10062 0x2b144eb83e50d92 0x294c53c8bbf1782 0xdc479f8e030f86) (w 0x4ec1a38991120e 0x26ec471812f027a 0x266416982630726 0x283450985f10a6e)) (q (w 0x1cdc01884db136a 0x1440f087350e52 0x26460dd89148be3 0x1440f0858f0e52) (w 0x26f448a49c18be2 0x2e8639a890e95cf 0x243a29bc53711f5 0x6ec29b4ccb8376)))))) (q (q (q (q (q (w 0x1f646e845378be2 0x14dc4e08a47105a 0x2e840284d178062 0x2e860f085f10376) (w 0xa343e8891f08fd 0x136c2568a9b1c96 0x1d8c03e8dfd05a6 0x4f421e813b0e8e)) (q (w 0x17c44e081c11a2e 0x44410f85370726 0x4bc07c8a2b0062 0x2e840e081e1068e) (w 0x29723b1cd170be2 0xdbc1b380250fb2 0x13f47018b691042 0x17c454d8fed05a6))) (q (q (w 0x1d8c4e0813b1742 0x10f429b8d17027a 0x9626d821f0062 0xa342518c2f0fa1) (w 0x12b454d8025078e 0x27042f8821f09b6 0x345c09d813d087a 0x1d8c5d080310a6e)) (q (w 0xa366588e40804b 0xd1c5df80251201 0x6ec68b812f03c2 0x2cec2f840258be2) (w 0x188c1224025804a 0x2bbc41081d70fb2 0x22746d444a389fa 0x188e21e8fcd1c82)))) (q (q (q (w 0x136c29b802515cd 0x78402887290062 0x962f881bf0be2 0x1464cd8923140d) (w 0x13f2243c645090d 0x20945568e75187a 0x14de26d883b1526 0x380c75083c71f95)) (q (w 0x78401286b48be3 0x1b3c1c386f8804b 0x101c658801704ba 0x8d464c86031e1a) (w 0x38cc2f3863b0c72 0x13f427d83c10aa6 0x177c35b84db0a1e 0x248e57c89148ec7))) (q (q (w 0xf824e0c1d71849 0x3bac5c68f0d0016 0x3f1a515c1d703e6 0x4f46a34a5d83b6) (w 0x2e866f8896496d3 0x1b245298fbb1709 0xbcc70185f10f86 0x3fc427e4c2589b6)) (q (w 0x294c57b8b8509f6 0x30f626d87c30f96 0x205c3ec834f14b9 0xbd40ed8fcb1042) (w 0xb4c41087cd05e6 0x7e41f58c32869f 0x7cc1f18c329a2f 0x41226a3c6030c02))))) (q (q (q (q (w 0x2d1464c4d938cc6 0x19a414f82a3054a 0x13e02783f6968b 0x13ea1fbc07919e1) (w 0x2fba557c4db155e 0x1c863668721092e 0x36f25a2cd931689 0xa7c64c4cf19e16)) (q (w 0x37ae7ab8a469b53 0x8bc1f181f31931 0x1f2452987ab0a2e 0xec47a0422f8f86) (w 0x391614f83309c1b 0x34ca725c37b1159 0x2fbc1d38b731582 0x24be49784f69583))) (q (q (w 0x2fbe2138a551781 0x2f3e09e81f9179d 0x179a699c2171391 0x2722785c5e31fb2) (w 0x7bc2f34f45810e 0x17c3024f5787ae 0x3dae14c8cba9ebb 0x13ec4108f19102d)) (q (w 0x3c762658f1c9e33 0x6c00880171061 0x3a4e2d48e929f0b 0x2e2a7d7c60b1435) (w 0x22ac11d4b8b879e 0xb04645423b8d4e 0x3d160488f449917 0x17da73dc6591cf5)))) (q (q (q (w 0x37b46af4fc787ea 0x37b60d989009abf 0x2f467448bd119b9 0x3a266a482730bc9) (w 0x9d424b81cd0595 0x1a9c2ef8ce10cd6 0x1a3414c8bd11d12 0x18bc5078f1d0996)) (q (w 0x2f460768cef13be 0x3b45e887390395 0xb5c16a8a2e97a3 0xe7c7f94fc98d42) (w 0x3f2e1f48aba873f 0x30541d682251275 0x209441487ed155a 0xf9459f8b85105a))) (q (q (w 0xe4c27a894f08fe 0x4ec7e58c251bfa 0x163c1698bcf1cf2 0x7cc303422589b6) (w 0x1c341f18b3f0c86 0x294c53c8b85184e 0x163c41088170fb2 0x3624132447f8726)) (q (w 0x72249dc6a70da2 0x1a9c2f185e50a7a 0x726317873519c2 0xbe2612c0ed0395) (w 0x13ec41087cd16b2 0x2444087837116b3 0x338456d86a70aa6 0x3f6639c862f09b6))))))) (q (q (q (q (q (q (w 0x28ba7eecfc11159 0x38bc50d860f07d2 0x75c0ec81db1602 0xb5c16a8311102e) (w 0x24fc37684fb0d42 0x271c51284db0aa6 0xc467ec87390c5e 0x1b441c3827b0bc9)) (q (w 0x18bc1888a670d4e 0x24440878fd90e72 0x3b44b78c251312 0x294c024431197a2) (w 0x2ca2376cdfd0f5e 0x199c61d4a2f825e 0x33414b82cc97a3 0xe6c43f429781aa))) (q (q (w 0x309619f8f7a90ff 0xeb261dc33f1a51 0x2ca44574fd98fce 0x256473c81c1025e) (w 0x1cdc0df8a129fc3 0x136c5734ff18e52 0x3fc44788c69134e 0x1ad439b87291426)) (q (w 0xea612b83a895cf 0x39d27f8c1bf12c9 0x206e26d83b31036 0x190c3228e4111c9) (w 0x3fce6348b3a9ceb 0x1ae09b806b1bd5 0x146429a876b1049 0xb5c0998ca11882)))) (q (q (q (w 0x3c2c2ef8a068a6b 0xf0422d801f205e 0x2bdc27d84fd142e 0x145c1ca8fdd0f96) (w 0x1f9c412889d075a 0x136c4da8a090416 0x241a105c2b50db6 0xe54456476b86e2)) (q (w 0x3292620c3ad1f82 0x329630681fd07ea 0x1d4428c8f7f1bf5 0x40408884db1f22) (w 0x37ee2c78109087a 0x2eb2801cc6917b9 0x19340fa870d0fa6 0x31a47f0500d8f6e))) (q (q (w 0x38727f0c95f11a6 0xbc2807cf510fa6 0x2b946bf8a5d94ba 0x2d1472047018e02) (w 0x22742e28c2e9aff 0x18343228e1d1922 0x31ac47d45c5856a 0x253c27d4c2f8376)) (q (w 0x7d41a7864b090a 0x35b4386836f06ce 0x1f4444e83ad175a 0x403c09d8fcd0fce) (w 0xb4c1c98e79179e 0x136c66582b5185e 0x6ec47b881b0b1e 0x30be0dd8900929f))))) (q (q (q (q (w 0x285c1e0801f1e15 0x136c29a4a1789fa 0x6cc10545358db6 0x238c03585350ed6) (w 0x259450489b518d2 0xd3c2ef8a1680d7 0x2f3c807813b140e 0x266416983931376)) (q (w 0x26d44b284db00d6 0x11644a3406b9412 0x14d664a86770417 0x6cc3f38aad1389) (w 0x1b6c26d876b075a 0x285e15a8a09136a 0x2ab43e6804b1fb9 0xeac0d989c51042))) (q (q (w 0x31a44718a17072a 0x28244da86db09b6 0xdc41a789c48097 0x1f9c3e883ad1ea2) (w 0xf2409d813d1f9a 0x12c4cc82d30726 0xad403585950b26 0x28344b289b51412)) (q (w 0x1cdc36d84db129e 0x1edc3268dfa8097 0x10f408081110ea2 0x1d44806836f0212) (w 0x42421e81010222 0x2f3c47d406b8b1e 0x37bc6b6434f8b1e 0xd3c035861b0c32)))) (q (q (q (w 0x163c08784db05da 0x1c3470e804e80d7 0x294c53c8b85148e 0x136c03583ad0fca) (w 0x42421e81010222 0x13e80182b50b1e 0x43c027839311f5 0x3e47f48fe12006)) (q (w 0x3c2a027c04b0212 0x177c3008091085e 0x4bc5038b4502ee 0x1bfc28789bb201e) (w 0x26641c98965141a 0x30c059406b98d2 0x1f543d582910456 0x1da432681f5175a))) (q (q (w 0xad43a8874b0f6e 0xf8c6de40b38726 0x7e45038c330bbe 0x25940238b69027a) (w 0xbbc05940c39332 0x296453c87008167 0x2cc1d687e50fce 0x1ac2ca80c30ea2)) (q (w 0x31a44cc82d30726 0x3cb44eb8a09056a 0x10f40278a0d12ca 0x3e408481110202) (w 0x2b9c35a87370096 0x1712025c31109b6 0x22c2027c9750726 0x40fa035c12f1652)))))) (q (q (q (q (q (w 0x4bc6bf40b38e6e 0x31a459c8e790187 0x26344bf850f0d76 0x3094027429191aa) (w 0x26040e088b1012e 0x136c05988d50522 0x25fc2c7898712f6 0x13e394898d0e6e)) (q (w 0x1ae73c81c100d5 0x1ac059cb390d75 0x13c07c81bf11aa 0x263439b897f12f6) (w 0x12c4ab86b50e52 0x1f347e0404b8622 0x1ae0dd88f6809f 0x3f0479f83c71f91))) (q (q (w 0x20a43e68b0910aa 0xa461b8882d104a 0xe1a176c72117a1 0x6cc47b434f86aa) (w 0x12047e08adc8e03 0x3f0429a47698f9a 0x208440e87cd10e6 0x84c1d04535856a)) (q (w 0x253e1f08f0a9163 0x2ad479f49758016 0x253a50bc2d30726 0x14d44e24ae7801a) (w 0xeb25e7c5950b26 0x208429a87ed0e0a 0x187c50a4bd1856a 0x187e30b86190956)))) (q (q (q (w 0x342c09b81331c19 0x1b6c26d807b0a6e 0x9ec2f4413387d2 0x14de1698f3e84f7) (w 0x291c79882d31f21 0xfac5568a5309ee 0x97c4468841107e 0x163c084843d09b6)) (q (w 0x223638088d284bf 0x15547e98f171d8d 0x2fda6f7c4f50abe 0x3d047dd8bf780de) (w 0x13dc2e3858d0b12 0x2ab45b088431bde 0x136c437887110ee 0x37ee08084ad0c22))) (q (q (w 0x1cdc78bc9911425 0x332c5064f318e52 0x3e4635a87371997 0x21b41c783950ed1) (w 0x1da67888c9110f2 0xad430888e71cea 0x39d62c784ad037e 0x163c15a86110ed1)) (q (w 0x3dfc3af4769895a 0x29e46b6475f928e 0x1844788876910da 0x152c3b4c58f056a) (w 0x206c557855f0aaa 0x1d7e3ee875e9fa7 0x1f2419887ab17f9 0x99c0ec8fc10736))))) (q (q (q (q (w 0x266c19f814b0ebe 0x1edc1128fd3127a 0x185c326864b0fba 0x157c2aa8e750ed2) (w 0x206c2568a9b155e 0x136c15a86110db6 0xf0c6db8adc844b 0x2c2453c84811f82)) (q (w 0x21b41c783950f9a 0x19ec648887910de 0xbe23b4c2b50c22 0x107c2f381d7045e) (w 0x36da117c5df0782 0x13f45848535113a 0x1b6c3b484a1045e 0xbe2117c4db0c22))) (q (q (w 0x18940eb86771f3a 0x13f41e08e330bce 0x8bc2ca85930a6a 0x184436d890706e2) (w 0x177c50489b5056a 0x8b2117c4db044a 0x20943d78aad1382 0x251c1f84769905a)) (q (w 0x21cc2b583c71f82 0x1fac53a84fd15ca 0xdc41d68bd10fce 0x145c2c98705120e) (w 0x180c1f181f30ed2 0x8bc321864b0c02 0xad430886db0bbe 0x3cc41128a09136a)))) (q (q (q (w 0x21e2117c4db0e6e 0xad433d875f009e 0x9941718c70809f 0x3b7c1d643f18736) (w 0x99c4a38f7f0cee 0xdc43ee8d1507e2 0x271419f814b0ad6 0x4cc29a88e314ea)) (q (w 0x161c2ca85931332 0x281c322848716f2 0x26d449c8a09045e 0x1cdc36d84db044a) (w 0x4ce15a86111e62 0x201c3fe81d90dd9 0x37bc32589470882 0x325433e855f0aaa))) (q (q (w 0x1b6c26d8dfb04be 0x42421e82b50c22 0x2b542554225895a 0x18442c782251ada) (w 0x192c6604225856a 0x3262117c4a10902 0x32541f1841d116a 0x1ebc5ad88730a2e)) (q (w 0x36dc452889f1142 0x108212fc2b50c22 0x89448343f1894e 0x3cc47c88133021e) (w 0x2592099c6b50e6e 0x1ad439b822580d6 0x1d6c4bf41338266 0x12c0998c5f0aab))))))))) (q (q (q (q (q (q (q (q (w 0x198465d404b8622 0x157e0258cee8267 0x3122325c6471f29 0x1bb61d2814b200a) (w 0x157c507872d1249 0xbc2382c04b1472 0x2ad417c475f83b2 0x373c77686688ed3)) (q (w 0x206e30086050426 0x22d60258a411311 0x2d624e0c04b1bb9 0x5da520c5530dde) (w 0x2abe04883d71636 0x10b400d859f0ba1 0x2abc78589c9079e 0x52c40d840307f6))) (q (q (w 0x285c4d1481b8bbe 0x24944888a411036 0xad426d88b51382 0x33bc5078a310dfe) (w 0xc444c4896f0e0a 0x206e02589df0bbe 0x285e36d84db179d 0x145c6db83ef0a69)) (q (w 0x183440b8a5314f2 0x2cb46db4a418c8a 0x203c42e85730c5a 0x15ce1ca8f7f0eda) (w 0x19c3b681f70461 0xf8c316843510ba 0x2d6c43985170cee 0x227c450849d0f5e)))) (q (q (q (w 0x15cc70e8c91114a 0x13f427d83c108b6 0xdbc1b38a171482 0xad436d84db06e2) (w 0x145a1b3c6450c1a 0xdbe5298a79205e 0xdbc3f287c31881 0x290427e84fb08b6)) (q (w 0x1b6c26d8a17194a 0xdbe322860d056a 0x1c3c3b481db174d 0x10d404b88c68ae7) (w 0x32541f1849d036e 0x1f2452988730a2e 0x15cc1ca8fdd0f86 0x13ec1e0845b0ab6))) (q (q (w 0x136c6528a4109fa 0xad44e38a250db6 0x15ce322860d13be 0x116c2a98e85009d) (w 0x164c29a84fd09f6 0xdbc2b985870b2a 0x183432289c106ce 0x33bc507881b1436)) (q (w 0x271c51286db09b6 0x1c144ef898912de 0x9a4188804b1462 0x3c7a1b3c04b1312) (w 0x18e473287230e42 0x253456586f51e66 0x29921b7c72d0d9a 0x236c35985a70cbe))))) (q (q (q (q (w 0x24fc2bb857f05a2 0x157c507872d06de 0x1b3426d89890bbe 0x397229ac04b1472) (w 0xb4c49f86f50c76 0x4bc2c38db91346 0x2444148883b147a 0xfa46778a0f0e5a)) (q (w 0x28e436685351436 0x18444a689c7144a 0x26244b783111462 0xa4602584db06ce) (w 0x3d607a854d09e1 0x29e45728c2705e5 0x14d61d687e50fce 0x6aa2a6c04b1221))) (q (q (w 0x236c35985a901ea 0x24fc2bb857f05a2 0x157e26d850f09e6 0xb8c5cb80f506c5) (w 0x145c20a8fda8ae7 0x1f0c3e48a5310e6 0x22c41688f3f1c06 0x189431d857304ca)) (q (w 0x136c28784f30df6 0x2c22382c5df0c22 0x8c423a87a70782 0x3ac0bb8067018e) (w 0x236c27886390992 0x69c2d4859f0182 0x3d40f982170356 0x177c27986b30666)))) (q (q (q (w 0x18ec13d40c78296 0xb8c70183870782 0x1c1479980c705a2 0x18444a6850f0abe) (w 0x52c1c584db0bbe 0x15340d988ed0a6a 0x33bc5078a31056a 0x25bc1b38291116a)) (q (w 0x31e02583111312 0x4fc3d7806f0461 0x69e53a8ca11042 0x69c2ad856b0fb9) (w 0x1d4c3f18ea105ae 0x7cc1338f7f0f6a 0x1b44458833304ca 0x52c06386ab0d82))) (q (q (w 0x14d41c5838f072a 0x136c4a689c7144a 0xc342f68611045e 0xad42a681b311da) (w 0xc445188291116a 0x12c1b3898912de 0x1da431d89be818f 0x3f620d3c38b0736)) (q (w 0x3cfc7508ae50e06 0x1e94326876e84f7 0x99c1188f7f0ff6 0x3d0413281f300de) (w 0xb5c16a88b10666 0x3d413d8b1105a2 0x69c0d781ab0162 0xf041e187dd0bba)))))) (q (q (q (q (q (w 0x164c5e8814b09fa 0x6cc47680c70b0e 0x1b6c28784f30a9a 0x8bc4a689c7144a) (w 0x17b451882b50c22 0xa4445a84db0bbe 0xc444c4896f06ce 0x2ad417940b18096)) (q (w 0x359a063c2d30726 0xeb40ec87eb128e 0x3f020d3c2b50ed2 0x69c7bf81d91ec2) (w 0xf0c3ee804f083e 0x121c2c98bd109fa 0x268c0588a1b0c8a 0xa4411788b5018e))) (q (q (w 0x271c51286db09b6 0xd9c30882b51312 0xc440258a3112de 0x12c4c48269009f) (w 0x69e04089c88163 0x3c1a13dc13d1a2d 0x2ee05f80bb054a 0x14e2148c2dd189d)) (q (w 0x1ccc53443118296 0x11d619d8f7c86cf 0x394229ac347177d 0x1ce478e45398e76) (w 0x157e1da89d08a9b 0x652089c43d0225 0xb6c07141958762 0x17760098cda81c7)))) (q (q (q (w 0xfda15ec3410579 0x3ffc5c943418c22 0x18ee2b687de87ef 0x3eea381c5a51259) (w 0x4c05e47058766 0x1d4e32f8d92817b 0x3bd23b4c6151eb1 0x185c325476f827a)) (q (w 0x2ee14e80ba8c97 0x24323efc6ab1af1 0x182c243480f8c16 0x12ae25587c0890f) (w 0x38a3e0c3b1123d 0xdfc5d540e389c6 0x2f622580bc9037 0x22d650981bf11e1))) (q (q (w 0x243654f875b098a 0x12a48fc07b136d 0x6fc503490d921a 0x26de2d58ac0925b) (w 0x12a4dfcdf11665 0x3af467049c19d2e 0x1d6c4cc49d18c5e 0xf3c4a94a179fae)) (q (w 0x39ec7198e2f0d9e 0x1cd471e862f13a2 0x1d6c59949d18bbe 0x285c09c8e791483) (w 0x14e62c3853894d3 0x4bc72089d11689 0x1d6c26288e31cf2 0x17124e8c6ff0a1e))))) (q (q (q (q (w 0x2fca2e2c4db0b1e 0x387468e88a50d42 0x2cac4604aaf8c8a 0x39e40e08345025e) (w 0x238a55aca0711ca 0x2ad426288eb0b8a 0x274407686b50e6e 0x27045348a170726)) (q (w 0x38f24e8c04b121a 0x29a44e888dd068a 0x2ad6025890d1382 0x27045348eb911b9) (w 0x29a64e8804b121a 0x4bc37f850f1afd 0x2b0639b89d71cf2 0x275c56085c513b1))) (q (q (w 0x2ad44ee8a690e6e 0x270450b839313a2 0x37c47f845c5921a 0x1d6c4b249c18672) (w 0x27044ac81391cf2 0x274663489589383 0x7040978b2b115d 0x3ae439b89651cf2)) (q (w 0x2704469834513a2 0x243402585c512be 0x72417e8e2e8b8b 0x104c2798e3d0c5e) (w 0x27060df8998915f 0x1cdc5cf49d19d2e 0x28524e8d02d13a2 0x13f41f187051932)))) (q (q (q (w 0xc7469c8e5303e6 0x164c5568a5914a6 0x1a946f5877f0efa 0x27441c98139123e) (w 0x2422352c4db00f6 0xbac05949d18376 0x1d478a40b38d4a 0x3c3a55ac4a714d3)) (q (w 0x2ff2560c58f0a96 0x190c45286030f5e 0x1b2412f81d7158a 0x136c1e08e0d0bce) (w 0xad4308822f0bbe 0xe4c4dd813b027a 0xeb40cf850084bf 0x229444e87ed155a))) (q (q (w 0x156c5344acb8e1a 0xf8c27c8bef0ad6 0x97c56586430c02 0xe4c4dd813d0276) (w 0xad4308822f0bbe 0x34e40248e0c84bf 0x21b43ec87af14a6 0x3832024c4db10f2)) (q (w 0x29645298d391ffa 0x3f6c20f82330f4a 0x179c31281d70092 0x184426d83c10bc6) (w 0x82c33d4049856a 0x140440e88730cee 0x82e1d68375033e 0x82e1058da30fcd))))))) (q (q (q (q (q (q (w 0x107e3ec8bcd0639 0xd0421386e9117d 0xa4c14d841f100e 0x102c10c8489092a) (w 0x180c1f181f300c6 0x12410586430c02 0x2824483825f0b26 0x184415a822f1582)) (q (w 0x143c36d85df1996 0xc3421e841309b6 0x2cc07686ff0726 0x3f2c50c441f8d4a) (w 0x3f2c4e844f9941a 0x82c25585008dd3 0x2c047068aad10da 0x17e42c9813b10a2))) (q (q (w 0x1dbc71686451a32 0x281c255c1fb07d2 0x1844117861f0dd2 0x3b420f84f9056a) (w 0x1a9421e84db0db6 0x214220fc0b30726 0x299c2fb8553183a 0x183c35385db0782)) (q (w 0x17942f581fb07d2 0x7241a282fd11ca 0x13cc4578e3d0c5e 0x1cdc05986a50826) (w 0x97c46644f9883e 0x97e26288e7087a 0x1ebc11880d100ed 0xd0406888a68dd3)))) (q (q (q (w 0x122405f86e9100e 0x102c11b82190886 0x180c30081f300c6 0x124466820b0c86) (w 0xad4117825f0b26 0x3b2447388eb0c22 0x1b6c2ef86b7098a 0x10f420984db0a1e)) (q (w 0x2cc1c9830d0d4a 0x12627c841f0e6e 0x184415a822f0955 0x136c47388eb11ca) (w 0x12475c8393087a 0x107c2de873709f2 0x12635286db0166 0x2ce308860f1431))) (q (q (w 0x256419c8df10449 0x38f44b6420b8092 0x89626d858f090e 0x234c1a28e3d1afd) (w 0x259473c81bf025e 0xc3402486ff0a1e 0x124380420b8416 0x234c1a28ba0846f)) (q (w 0x82c2de8237846e 0xd14469420b8092 0x82c4b38225037e 0x171402482370092) (w 0x269a024c04b121a 0x22d2105c33d153e 0x89610586b70e52 0x2be411bcc69134d))))) (q (q (q (q (w 0x1243ad820b044a 0x23543a188e28417 0x82c26d902b044b 0x97e3ad8049068e) (w 0x37c450989bd1245 0x82c12f8af9131a 0x40b446b420b89b6 0xd061a3833d04bf)) (q (w 0x107e1a08df12055 0x107e20f8c791675 0x37c420f8d311331 0x204a1a0c0490682) (w 0xf243ec861b0c32 0x136c16982631e8e 0x39e418680030726 0x4e473c85550272))) (q (q (w 0x239220fc6db04c7 0x188c5c78b850bde 0x943c387d1104a 0xe4c10f84db11ce) (w 0x163c169830d0006 0x12ae73c813b027a 0x4bc25585351201 0x238a255ce790376)) (q (w 0x12ac1a384f98eb6 0x82c1a0841f0d76 0x31e446a44ab8092 0x82c1a0841f0956) (w 0x6d4491441f8092 0x2bec1a18df11426 0x23c2255c049083e 0x25544f184ab057a)))) (q (q (q (w 0x12ae024841f15f6 0x4e473c8343137d 0x26404d90348a6b 0x2bf22aac343024e) (w 0x155446e8127025a 0xd0425585350686 0x235a096c049083e 0x40b21a0c347067a)) (q (w 0x1b6c13186bb067a 0x107e71e8cca84c7 0x1aea061c0c3148d 0x892255c2630682) (w 0x12ac13184db068e 0x3baa112c0490416 0x11fe26d847f1846 0xf1c3a387991ac5))) (q (q (w 0x28547128c3d0946 0x4ec7f681d708fe 0xb4c3ed81c1027a 0xe4c21e821f09b6) (w 0x2d6c061447f8b1e 0x3904321870d113e 0x143c2c7847f1302 0x19b41c9830d0dfe)) (q (w 0xf8401b84a28187 0x13cc7758b8d0782 0x164c706447f8bbe 0x120469c8ffd1782) (w 0x105c3e18a5914a6 0x11fc0eb8aef05ea 0x28244bf8a0705a6 0x89420f860b0186)))))) (q (q (q (q (q (w 0xe4c131841309b6 0x124096820b0956 0x163c44e8d6c8187 0x18644c18a091d76) (w 0x136c06180250c36 0x30e024820b0956 0x72471983651251 0xbd2112c4f30c5e)) (q (w 0x1f643e68bad1456 0x177c11287631042 0x293446a88e505a6 0x1bfc26d850f09e6) (w 0x154c53a42258e6e 0x1f2c1e08af70fea 0x7241b282f31c06 0x13cc46a88eb05a6))) (q (q (w 0x894305841309b6 0x1cdc52688e7004a 0x82c13184ab0186 0x2a34024812d0826) (w 0x3acc47840258092 0x7cc5a286028093 0x1bfc6e88bad025e 0x2aa47a840c38bbe)) (q (w 0x7261b880c6825b 0x82e47681bf141d 0xcca112c0251bb9 0x167c5f842638d56) (w 0x11fe01281ca883f 0x128e2ef88ab10fd 0x15fc20f8b1511b5 0x28c429987390aee)))) (q (q (q (w 0x8ec2518a1b0c16 0x52c23f847513be 0x784112894d0676 0x8ee0128a25009e) (w 0x268c4c484db1ff5 0x1a5a23ac0250476 0xab412844a38e72 0x3a8406386cb0562)) (q (w 0x216c1db891106e2 0x87c51285ed0c26 0x104c51c8a3105a6 0xe4c1e489ba8957) (w 0x29c474d80c68793 0x3874488858706e2 0x286c5b48fcd113a 0xe4c0f084130956))) (q (q (w 0x128c51883c90276 0x13c26d82d3127e 0x262423a85bd1472 0x268c36d8a25138e) (w 0x2b72255c0250476 0xab436486cb0902 0x17c43e183c30562 0xdc479f8e03018e)) (q (w 0x4f44ef860b1222 0x28e41e4813b0956 0x28940f089c70db6 0x24fc2518a310b7a) (w 0x262411d89a305a6 0x94027847509b6 0xb4c23a893f06de 0x262426d823b1346))))) (q (q (q (q (w 0x94677404f804a 0x9943538ec88477 0xa645b98d9b19c2 0x132c2a6862f0d1a) (w 0x1ce40278025129a 0x45c69942ad88fe 0x2dcc1fb832f139a 0x28f40978a1b1a06)) (q (w 0xcdc16e894d0a32 0xc0c0f58d0486df 0x2dca1e4c2dd19c2 0xa4448e83c91a06) (w 0x253439c8225066e 0x11fc01289a3009e 0x33644e78f668793 0x11d619b814b1a52))) (q (q (w 0x89401289a3009e 0x45c10b83bc8903 0x1f7c1fb832f0d66 0x228c14885df123a) (w 0xdbc2438b9d1436 0x28c416e894d09b6 0x89419b8a390792 0x12044ef804f1346)) (q (w 0xe6c726436f804a 0x273408b89c903d6 0x34545b98303060a 0xcdc1b785870296) (w 0x25344d182dd044a 0x26ea1b7c025009e 0x23b451c81390726 0x20aa1e4c02506de)))) (q (q (q (w 0xb34538825d052a 0x34c6fa80cd04ee 0x45c08e89c9016a 0x9de04b8b29099a) (w 0x9dc14ac1b7118d 0x26ec240c12f04ef 0x2442251c9110726 0x298413b44818902)) (q (w 0x244450d85df1eae 0x21cc81885d084ef 0x3c643ea85530ad6 0x7ec322860d063a) (w 0x16542c9848104ee 0x271c26d84a30b0e 0x24444b78a310726 0x89415e82ad08fe))) (q (q (w 0xdbc027894d0db6 0x50213bc0251472 0x79c8088127171a 0x196c5b941418bbe) (w 0xf84263853d0d1a 0x177c71785e303de 0x205a156c62f0e72 0x383215ec8211f16)) (q (w 0x4ec27e84fb0ab6 0x1dbc387831f057a 0x286c1f4860f03f6 0x33e4156896f1222) (w 0x253451284db09e6 0x28e41b78393009e 0x89423f827713be 0x17da112c0251462)))))))) (q (q (q (q (q (q (w 0x106411842ad9b42 0x1f045ad83131782 0x229444e889f0f5e 0x136c70686c9158a) (w 0xe4c4dd813d0276 0x106603a81828627 0x1ed4240c4a70e96 0x24440cf83751c2a)) (q (w 0x1c341a686c90c9a 0x1fb453c83ad158a 0xc4c27e8821102e 0x136c4dd813b027a) (w 0x8bc1c989c7144a 0x8944ef8611056a 0x9451c836f04ee 0x30541f884408627))) (q (q (w 0x13f403a881d0eaa 0x4f428a8e0d1a16 0xd3630884db0276 0x13ec4e2819f0759) (w 0x1f4452c8aad0fca 0x1066253841887e3 0xdd43da84810ff5 0x1fb41d68911033e)) (q (w 0x7d470684fd1042 0xc6418e82d903f2 0x164c1a683f11a72 0x289426d86db0626) (w 0x11fc2de8393138e 0x184415a822f06de 0x28e413b89df044a 0xd3418f419f804a)))) (q (q (q (w 0xfa424381fb0b26 0x271c51284db033e 0xad4117836f0726 0x9dc4ef82250c22) (w 0x109a0cfc0251472 0xc4e3088421156a 0xf2434581310a01 0xdc0938a9d11da)) (q (w 0x40445c683c107c2 0x79c3058a1b0bbe 0x8940cf896f03c2 0x289426d84f30db6) (w 0xdbc1c9804f138e 0x9413b89df1472 0x23b2098c47f0b7a 0x1834116419f837e))) (q (q (w 0x1cb44a689b6844b 0x4c411d8a0f04ef 0x286a012c025009e 0x13e209860b0282) (w 0x4c60128bc31fc9 0x4e45c186a11865 0x100c10a8c988283 0x4c4262804a8477)) (q (w 0x4c682280248097 0x5da025c04b0395 0x197c6f0434d8116 0x3834189436f8bbe) (w 0x7ec3078cfe86eb 0x136c81189ba8793 0x12a1f8c30d0006 0xc440bc447f8eb6))))) (q (q (q (q (w 0x128e1a28df28903 0x324a255c10f1211 0x14ce2bf8cdd083e 0x17642e984c7083d) (w 0x11fc09845338a66 0x1f6442a8d608a6b 0x12a29ec82d1052 0x12a299c47f0a66)) (q (w 0x121a13bc47f04ee 0x2dcc50d8d150b0e 0x52c607830510fe 0x15564a6833705ba) (w 0xdd22adc6c91f79 0x156c38585930a2a 0x2ab45b08ffd07e2 0x1f9c3f48a5314f2))) (q (q (w 0x268c1c981990fca 0x244407f83758aaa 0x2c413b8a39045e 0x14cc51882b50c22) (w 0x9407c84db124a 0x271c512804b0b7a 0x9de29a847f12de 0xfc601282691311)) (q (w 0x862299c8730fa9 0xfec24d8607017e 0x177400d84b50ea6 0x107c594853b1392) (w 0x177c7ab8b8b14c2 0x3e7c53140bf88ea 0x191430681fb0a77 0x2c0453c80bf1436)))) (q (q (q (w 0x268c1c981990fca 0x25bc15a80f908ea 0x18441178374817f 0x3e426d80bf13be) (w 0x1cb451c89c7144a 0x1ce4518896f056a 0x14d4058804b04ee 0x9423f891101fe)) (q (w 0x2c61fa8acc8097 0x12c63c8bdd0049 0xf5c04483b8817f 0x49e7118979024e) (w 0x2fe0258a8d017d 0x2a74822427787e2 0x12c10f802506eb 0x4c21f8c277017e))) (q (q (w 0xfc40934131817e 0x12c4a6802501f2 0x49e13b80bf13be 0x9a605f82690049) (w 0x26240258cf90261 0x13a098c0bf04d2 0x4c4518827706ea 0x87c01284f3024e)) (q (w 0x2fc512804b03c2 0x10b423083e0804b 0x7547e889548097 0x441df404f83a2) (w 0x374205fc0170036 0xfc71c4127825e 0x1ad42f18f0b0dde 0x3672098c3d31692)))))) (q (q (w 0x6fc52041e187c6 0x9de25e85d084d3 0x238a134c269103d 0xfc63ad83759676) (w 0x1432134c26911da 0xf7c6258475807e 0x14d61b888fa88ff 0x15560e981d1065d)) (w 0x6ba2adc1b31205 0x17762d485c58172 0x10ea2f7c5df1691 0x5f18982)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,1153060609606950973),(3,8523413693780588937384),(4,51509329287318229683920247373133037572),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(18,16979255381),(22,462799306899207946952516221462738133770261),(24,6235476935654773530676),(36,1121520012474957848),(37,954878033323925636),(39,132506654630014),(40,76473745605086036437499958),(53,11275083816),(59,900803498021822473),(84,7674768869353539567749),(88,255041944849045820856086970372),(89,1080990361453142057),(93,8523413693230765957263),(94,122059683471495),(95,124809201172684),(97,6288141258174606001915840535388213),(99,4685743240939995267092),(104,7674764365755724210318),(109,38388006895679902000422967),(111,1270064574820999191),(112,12544200348019135275027),(113,15827698258648691277843),(118,16980582641),(121,4612172453919945277469),(122,117661972979867),(125,940944446718709459338985570348),(137,15717068780756244143063044),(147,1396198906136027189),(148,116560313385109),(149,116560313360519),(150,11400551742402673942569),(152,76473745587104629921317032),(153,140203236188335),(160,257522661221316976361771155481),(181,122060220809351),(193,257519336601526065335468851208),(194,138003139313814),(196,155039394127890),(202,2804229396311381688324),(204,1441185968840482837),(207,16644243553),(211,9150274191577006022788),(226,3456759799952514301659015063176339587286056964),(227,1040449724912705683),(228,4685720721842011086868),(229,2031840),(230,1153054010859307153),(238,1315075283132653572),(239,1747425245675167748),(240,12101960436988187844616),(248,810742502202318980),(257,10847144907794660253702),(258,15435874329),(261,16644833432),(268,819750800968704134),(269,1035923583082487942),(270,1035927981732978822),(274,89464680079540369936924708),(279,38387564205347329960124464),(283,1144051204818452534),(285,127007083323527),(294,1017926229218066568),(296,1769972931565568044),(300,314474552969101674194794111049),(303,12215058486),(305,1130507972356915350),(306,102266259734690),(308,2072728),(310,11363685274753373192237),(312,128452353101016640017170444),(315,1013431976714690705),(317,26297162171439285639913479),(324,14094753694022032130095),(326,76775977105068577468563553),(327,1148557009174143198),(328,100617461899397),(330,16644177949),(331,72543223797123918272233608),(336,8191282194922742087814),(342,11474343244840013709350),(349,123616797346970017514979344),(350,103064763508823717417771046),(372,837769598330101906),(374,77380661434356521609183406),(384,633902378470167534939766292628),(392,84122774044726),(393,3657476037802967013552518815928230494878187526),(399,2109625640725028670359478737354774),(405,16912449561),(410,1116976830362042500),(416,1121498023382663192),(422,689133216293068933),(423,105016045502636),(424,936844941103079560),(425,130870721258093759498174490),(431,100067639189659),(432,1396185707164614678),(435,1148550411231879313),(438,1711436584052023325),(439,140204444541135),(442,15033630744),(445,11363433064927097757716),(461,105015642783906),(462,1148522920622260386),(463,140200551743650),(464,824256600089084054),(468,1144019320927797421),(471,80273342496835),(475,26374619235),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(484,255041945254959779763485745174),(485,1459212463857246212),(496,954875284611965060),(504,139104932266008),(507,828762948898046100),(517,963883583378350214),(518,1035941177416278150),(519,1035945575462789254),(520,1035945575865442438),(524,18777455038867376406279992088407121925),(527,136354543165644),(542,548888),(543,1040449724912943272),(544,15053020595190753755202),(546,923326993851793540),(548,932334193106534532),(550,1121523314164293729),(551,986377388634980484),(552,119860593524899),(570,990909029164556421),(573,13577312604388730724400),(575,124259579633797),(576,828746454008889398),(578,1842030525603495980),(579,38387564200847579160395849),(581,140752589652175),(583,999914030134444182),(593,1148554809278111897),(597,1035883995092918293),(601,1085485721992159433),(610,16711590041),(617,8855455092055700259016),(632,981902380739747986),(636,1139547605123727384),(655,1139528917520589001),(656,1121523314164293758),(658,828761849185075333),(663,77077802650529023699435670),(665,3023159),(666,100059652210741),(667,1387155418165714973),(668,1121528813467541599),(669,7748766872050630666602952947908646),(670,103669226418631032005124134),(677,136904700715105),(678,1139543211977023664),(680,8486502191235465855176),(682,101167352012950),(685,14227767321),(687,32039670540121858879045636),(696,2150173130585465956269840052797468),(697,619038331847659695132846284983),(709,119688342092277903713206338),(715,311992929976338370547801489474),(716,990910129817165977),(736,38388006895665056579993638),(738,999912929481638033),(750,1013423728363749521),(759,127007888842916),(760,1013422629590696072),(765,120960709206217),(766,562996686222671901),(782,38388006967746290856157237),(783,69517404073944176476626992),(784,76170591758968490735272132),(789,1639371844329504812),(790,1639378441399271468),(797,4612068857384486019092),(800,1135039063399170220),(805,279808000370424893023302664236),(809,13503521126143398363182),(810,13503584177088541343790),(818,1144046262788341966),(819,1080995317645164718),(820,1144046262788145326),(821,1144045712428351662),(823,14020088513050473570349),(825,38388006882169101574660118),(839,38388006882169101574660121),(842,9445881516150924902576),(876,1144052860663316666),(886,77078245453459833969107097),(897,8523409190179820552345),(898,262470492369558262365773406226),(905,279805582297442758076450619465),(912,1153061709319626942),(927,2535563671855448907461402672087084),(930,995412079304810661),(931,1751936540138848260),(932,1769950938648330244),(933,1787965337157812228),(934,4612100396326377136148),(935,124824616366432827151122451),(936,1823994134176776196),(937,1076487318427582614),(938,1842008532686258180),(939,7748447747163028619411),(940,15385147558008749203476),(941,16980582625),(942,11400650838089163833364),(943,11363464594523139973161),(944,4686035998007800537158),(947,3318029),(948,309519165997544756919495245870),(949,123151745261621),(950,1751958533056086060),(951,31435871731117794429165575),(953,12618036865012607426579),(954,3318037),(956,122059146608775),(957,3514653),(961,3514649),(962,1017930077441392789),(964,3219739),(965,3318043),(966,3350811),(967,9371635122109512581172),(970,3318049),(971,3350817),(973,3252517),(976,1711436586065731629),(977,252559716987521837668862312452),(980,3449129),(981,3481897),(982,10957834394281592782856),(983,3547433),(984,124826092160020613624643610),(985,126035017979635242799349786),(986,1783483730447679532),(987,1819512527668027438),(988,120960709206164),(989,126941712344346214680379418),(990,14352044320389790793794),(991,14499618272979467206722),(994,1396198901304148006),(995,13154230309),(998,3547445),(999,16912982191),(1001,3137847),(1004,3547447),(1006,14942340130748496445506),(1008,886458763938104537795170590758),(1009,26643054691),(1014,3547457),(1015,138554573168781),(1017,3252549),(1019,33853944681730844303654916),(1021,2576128491667288936085707345477676),(1024,936862533758886024),(1025,1481734860644696132),(1026,2941257),(1028,27381252195),(1029,815235655193903188),(1030,14610298737421724516418),(1031,38387896287281850478157897),(1032,1143998428126150782),(1033,1945622115810689074),(1034,80273342496875),(1036,76775645023140106882039943),(1037,1878069769794920477),(1039,2031641),(1041,113260906021007),(1043,140203706269883),(1047,756685010740740136),(1048,900800198816596040),(1049,954843394345042004),(1050,119688268305299409180672066),(1051,1387177408666705956),(1052,1134987379439861884),(1053,12618036865013211799574),(1054,1143994578694602878),(1057,3514721),(1058,1080944183911415920),(1059,963850593599782998),(1060,819735405523927094),(1061,1035908187637710950),(1062,684627416702812184),(1063,2941225),(1065,3449191),(1066,3481959),(1067,14698602646),(1076,1008886589873487968),(1081,3481969),(1082,810728206269186100),(1085,1860053722890649650),(1086,60150848751903525773131908),(1088,4169450589554852831249),(1089,309519165997544756919897989124),(1090,968375087236669593),(1091,114855812059160868717305916),(1092,76472860084835697019748486),(1094,11275534376),(1095,16911933493),(1100,8744680027829260558468),(1101,51177427936563469212387987540404125700),(1109,139103388934313),(1110,51177427936563469212387987541813526534),(1112,1040432131183337622),(1115,1085491219550249096),(1121,981897982155816976),(1127,1153060607123661005),(1132,314474552710761668426156384304),(1133,136354073264332),(1140,4686035996358532849689),(1145,905316444102901908),(1146,114362699284613),(1151,1085491218744549509),(1163,1148557009912176828),(1165,1153060609002791125),(1166,1116993323170717828),(1167,84628017435285879810891796),(1173,1148555906038276244),(1174,126458870415385),(1175,12544848946634322255954),(1176,1153054011731747021),(1177,1035946125218201747),(1179,4612068869479248314397),(1181,76473819441644813566705826),(1184,66498779207020608142491780),(1186,995412079304810628),(1187,37480722203628425615786028),(1189,138553499295951),(1191,626465972009548977187404972164),(1193,981897982156251301),(1197,122060489285782),(1198,108202919607636519910301769),(1205,115758705980227952252215369),(1210,626465972009548977187404972167),(1211,15839420612),(1214,9187433413538822389784),(1218,38388006967746290587762736),(1223,1017921280006226052),(1224,17046683745),(1231,1035941177416278159),(1236,950367285595668612),(1237,983027757818548728225922727940),(1238,1085491218744901768),(1239,12080619581),(1241,9445818456959444811983),(1244,1148557008368713906),(1248,123157516566553),(1249,117111478493331),(1252,136349240836228),(1253,33853944816841031409844268),(1255,905324692453400711),(1256,15435874401),(1270,981901280825409620),(1278,981902380337037398),(1285,2150098843603716468584700197396484),(1291,139104932511798),(1297,1396149973305188390),(1299,10330568516986596392967),(1303,905307647674294295),(1310,12618036868861838114889),(1311,12618036870511105556559),(1312,139104931807257),(1313,855785096552554646),(1314,1720444885033271358),(1315,1540282755446382614),(1316,114860497212369227316109380),(1317,124826276812127629019258942),(1319,11363577188362450542617),(1320,1148536116574019782),(1321,3383639),(1322,2810185),(1323,255044061059611549399232200712),(1324,3383607),(1325,3416445),(1326,28320028710927873761728683886380505964400936632326),(1327,131401304367238),(1328,136349710737540),(1329,14093884496544566927422),(1330,1153061708313116883),(1331,1153060609606951132),(1333,7859209291242790887558),(1334,119688342092276803664707650),(1335,1116976829422428209),(1336,1013431976714641553),(1337,9445881522748665798861),(1338,1531274456680013844),(1339,140202162667673),(1340,3383679),(1341,3137917),(1342,1013428127551529110),(1343,959382182841196677),(1344,309521886228293921513503588400),(1345,309521886228302930912586989648),(1346,11363464594523139842073),(1347,119859049816219),(1348,1148557009912430812),(1349,1067469668241768532),(1350,16711590057),(1351,990909030104211609),(1352,314474553079809160784370073648),(1353,31133234447846165530722324),(1354,3121473),(1355,2271904730338006202848682145497134),(1356,1148557009912299708),(1357,314470925970277394523921989705),(1359,17114833145),(1360,3449141),(1361,59488125375526724659727937540952178758),(1362,8191322753158112985223),(1363,13245226163519336554518),(1365,1148519072331612310),(1366,3416405),(1367,314470925970277392872976605222),(1368,139104396001476),(1369,1040455773166575782),(1371,3449173),(1372,123709488251030),(1373,38387195238940657773371433),(1374,139105066508434),(1375,101715093651496),(1377,123709488177287),(1378,1720444884831944759),(1379,9408852905719019782279),(1380,3137857),(1382,1992356458997280194564),(1383,2629943),(1384,101715093553180),(1385,11363577185613537116185),(1387,17613609726801645310645872814238875652),(1388,1116976830227316788),(1389,1153060609002799292),(1390,262470492037476332793191841836),(1391,1085494518957334694),(1392,1139534415078768836),(1393,105015844151461),(1394,3416373),(1395,626465972009548977187404972179),(1396,8154397711225463046279),(1397,69520023849408354581545094),(1398,25692699239112873404039188),(1400,99135754491495030840434705),(1401,9187519004481194483847),(1402,1117016417277452433),(1403,3514709),(1404,140204713124024),(1407,123709488152726),(1408,3383655),(1409,1139543212849635536),(1410,8191322743814277611670),(1411,9445872500154973159629),(1413,140754602959056),(1414,1135039063399170225),(1415,122060489285767),(1416,124258908332187),(1417,15237506058024618049606),(1419,115465033918152339079282710),(1420,101166009729078),(1422,3121461),(1423,1391681012522254396),(1424,37783433282875301464145940),(1425,14020097521897922011165),(1426,117112082866324),(1427,1157563659545469103),(1428,905307647808536721),(1431,38388006873147058443141158),(1432,1179745),(1433,15033171993),(1434,124258841370820),(1435,15168315597),(1436,1121498015665127448),(1437,10201341976),(1438,314474553079800153585719427120),(1439,1396185707164614694),(1440,2531625),(1441,14227873876),(1443,9445881507351677558937),(1444,124259109773476),(1445,1017933926738911410),(1446,1400688211777126460),(1447,37783433282875301464260644),(1448,1396163716931960851),(1449,1387154318989631508),(1450,140754199961753),(1451,10921215642752396894246),(1453,3449175),(1454,38388006850642805812437047),(1455,1724930340168548422),(1456,3449161),(1457,1153061709319880926),(1458,38387896201690914952200230),(1459,15385147574503101579341),(1460,3800421137435417001991),(1461,421967749342159458715783104809592705564676),(1462,1135039062660972740),(1463,684615869347373080),(1464,1400652473018236948),(1465,1139514621721690274),(1466,13614165527149926449160),(1467,16912449633),(1469,1878069772278267964),(1470,4868370109736605151514842136494226),(1471,9298240001319292731525),(1472,1387141674270367780),(1474,12618144956902162448454),(1475,2793801),(1476,684600475916083224),(1477,139103389196489),(1479,1396149973036736550),(1480,9371945888628964769934),(1482,83571272818712),(1483,1126024165750956215),(1484,11806600823041111228440),(1485,3121495),(1486,3514711),(1487,140754199961781),(1489,936859236566179973),(1490,1265559329550417942),(1492,17046683673),(1494,1396185707164639270),(1495,15168208933),(1496,1945624866401779772),(1497,1139534965237235890),(1498,12544222866021097578525),(1499,122057536102550),(1500,15033630816),(1501,1711437685778513980),(1502,828761847507329157),(1504,1540282755446382662),(1505,1245281),(1506,1153054011731607725),(1507,2150190453584585897409895756611588),(1508,954831846989602900),(1509,1148555905367113890),(1513,13208440776058102145091),(1514,257515709381291302889053274120),(1515,34155733401264832295256072),(1516,5608373195093926363160),(1517,1143983578141630485),(1519,4612068869479382556701),(1520,114860497212360430753120276),(1521,98967322140813),(1522,563000536660877337),(1523,17046896766),(1524,124258572869796),(1525,14020088513049064480837),(1526,277331515939624790701357154348),(1530,72846304045459243500118178),(1531,99136086609449551411879943),(1532,99136086609449551411879961),(1533,1157565308677652505),(1535,563003285439946777),(1536,7859141737248514539653),(1537,9482775003198496850098),(1538,767599902602380218662916603942),(1539,99135754459968184181399577),(1540,114860497212360430753185852),(1541,15385147558010427047996),(1542,1157562001888608368),(1544,1391682107537244198),(1545,51177002013391246151768800441105793030),(1546,3481929),(1547,140200014946457),(1548,1153061709319733421),(1549,900799097895395409),(1551,1121499673590669476),(1552,37726193094674034116331834788630563544042649567236),(1554,136901479833736),(1556,2793753),(1557,12544222866021097775172),(1558,1134975282328608853),(1559,13422567496),(1560,138546787393561),(1561,26297162157928486757777430),(1562,140203706245310),(1563,139646432944181),(1564,15168282788),(1565,136901479833748),(1567,819708464737198134),(1569,1396146124611698710),(1570,117112081981461),(1571,122060220833942),(1573,124259109470341),(1574,1540278906014556182),(1576,120960574455941),(1577,117111948648584),(1578,120960574963913),(1579,1126024165952250003),(1580,139654688317566),(1581,139654687866932),(1582,15790975927630359339028),(1583,12080390196),(1584,122055791108238),(1585,4686035991410395086877),(1586,936859236566245509),(1587,117112082899092),(1588,16711606425),(1589,16711606369),(1590,7674534665130284777605),(1591,118211795779732),(1592,1121500773102272665),(1593,1040455769877504071),(1594,14362091606),(1595,563017029335293981),(1596,16711491737),(1597,37783433282889047305846804),(1598,4612235505416387600413),(1599,89464347903039054343880729),(1600,89464679944432381115809817),(1601,12544348967910376710169),(1602,9445872477612233072813),(1603,4686035991410394767380),(1604,38388006841633956014825492),(1605,1085481871150817416),(1606,14093884496544566927454),(1607,12544348966810663755796),(1610,13577312605488242360361),(1611,136905372737720),(1612,15503769766),(1613,12581147876616525348872),(1614,1013428127752904902),(1615,123709756727494),(1617,8523395679379461947524),(1619,1153061709319774398),(1620,272378244514514778272773226518),(1621,140752589611216),(1622,896317493198864519),(1623,633901470742785174533928779980),(1624,1144046262788087982),(1625,1148555359436914863),(1626,886468435123296017398301794342),(1627,279807698323500495343442247728),(1628,9150670551779823460556),(1629,130857387352239),(1630,1441214007326769193),(1631,279807698323500495343442067494),(1633,101166278189191),(1634,828761849185116293),(1635,108203546882508916916019270),(1636,14020088513048594579485),(1637,16107962480),(1638,37783433354946641343717405),(1639,140752589553759),(1640,140752588628049),(1641,1139534415078768788),(1642,1153054010859249871),(1643,1135039063399112876),(1644,101165338640517),(1646,1139547060267884750),(1647,124257968619629),(1649,12544902944752088555602),(1650,127008760733831),(1651,104463672131679),(1652,959382182505652377),(1653,1153061708313157822),(1654,1022420481855627428),(1655,2031713),(1656,591805162583386717836973244550),(1657,1022418282630906004),(1658,968391031027835033),(1659,130303671771268),(1661,8523224525002509566087),(1662,9372026932528314458153),(1664,108202919607636519171989542),(1667,1040445876621869191),(1668,1148541614467727510),(1670,63477898356985088577031112086896042078),(1671,111225861386506744800010288),(1672,131951059410985),(1673,1017928977191755954),(1677,38388006850642804537008153),(1679,132506319429833),(1680,140752589652063),(1681,12544348966810663952413),(1682,15973802182),(1683,959382179284066437),(1684,101167351931028),(1685,1720444885033402430),(1686,93701196901639459355156502),(1687,4686035998005652791334),(1688,16711606441),(1689,9150625492690382504068),(1690,1148557009912447198),(1691,4685909891719534927894),(1692,1396163717401862163),(1693,9408956492909435797708),(1694,999903580948406407),(1695,7268746828455278141572),(1696,108202698242201285109932073),(1697,17614218290707897049534109230584750124),(1698,7674777890300112208007),(1699,589329282504243935254789111830),(1700,1062973768954380456),(1701,990909030104211589),(1702,11437229051169969717255),(1703,1144034165945630846),(1704,1062973769558425768),(1705,208924121587772),(1706,61147003104704681136571173945312116802),(1707,118211393142934),(1708,1711436584052031547),(1709,1711436586065559597),(1710,1148557009375576286),(1711,9445881522749135487159),(1714,13208337187768711176199),(1716,1135029716073300092),(1717,2287666511357552230422),(1718,210015244607582),(1719,1071983720075550921),(1720,99135754491495030974652441),(1721,4685743240939995267094),(1722,108312969494662),(1723,10920940888539839766533),(1725,968378385771675814),(1726,118207567093831),(1728,9335174030110164943016),(1729,65894390187793823386845316),(1730,15053047628335000698926),(1731,1819512527466668073),(1732,1085494518957400239),(1733,1148548762098712766),(1734,1531274456948449348),(1735,1860056473280430142),(1736,89464348038150891455676424),(1738,122060220457095),(1739,886432171444096440866301599782),(1740,122060220211335),(1741,1153060609002537147),(1743,127008694263955),(1744,2941239),(1746,1535794549719973938),(1747,1004420927826411592),(1748,131407143289007),(1749,8338883196601329025156),(1750,1144052860663341242),(1751,1148557009912316094),(1752,9408965499558397796542),(1753,8523395679381877997718),(1754,959366236432547868),(1755,1720444884026613847),(1757,968391031363379333),(1758,8523413684433464918150),(1759,114362699792517),(1760,959382182505652371),(1761,1080995317645164735),(1762,77380661434356521609445582),(1763,999917328266616967),(1764,38388006895682650913603639),(1765,1720444885033402462),(1766,17114800369),(1767,1144046262788169902),(1768,1396185707164639254),(1769,1396172513025081391),(1770,11437445226701466550279),(1771,13208377720165357969481),(1772,1117012568382750917),(1773,140202431144134),(1774,2031768),(1775,1121527164602957950),(1776,1148554810150936802),(1777,1711436586065690677),(1778,1076486768202145926),(1779,557137400726875964603970633879),(1780,1157563659545428159),(1782,13422362649),(1784,139104932864184),(1785,140204444491960),(1786,8154397711225463095432),(1787,905324692319182981),(1788,1139534415078654100),(1790,15089819494550180372486),(1791,15385147560759206117436),(1792,123709488251033),(1794,132504910069924),(1795,1724948484660625468),(1796,38388006895683748747452445),(1797,131404995559591),(1798,262470492295739760873408970758),(1799,63778253305456582278062212),(1800,69521167673658758919274630),(1801,8486470663288422318214),(1803,101165338525831),(1804,101165338599559),(1805,981897982155882520),(1806,14093884491596093440062),(1807,968375085223182471),(1808,101165338624135),(1811,13614192579538177277990),(1812,132506319233197),(1813,1121527164602957921),(1815,15839584420),(1816,140204444623032),(1817,15839584452),(1818,15503753325),(1819,118211795796118),(1820,120960574890132),(1821,127006882062471),(1822,139104932995256),(1823,69520245219352135872135336),(1824,136905171460193),(1825,9371513511722682327090),(1826,8818399452329718177942),(1827,120960709206212),(1828,1135039062660710564),(1829,51177427936563469212387985891740778502),(1831,314470925933311842184455307286),(1833,12617964804669589348377),(1834,137454457340082),(1835,1387141674270367764),(1836,1153054010859290829),(1837,11437553330685045284889),(1839,8191336258459235664014),(1840,120960574963845),(1841,1013429776953188487),(1842,77380587633858430155210914),(1843,4686036006802551136309),(1844,837771247731761301),(1845,7268863942938726662278),(1846,77077839584549018143350918),(1847,12655038445049581330454),(1848,999917328065290393),(1849,9482747966750479745108),(1851,9445818456959444811977),(1852,4685909891720541560854),(1853,1085494518957596873),(1854,1400666216913584157),(1855,9445881521099398504670),(1856,15385147558008279416877),(1857,140202162692249),(1859,131957436235919),(1860,1062973768954421416),(1861,262463237929061735117369688068),(1862,17614096554156082120619024945135108102),(1863,140203907621072),(1864,936859236700323973),(1865,1153045213558063254),(1866,11363577188362316300317),(1867,16711606453),(1868,9408852905718818726041),(1870,1040449724913057928),(1871,32038674249289998237212676),(1873,9187325324955051303045),(1874,999917328870719671),(1875,118211594543254),(1876,8892344050210917433480),(1877,108202698242201285311119367),(1878,1720444885033271351),(1879,139104396042404),(1880,122060220833927),(1881,17114800353),(1882,2109586025132282222282367259844616),(1883,950360688592978068),(1884,140754199945369),(1885,15385134050509878386741),(1886,1062973769558466741),(1887,16712081633),(1888,11363757329598631878676),(1889,828755250437603463),(1890,77380661420845722727334094),(1891,2150158272886700134584118252052486),(1892,139103388999853),(1893,14093884498192760496183),(1894,1013427027905642644),(1895,1950128461331185702),(1896,1616862088905768998),(1897,120410818699412),(1898,118211795820692),(1899,1040442027995627655),(1900,138003609215111),(1901,1013428127148482695),(1902,628946084029563755577671598248),(1904,120960574455955),(1905,84122706968597),(1906,15237573608719084118071),(1907,9224385467731911786650),(1908,130857387614409),(1909,15503753380),(1911,1400689311288770622),(1912,1153061706366836926),(1913,1400689311288770615),(1915,117111948648646),(1916,15237506058024618049574),(1917,1085498366040055973),(1918,14094316844858177626215),(1919,13577312605488242302993),(1920,1135039063399170237),(1921,14093884498193632993367),(1922,12544348973408069525524),(1924,1819512527802261548),(1925,9335070422577039343748),(1926,8523413693230765883526),(1928,111225344864159682557190192),(1929,1008926177124515936),(1931,17047486590),(1933,122060220588179),(1936,127008760971375),(1937,116551789518869),(1938,562997787881807901),(1939,14161494171),(1940,999917329071923353),(1941,549710364806472495737670254724),(1942,8264952076524132671509),(1943,129755526832261),(1945,12685050031),(1946,1040455773166313607),(1947,119687567288493311217205314),(1948,13503521126143398363185),(1949,75262642858011976906588310),(1950,77078245444448234050519202),(1951,1387155418031472669),(1953,990909029500002437),(1954,1117003218775326857),(1955,11437373172956055117849),(1956,1711436585125765173),(1957,130857387704455),(1958,1441220607819104301),(1959,7932928714643804045465),(1960,11437445230550093045801),(1961,14093884498193834369086),(1962,10330559516384411435016),(1963,124258304303237),(1965,2231322579062905063612209149960214),(1966,1040455772025315463),(1967,99135754595085519656919108),(1969,1337602078235050020),(1970,257509664014233394802250252296),(1972,616566079173800146065191190732),(1973,127005875380399),(1974,12617996332616565317651),(1975,8191336262859966857351),(1976,8191336257911895941255),(1977,959367885968556179),(1978,123709488275609),(1979,122060220833975),(1980,1139534415213011077),(1981,101167351931016),(1983,1819524075560099884),(1984,7748766872050630666602952947974206),(1985,122060220711095),(1986,981897982156275784),(1987,76169189653278907144962212),(1988,2150190453584401461496005454520324),(1990,122060220711065),(1991,89464347903039054343864345),(1993,124825428261900238379884582),(1995,945894393560867997995703517246),(1996,15385147574503235821645),(1997,13208620918393929523270),(1999,13208422760010325221414),(2000,1040455772025577607),(2001,1022569908321486752808014635049),(2002,119989097627488584571437060),(2003,14610298722576773791788),(2004,130868507639794965915516969),(2005,119989023840511190087385094),(2006,13577312602189103489072),(2007,1117019159009239113),(2008,115465033918169381509677135),(2009,1720444884832075831),(2010,1116961432769306674),(2011,45943793214225388021391384),(2012,14905446623357811671084),(2015,14093884496544566591535),(2016,1387137825308483604),(2017,89464532510089730620424200),(2018,83568588398613),(2019,108202698242201286250643463),(2020,487301963811353665401371977905545115148292),(2021,38387195238940657974698025),(2023,9408965499558397722774),(2026,108202919607636518030991401),(2027,12214607926),(2029,13577312604388730732585),(2031,981897982156128310),(2033,1135026966690889852),(2035,132506319167657),(2037,1148554806459515033),(2039,1143983580289343509),(2040,123156576927769),(2041,136901479374872),(2042,6715425574331791884309),(2043,1711436585126035509),(2044,114859316620739711664037924),(2046,12617964804669790674951),(2048,1873531533537984534),(2051,8855247886883912065045),(2052,819701865049923605),(2053,819754093932625941),(2056,127006747828393),(2059,119860593524764),(2060,684615869078872088),(2063,111225344837137533896097839),(2064,619027450555899340452879679642),(2066,8855126289145694027888),(2067,63477898215838766420811390550945636414),(2068,115463853326540416083222550),(2069,1835033),(2070,12214255641),(2075,10330505457795518857223),(2076,1144051205892194328),(2077,12080840756),(2078,6789226077373598998676),(2080,76775645023140105271230630),(2083,76171181955672715442585733),(2085,76171182090807096301387908),(2086,132504910110884),(2087,1148554259522642124),(2088,815249950523097250),(2090,8486466154740724072582),(2092,9150157086437929558069),(2094,77078245453459833969164438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2599273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184e2ef81e91895 0x61a311c57d1205 0x133421d41878f12 0x1a5e25e89ec8d17) (w 0xee2352c6b10665 0xf6422880170036 0xed428b46e987be 0x7640e243b38766)) (q (w 0x1c060ec822a876b 0x374473787d3162d 0x1ba2385c58f0726 0xb4c1da470f89ce) (w 0x34d21dac30d0006 0x138428c47438b72 0x1dc408a47638b26 0x3db23b8c43d0e8e))) (q (q (w 0x7d45c7478789c6 0x139c72a43998732 0x6bc57a8abd0642 0x2d42be85d10352) (w 0xe6c35243219392 0x33423680ab0a0e 0x204190841f0992 0x6dc4638e19016a)) (q (w 0x85c48e894d0afa 0x244408f81191392 0x34a2190c269141e 0x125c2e847898676) (w 0x10ac304849d0dd2 0x85c0bb806700b2 0x2d8428683c1029e 0xccc1c583ad0fd2)))) (q (q (q (w 0x184448e89c9042e 0xf7c518896f056a 0x139c48883710f12 0x143435886ad09d2) (w 0x9a4507857d0a12 0x1264032442b8642 0x85c304801700cb 0x100c1e68087029e)) (q (w 0x139c4a689df1112 0xc846698df90d5a 0xc8650782690856 0x19620380650c11) (w 0xf3608c811f10d1 0x332190c3211311 0x395c4d1442b816a 0x1b3c2738ee68f13))) (q (q (w 0x1b2c3dd8af50302 0x231c12880b501a6 0xa9c15c82b10f3e 0x2eb41d682870406) (w 0x2b945508a590fce 0x15f42f687890f86 0x11c5188a25043e 0x28e44d1839305a6)) (q (w 0x5cc4e48ad106e2 0x9a407c8119023e 0x3c323c4c34b043e 0x143c1de81d111e6) (w 0x19437447998d5a 0xf7c3cc820f010a 0x139c27486ad1bf2 0xd2c3c4826919a6))))) (q (q (q (q (w 0xad406340658642 0x24441b88ec312de 0x28e451889a31392 0x5e407c8119023e) (w 0x2624134832100ca 0x46408f833480cb 0x37e41ef89c88643 0x9a41908cd309d2)) (q (w 0x118424680168643 0x9a40a48320866b 0x4f46a6406580ca 0x1960328a0e8643) (w 0x11441de83b915c1 0x131c00b80110036 0x15f42ec848b1236 0x19603287898e72))) (q (q (w 0x283a3ccc4851b09 0x2d0417c406580ca 0x296406147bb8466 0x26641c983ad0fca) (w 0xad4287876b18d2 0x3b45068c7912ca 0x1943ad897f1426 0x1e5c0e1406584d2)) (q (w 0x9403289f08187 0x9403289e70eb6 0xf4c4bb8b2480cb 0x139c28347978c5e) (w 0x46442247c18af2 0x1f7e27386b28fb7 0x18de31b82750d25 0x30cc18d869f0559)))) (q (q (q (w 0x5060a086a3055b 0x5023fac59d1cfd 0x20ae0fd81418272 0x5060fd83e90281) (w 0x3d1a42dc0e50249 0x1a9c75e487f96e2 0x299c71e8adb1b02 0x1dc11948898c5e)) (q (w 0x11441de40779a22 0x277430689d888a3 0x1a8c41d40b38166 0x22d63078140915f) (w 0xb0612982c101a1 0x235648481b511c9 0x121a068c0b901a1 0x40f2243c80f0d36))) (q (q (w 0xb02407c121066e 0x26a428342c1816e 0x8cc1e087c691e7 0xadc03c8af10cfa) (w 0x1d1e3a387f08cfb 0xfda3f8c6ad0bd1 0x19146db490d866e 0x1f6e08f87da9237)) (q (w 0x3e9248ec02b0ee1 0x9c1e549238276 0x3cda013c4290842 0x2002013c0270fe6) (w 0x14442f944b98972 0x2d441e45118d3e 0x200600883bc8fe7 0x2d22492c1bb202d)))))) (q (q (q (q (q (w 0x301a494c1cf03aa 0x47c4d4493f87d2 0x25de1b8890892cf 0x25e621d80590865) (w 0xcca3c7c78f11e1 0x248c6ea49b782b6 0xe3478487b50ea2 0x12dc26180109377)) (q (w 0x2c0453c9026937b 0x8f421d49bf8c8a 0xf347708868938b 0x26de10b89b6879b) (w 0xc224e6c6f11aa1 0xf7c2f445e18bc2 0x368418c4a2b83de 0x2b32288c6a30a22))) (q (q (w 0xe4c4ac4a4d87d6 0x22c8124a6792e6 0x38643ed817f02f2 0x2a760df8a0894d3) (w 0x267463488e71d66 0x2052550ca25145a 0x2aa600b80110036 0x1c3255ac4e50a4d)) (q (w 0xcc4582838b0b0e 0x26746348a24957b 0x2b2e3ad8a249583 0xfe478d8dbf1029) (w 0x19646924ad19b8e 0x2b4625a8ad095ab 0x75c1b28c1f1305 0x296c11986df1bc6)))) (q (q (q (w 0x19dc43c886f0f5e 0x18544b4807b056a 0x28a469886170c36 0x10147c149698c16) (w 0x2b444ed8969142a 0x311c2c24969944a 0x12ec39d85cf02be 0x112c22189691442)) (q (w 0x2b044738acb144a 0x20524b4c99d13f6 0x2ad47588de707be 0x2b464a184e5188e) (w 0xe2c3848a7b1bc5 0x1ac419c83331306 0x5846ca816b160a 0x185c30d8615102a))) (q (q (w 0x2ebc17c4a7b9e36 0x1f3419c89830212 0x260c6f18373112e 0x2aa41ee86bb0672) (w 0x57c55c895b0d5a 0x3c6c56889eb14f6 0x2894514861b0c2a 0x27ec5508ac111ce)) (q (w 0x186e5658969133a 0x186a4b4c6e90a0d 0x13ea30dc9fb0b4a 0x186c54e498396a6) (w 0x3bea30dcac111ce 0x94c22184c30cd6 0xb643b486de93d7 0x8640978bb693f7))))) (q (q (q (q (w 0x180c0f98063063a 0x161c32185df0c02 0x296453c8ead0e12 0x26141d689810fca) (w 0x261c3618393056a 0x25fc398873b131a 0x255c59c83790376 0xd1c0b288f91316)) (q (w 0x2b5a47cc345067e 0x260618b895783ea 0x10f437081970f62 0x76452d87e514b2) (w 0xbcc07e82f103b6 0xeb43f38ae505a6 0x255c5c74197856a 0x10f407e81970d8e))) (q (q (w 0x76417987e514b2 0x2b9416982f103b6 0x65e15a83ad0fce 0x179436186251bc5) (w 0x242439885df122a 0x354c0eb8197120e 0x296c57282d305e2 0x1f9452c8f510fce)) (q (w 0x65e44782b5075a 0x1c3415182a519cd 0x326430186431962 0x37445d6812f03e6) (w 0x28742ef87311476 0x19b40b281971422 0x1f9452c8f5114f2 0x23e444782b5075a)))) (q (q (q (w 0x20d42ae8770832f 0x261e21e874b101a 0x262e48387311229 0x2636483873b121d) (w 0x28a6508873b1465 0x1f643e6835314b9 0x2cbc44b819103f2 0xb4c07e819b1776)) (q (w 0x1ec456e41918d86 0x14c4241845f0326 0x3ab43848bbb1bc6 0xaa41578a79112e) (w 0xbcc06387c30f9a 0x28d40c8c6c30322 0xb4c398873b1442 0x1cbc0c88a1283f3))) (q (q (w 0x28a40fc8a09141a 0x59421e8197131a 0x64647c82d3111e 0x225c38486711bc5) (w 0x31c3e187cd14f2 0x65e36182d305e6 0x1e8a0fcc19b1775 0x37445d68fbf009a)) (q (w 0x225c44587d914f2 0x65c07e810b03f2 0x25cc4b686c30c3a 0x23dc4b287310e76) (w 0x59421e819112e2 0x64647c888f068e 0x7e65338eb312c9 0x1f643e683b505e1))))))) (q (q (q (q (q (q (w 0x66c37247b185a6 0xc843a88f090c52 0x42c3d8889705a6 0x25b61c8838d01fa) (w 0x2b7430884a10849 0x189c4eb806f07d6 0xf041e987510d8a 0x221c78486e10dca)) (q (w 0xbc40eb81d90336 0x225c4b687d115ca 0x3a0c4fb87b1100e 0x43c07e810b13ce) (w 0xb4c0b2843d01f2 0xfae504838d0722 0x17942f3846b1e25 0x14b40d786ad092a))) (q (q (w 0x16dc0a68a7712b6 0x75c0ec81c513ee 0x28241698165087a 0x3c4c04580a8838b) (w 0x21a412b82cd09a6 0x17424a905d000e 0x1ab42768f27016e 0x14b40d581af0d52)) (q (w 0x16dc0a68a7712b6 0x67437240a99d66 0x1d44784862904e2 0xe2c0b2843d038a) (w 0x1f24504838d0722 0x1f3444b87c314b2 0xad416983eb05e6 0x18a40518270833b)))) (q (q (q (w 0x16c437488f28147 0xf340a480b5035e 0x15b456e89e708ee 0x10f42a9856f0aba) (w 0x38ca0e2ca0902ca 0x279c50389d707a6 0x8cc27f81fb0c22 0x68401080290456)) (q (w 0x1b9434d81890c4a 0x3c243c581c50dc2 0x67400f81db0146 0x28241c683910716) (w 0x2bdc3bd87c90f56 0x22fc3e688970f96 0xb4c1f582f3036e 0x6aa014ceb3056a))) (q (q (w 0x1c5c6ba80a38292 0x177c7198de10bca 0x7ec3728a070c4a 0x38c5a881810326) (w 0x27dc190802901ae 0x225c0db88bf0152 0x1f0c3e587cd14b2 0x284450683eb05e6)) (q (w 0x223c1a2872f1d66 0x262c1c588f905a6 0xcfc0c881f90726 0x167c0514029868e) (w 0x27d41ef86e9107a 0x2bdc0d084ff0302 0x3f40528c5d0ef6 0x61e080d70002))))) (q (q (q (q (w 0xf4c119861113c5 0x2944fa81db0042 0x2bdc3d581a109fe 0xbcc62e87c90ef6) (w 0x15d428440218782 0x43c4fa86e909ce 0x40c4802101f2 0x3be43e140018d36)) (q (w 0xbc40fd860d0c96 0x17ac71981d7143e 0x15d42e8402185a6 0x6dc00040a38b3e) (w 0x1b143b484770042 0x59421e86e10d32 0x18a431282b505a6 0x6ba000ca350c4e))) (q (q (w 0x13540b781190fe6 0x167c27385d10a12 0xf4c1ec83df0dd2 0x178c35685068043) (w 0x1da44fa84770042 0x10f42a9855d0ada 0x2963128a3502ca 0x179450286ad1c01)) (q (w 0xbc417981d712da 0x444b87d90f9a 0x3c243b3878b014a 0x59421e86250c52) (w 0xe341c8838b05a6 0x61c98a35145a 0x27d44b68f751409 0x1f643e68f3f05e6)))) (q (q (q (w 0x28b41698165087a 0x259c28340a58726 0x16a413b40a98a1a 0x6dc46580a90042) (w 0x1b942a9856d13ea 0x28d400080a5112e 0xa45098a3b0e76 0xe2c1c9898b03f2)) (q (w 0xd1419f83470322 0x1742000c8f9111e 0x34fa010c5a9091e 0x6bc28484d501ce) (w 0x167c27385d10356 0xf641e980210dd2 0x94c1d4402987be 0x177c6f186251a92))) (q (q (w 0x26143f3899b14b6 0x269c361838b075a 0x2a2052c959056a 0x18347e340298052) (w 0x38044cd89971f12 0xf042f386ad0bbe 0x1a8c0eb81db09fe 0xbe47258fc10d42)) (q (w 0x2bdc3e683951e7e 0x214462e8897075a 0x206c8058bbb0fce 0x26740b2843d0ada) (w 0xc4206bc2b511f6 0xa6054802907be 0xf7c01d87ef0bd5 0x2e40b88311019a)))))) (q (q (q (q (q (w 0x3f7c0db88b30bba 0xa42ba857b0b9a 0x248444780d7132a 0x25644d289a111f6) (w 0x1cec4d389a1014a 0x44d289990e62 0x223c1a2833f068e 0x1844788400191f2)) (q (w 0x75c2ed85e48053 0x1eac42a822d0bea 0x2a60a98332814b 0x99206bc45d0c55) (w 0x6a4754835b058e 0x12ec64585dd0172 0x1804031821881c7 0xf1c57640e78c06))) (q (q (w 0x1cb46e2416f83b6 0x6462bb85d28313 0x268c1698e7d1ba1 0x67603183328327) (w 0x6862f2827d1a91 0x7164fe802513d9 0x10320fcc0251401 0x642115c489002e)) (q (w 0xf4c2f542718b36 0xb1e3058f5e84ef 0xd6e32f84050c01 0xea61bb83690ff5) (w 0x1d7a1e6cf091ad5 0x1ac463343eb86fa 0x123e0f78c00884b 0x149a315c6b10a4d)))) (q (q (q (w 0x20f23afc3bb077a 0x1d9e32186570e12 0x18b233ec4b10cf9 0x2e7a242c48510c6) (w 0x163c243462d8e76 0x1e2e6c787e48ef7 0x240a403c73b16a9 0x1b143b4481b9c12)) (q (w 0xdcc1d648f38d8e 0x1834713802892cf 0x25b61b982f28053 0x2e7a4b8c2b51309) (w 0x164c51e498b8e62 0xb4c43f44e189c2 0x7440ea860490ff 0x21246978938931b))) (q (q (w 0x131443a8885192e 0x254400c800f002a 0x14e449c488581da 0xe4c1698d2f16ca) (w 0x1b0c442833f1092 0x1314076887512a2 0x3c00c8645108a 0xf3c3204539802a)) (q (w 0x95454f85e70bca 0x22166e681d5039e 0x73c0e982551f0d 0x7ec29c426184c2) (w 0x20bc00388491096 0x3c00c8347067e 0x255435d81d5002a 0x3bbc7a84539910a))))) (q (q (q (q (w 0x21d4424884b0726 0xd1419f882f000e 0x75436186bb068e 0x14e400a800f0032) (w 0x298c3068f9e9453 0x215445280ed1292 0x7ec7a887d50fb2 0x212400383931096)) (q (w 0x7541a2833f10ea 0x540078c79105e 0x28a44a886bb0032 0x1e442853912aa) (w 0x9045758095059d 0x7440e7801504aa 0x1b6c72442cf84b6 0x14e60ea81cf04aa))) (q (q (w 0x179c2f28dcd19ad 0x7540e78255153e 0x187475f88449453 0x542628875124e) (w 0x1e8a52ec019001e 0xa1c02680d90056 0x37445c082f30442 0x1fb43ec87cd075a)) (q (w 0xb4c6978767114a 0x5400780190726 0x24f41b986c3124e 0x212419f8b1881b3) (w 0x88600a800f0032 0x32c475f80d91271 0x74449e86050c06 0x3664aa825b03aa)))) (q (q (q (w 0x34bc0fd8c791231 0x88406c8a5d1272 0x642628875029a 0x28a44aa8015001e) (w 0x21240a9822081b3 0x88600a800f0032 0x96c0e8828d1931 0x3d442998c94850f)) (q (w 0x12b4143884b0c8a 0xe4c00a800f0032 0xa1e4a4861112aa 0x21d4143875b1271) (w 0xd1c4178221098a 0x3b400c8015001e 0x28a406c89510d76 0x3c00c80071062))) (q (q (w 0xc442aa4007802a 0x3c00c8849067e 0x9440540d9802a 0x74c1a2830704c2) (w 0x1c49a81cf002a 0x180c33f86b48443 0x7540e785e503a2 0x7ec2e0893884c3)) (q (w 0x20bc39d895505a6 0x31e435a8dcd1092 0x54007801918d2 0x1794317895106e6) (w 0x98442581d5039e 0x544a6822110ea 0xb3a130c019001e 0xc342f68287868e)))))))) (q (q (q (q (q (q (q (w 0xa36130894d01b2 0x1f6442a88a50a75 0x7ec7a8860d0faa 0x3641c9828d105e) (w 0x5411088750c8a 0x9844a48019001e 0x161c65a40d9929a 0x259c4a88d35051b)) (q (w 0x20c41f485f90c86 0x21545ce87e5110a 0x3d443ea87d714b2 0x36441e8007126a) (w 0x7ec4a6822110ea 0x3c00c82b50c1a 0xb3e1308949002a 0xab2299c72905d9))) (q (q (w 0xfac0ed87b51246 0x249c3d287c3045a 0xe440fd82d31286 0x1c92116c3e9071a) (w 0x2c042fc8643051a 0x2a02146c3e914a6 0x1d43b48c210aca 0x12b451e8bd70b12)) (q (w 0x191c34c869f1272 0x2d442fc85f70e62 0x29645298b01051a 0x221441883e9045a) (w 0xe441c6853312a2 0x183415a82cf0716 0x250c493825b03f6 0x24d42f682611292)))) (q (q (q (w 0x21d406c883d000e 0x64468894d0442 0x2462003c015001e 0x9841868007050e) (w 0x1e4a688d10bda 0x20f40038feb1091 0x544a681d301b2 0x1e4688019001e)) (q (w 0x254464c8a9f2081 0x984003893d0a72 0x96c0ea81d1129a 0x54786400791a2) (w 0x15c206cc1d503a2 0x168c14741d388be 0x8b626485d08443 0x96e0ea81cf0bc9))) (q (q (w 0x17a2130c6390bd1 0xa1e0ea81cf0c5e 0xb4c08081110011 0x125424c852e851b) (w 0x4047d5428f835e 0xa8424a81a8859f 0x2c7459142a18a5a 0x14e6244840c8a5f)) (q (w 0x15560ea81cf1871 0x1a2b8c5e50c82 0x9542b845c1837e 0x75633681d5039e) (w 0x9561e186271491 0x32c22b8c5a3188d 0x1d9e64c86031d66 0x3b12405c4630ba5))))) (q (q (q (q (w 0x1d6c0ea48858da6 0x174a0eac5c11272 0x7544e448d18aea 0x75600a8019001e) (w 0x112422781b3202d 0x2bfa48cc1d5088a 0x246470d8927829a 0x111422483bb089e)) (q (w 0x2494789491983aa 0x1114224844f1232 0x1564370491983aa 0x11141df8b6c924b) (w 0x24d60ea83b90cda 0x405a12ac56904a9 0xa7c334493d836a 0x2db24a1c6050c02))) (q (q (w 0x28a61dc83bf0cda 0x20ba524c07b1ea9 0x1b6c5b64a5da022 0xee422283bf0cda) (w 0x3c2c41c4a6783aa 0xee41df8a7b94ce 0x2a060ea821f05d6 0x142c092809b086d)) (q (w 0x3e141de83bb0772 0x1124540882f05d6 0x2a060ea844f088a 0x246454081c51451) (w 0x7542248445089e 0x21340da8f129453 0x142c6748ae11b6a 0xee45338839038a)))) (q (q (q (w 0x11242278919077a 0x28a443a81d5088a 0x184452e884a90eb 0x21d40ea83b90c16) (w 0x3c4c0da801c9453 0x21341a189351be2 0x2054018883319d2 0xee41de8a2905d6)) (q (w 0x1114224891913fa 0x2132018c1d5089e 0x38fa49acce9127a 0x1acc6f486d904ba) (w 0xce416e8b9f1be6 0xefc2f681411092 0x3a5c6de4141905e 0xefc57081411096))) (q (q (w 0x21340188a290776 0x21d41dc83bd19d2 0x1114224891913fa 0x36f20a0c1d5089e) (w 0xc41dd893d877e 0xef449a4a5d83aa 0x11240a08f130772 0x5060ea844f088a)) (q (w 0x4bc5fc8a551075 0x20f460b8aab109a 0xb7426d8a291536 0x24644fe887507d2) (w 0x75422784450892 0x9741ae8e3e926b 0x29546f986d894ab 0x20bc42589351e26)))))) (q (q (q (q (q (w 0x5040e288330062 0x1124222844f1232 0xef416e86b30672 0x2a0a49ac3bf03aa) (w 0x152e2b084ad0a96 0x152c789898b1285 0x1acc36089351c6a 0xee41df866d05ba)) (q (w 0x20cc51483bd0776 0x5040e2883910ea 0x1124222844f1232 0x24d652e854b83aa) (w 0x71441c856d202d 0x111448c81411066 0x262e0ea844f0892 0x4ec70688030625))) (q (q (w 0x24aa401c4db027a 0xe2c321872701f2 0x200c54983c91952 0x20f42c3858d0b12) (w 0xebc40a8a9b0e26 0x386c1a281fb09b6 0x152c42483e91056 0x24d44258031105e)) (q (w 0x27f40a088331452 0x112422288751232 0x24ae4c581d5089e 0x393c2ca85931005) (w 0x3c4c6f9883d090e 0x386c1a2898b1256 0x212c1f481fb1056 0x20cc2a58849126a)))) (q (q (q (w 0x28a4018882f0282 0x24644fe83af102a 0x75422784450892 0x31e4134403190ea) (w 0x21320a0ca671072 0x50453d43af837e 0x7541dc83bf0062 0x16a405e41419392)) (q (w 0x152e2cd816a817b 0xb1a3efc6d30fbd 0x200e26d84f7170e 0x2db20c8c72d0321) (w 0x47c2854815966a 0x45c08e8846905f 0x5140a788469097 0x22c0408846829f))) (q (q (w 0x1a743518c7a90eb 0x3fe217bc75d05ee 0x1b823aecae514b6 0x13246a7492b8d32) (w 0x24dc51d4935897a 0x1b824c5c02509b6 0x101456a49fd86f2 0x295645a89e29453)) (q (w 0x3d9252ecc5b1471 0x28ec15a861106e6 0x299e39d8737146a 0xfc1e989a918a9) (w 0x7ec6214a7b9c72 0x11d602184749503 0x178a4d4c3d31351 0x26a45924a838c62))))) (q (q (q (q (w 0x89615a82249353 0x5dc06581190fe5 0x7ec1f482ac8fe7 0x26443ad8a12855b) (w 0x1e43f988ca9537 0x9cc13e8a6700ce 0x278c0f886b51022 0xbac0eb8a7b08ea)) (q (w 0xb4c4c88a1312e6 0x20f40008f7284e7 0x2f454d86b51022 0x9cc2ba857b1a9e) (w 0x1ad2139c9911426 0xd40bf827d8002 0x264454d8273023e 0x11d615a896684e7))) (q (q (w 0x28e45f38273046d 0x9cc63c8a3884e7 0x10c01f850a84e7 0x9cc5f347f389ca) (w 0x19a2139c9f514ba 0x15ec115496784a6 0x29762e985d70aea 0x14ac29f84910dd1)) (q (w 0x149a533c4e51946 0x14b253dc601092e 0x364254dc493092e 0x3d746de4a9d80f6) (w 0x2aa62028c9c9543 0xbe2560c57b1cb1 0x1952565c10306fe 0x13a46e04ad18906)))) (q (q (q (w 0xe0431486e495af 0x1f163e281768703 0x256a1e5c4550795 0x1cec2e744558b36) (w 0x16bc3744adb8976 0x20be1ea882e95c3 0x2bae274811b0a11 0x3cc34e86a31999)) (q (w 0x2bbe2ef8dde95db 0x26b2578c5a51e55 0x1ccc34a49ad812e 0x2bee0a3852a8d2b) (w 0x2bf66c183f90021 0x3b3257fc0e51da9 0xe4c4c24b0587b2 0x26bc7038eac9613))) (q (q (w 0x22162258884935f 0x2c5612887910385 0x1ad439b88f90d75 0xe601c80d491f3) (w 0x2aba4bfcc5f12fd 0x2abe306839303f6 0x328c0ae81570ebd 0x2c66005812482bb)) (q (w 0x1f863ec88530fc1 0x38aa58dc8f92075 0x3d45884b2399d6 0x2cb616c89569657) (w 0x227a570c5b515c1 0x1f8638488a50fc2 0x247a347c58f0d1d 0x1aca48fcc831852))))))) (q (q (q (q (q (q (w 0x39407485290a92 0x299c07786b281d3 0x3a4284850b0a86 0x38ca077c5df09ca) (w 0x152637485438c62 0x1032318c00d01dd 0x160a533cddb161e 0x5344ad4b0f88c6)) (q (w 0xfb41f38e0c966b 0x12245328a50968b 0x1ab45b64b53891a 0x3e025accb2507a6) (w 0x2dc63228b0114f2 0x37525bcc64b0be5 0x19fc37c4b839aca 0x2bf42964b878df6))) (q (q (w 0x149c1f185f2971b 0x36a25c9c4d90d3e 0x1996332866907fe 0x383a0c4c5a30311) (w 0x16cc6ae4ba18122 0xf0c615465d8cba 0x10ae040842a974f 0x127e2c8849f0b8d)) (q (w 0x3cd2057c281015d 0x102429545918bbe 0xb940ac832e9757 0x2ede08f8d26975f) (w 0xeea5dfc7410d69 0x2ad47588c4701ca 0x2c660098b18979b 0xf2e21483cb084d)))) (q (q (q (w 0x2d8a213c72b14e5 0x1b343918e650546 0x39845e687b894e7 0x11c42e84bcf89ca) (w 0x1a6465f446788ce 0x11c61c986450fc2 0xf82151c2a30cd1 0x3baa01ec03d08da)) (q (w 0x8e411e8605085e 0x19fc586442f8bbe 0x1f72586c6030486 0x1b842ca8f7f08be) (w 0x36dc6e587090dbe 0x1f0c3e68a79112e 0x3e6c6bd4bd18d86 0x14a429686b107c6))) (q (q (w 0x12446d84bdd82be 0x100c7d044918816 0xe74151860297df 0xb742b98305064a) (w 0xc14194875697e3 0x347c5f8475785ba 0x124c1aa801b0816 0xb742ef86050666)) (q (w 0x1aa412b80190026 0x3c407584ed09d2 0xc941824bf189de 0x6a1aac2dd06aa) (w 0xf845f9c6411cf6 0xbf42f385e508d6 0x177c2b98a430706 0x13a43548257001a))))) (q (q (q (q (w 0xbf627780f109da 0xbf41aa8bf10c05 0x102a17ec5df01d6 0x32c40ac801b1a3e) (w 0x181430183330926 0x2f2c1ae86d70026 0x177c16e82fd0d66 0xd5612b825d0032)) (q (w 0x179c2f2846b17e5 0x39452182ff0f0a 0xd741aa87570236 0x2c4436883590dae) (w 0x177c12b82fd0d66 0xde448142fd85ba 0x307c08b8ddc86ab 0x7ac2f282830612))) (q (q (w 0xb742ef821304ca 0xa8a2b9c2fd0032 0xbfc38e85e50c66 0xccc19786b304ca) (w 0xb7407280eb1162 0x181424982fd0032 0x3962ef85730c06 0x7ac2f282830611)) (q (w 0x9940aa88b081d7 0x6417e80e501d6 0x1492072c2dd0bbe 0xa0e0f78f570f0a) (w 0x20e441e876110d1 0x344a17ec833108e 0x112c184826509e2 0x179420587850c66)))) (q (q (q (w 0x15ce00581ef1eae 0x18ce007801505f9 0xbf4302805f19f5 0xb742ef828310fa) (w 0x178a17ec0e50c66 0x18bc49d8b87128a 0x101c458866916e6 0x85c302860300c2)) (q (w 0x177c76482dd17de 0x20cc01288468c67 0x2522319c0e50c66 0x1b460e781d51d5e) (w 0xa0c43e8d330c09 0x1d5e07282dd0bbe 0x263243ec3370415 0x21f417e875707c6))) (q (q (w 0x1b444a842fd8db6 0x198c20586048da3 0xc245b982131976 0x2c0f78f570f0a) (w 0x18ce16e85df0c66 0xbf617e86d1146e 0xc24320838304c9 0x17943c283dd01d6)) (q (w 0x7bc7ab85730bce 0x32ec0e882170776 0xb742ef86030c02 0x2dcc810457381ca) (w 0x1b34330839d01ea 0x177c76486331372 0xf82319c57305ba 0x17940f78d7517de)))))) (q (q (q (q (q (w 0x13c4223864116da 0xb742ef8bcb0d66 0x15cc32b863301ca 0x1e145f783b88da3) (w 0x7ac07585e70082 0x1d5e07282dd0bbe 0x178c33f86810b9d 0x151c2a0844707c2)) (q (w 0xbf41ae86b309e2 0x18465883390666 0x2fbc10b8605195a 0x15cc07282dd0bbe) (w 0x19fc5cf89c890fb 0x250c4a2c5e31277 0x21f41dd84490772 0x9942b980e50bbe))) (q (q (w 0x173a43ec7570da2 0x1acc00885470a82 0xd6432c867f0d02 0xf7418482fd0c82) (w 0x179c2f287850672 0x21f40f78f570506 0xb742ef82650da2 0xa0e3ab86330ae6)) (q (w 0x1841dd8f570815 0x84c33188b10c0a 0x39416e85df0506 0x2e7c4a642838ae6) (w 0x25242f282fd8cfe 0x15cc14181cf03aa 0x24a406c42838bbe 0x1ba4541801681b3)))) (q (q (q (w 0xccc1ae86b309ce 0xb742ff840b00c2 0x177c6c48e2904ca 0xd6632c828301b2) (w 0xd7610b81ef1391 0x151e2f38c4b0771 0x151c33f8b9f06b9 0x3941ac8605042e)) (q (w 0x178c14180d90bbe 0x181410b85471aea 0x36407285df06b2 0x7bc2a343598506) (w 0x180c30082170776 0xa0c06c80e50bbe 0x15ce0a0884486bb 0x179a319c54703de))) (q (q (w 0x1acc0f580eb0a0a 0xccc658871d073a 0x85c30280611162 0x39416e85df0c66) (w 0x3661ae828301b2 0x2fbc7ab83d31289 0xa0c1ae80d906b2 0x180206cc0e50bbe)) (q (w 0x35d41dd85e31276 0x3942a3863303de 0xbf430142838bbe 0x7440ea894904b6) (w 0x3e820e8c5df0506 0x196432042838812 0xc242f280110706 0xee40208d7507ba))))) (q (q (q (q (w 0x24ec42242fd8bbe 0x179c2f181ef1232 0x1d5c1328b4b05fa 0x1814300898d0426) (w 0xa0c0e880e505ba 0x190217ec5df01b2 0x1acc1098adf0dd6 0x445a584eb04ca)) (q (w 0x17943c283dd0612 0x1d5c1dd81ef0bce 0xa0c0e880e505ba 0xbf420283ff0bbe) (w 0x15546d540e581b2 0xffc072800f039e 0x36414181d105fa 0x7544a440d98bbe))) (q (q (w 0x7462758bb281cb 0x7bc00883dd04c1 0x7ac1c283088427 0x1b64225866884c3) (w 0xd660d9890485fb 0xd7632f87df002d 0xe1646f802511c1 0x151e4b0802512c5)) (q (w 0x155605c84bd019d 0x17f62fe810f0c75 0x18f431dc6e90bc5 0x1bae26d89368da3) (w 0x27bc519890f13fe 0x26247da8a368eaf 0x7e44f847df93e2 0x109658c842483f3)))) (q (q (q (w 0x21162738b190a15 0x1ba431d88991dd5 0x11b4719487d8bbe 0x97436c447388e6) (w 0x3efc1d448999962 0x1fb47cc88a3075a 0x1b0c4168825173a 0x24ee1718ae29163)) (q (w 0x10ea4a2cc6503e1 0x1d1475749518986 0x25223a2c62f1c66 0x29ca027c1d5009e) (w 0x9ac36f41d58e5a 0x236a135c377075a 0x2eea4a4c5750af6 0xe4c1bc83ad152a))) (q (q (w 0xa1e14380e49373 0x3dda0a7c153029d 0x16740c84a438b4a 0x2a562d78b348323) (w 0x152a247c123091d 0x13b457d454b89d6 0x2b8e2d98b5295bf 0xa3a30ece670c39)) (q (w 0x1854242428f8b72 0x29ee2028a7a890b 0x17f249fc60f127d 0x185c3cc45fd86fe) (w 0x26fe30589be8f33 0x2a723b3c5df0ecd 0xecc4d54a9d8c1e 0x26ae02488ec8767))))))))) (q (q (q (q (q (q (q (q (w 0xab2071c5a901c5 0x4440b742ad8c1e 0xec61d88c1282df 0x1d72146c43d0519) (w 0xf0427a8ff70f8e 0x23ea27ac37314b6 0xf3c2a147c78bfa 0x180c14980e695f7)) (q (w 0x1b4c3fa46918d22 0xa4c30147f58e66 0x126a149c6a71796 0x442b94b118976) (w 0x262e4c58914966b 0x2d4e36285310dc1 0x3ea0eac5a303a9 0x1fb42b086c304d6))) (q (q (w 0x3ee44e8a5b114a 0x21a2542c37f1509 0x2aca5c3c14702a2 0x101c56a4ab38bbe) (w 0xef400b8b6d15ab 0x142c56b846f09ce 0x5a5cfc5df0a1a 0x2a0e2ef8a8315aa)) (q (w 0x2b5625e84c91f09 0x1a424bdc4c512f5 0x18040f781e70096 0x1a467198e2f0bbe) (w 0x41e038810702d9 0x1a74187826b12ad 0x32aa187c2db05b2 0x2bc2405c5a51016)))) (q (q (q (w 0x249c66c817d00b2 0x13042064957829a 0x110c2e78ed90a4e 0xc3c18e4af18d52) (w 0xc3400183930632 0x23462cf88d0861f 0x175a5d9c5a5179d 0x118c2eb4bef95c6)) (q (w 0x14447ad4bf18ba6 0x228481445118726 0xe4c42c88550fb2 0xcae19588ee9143) (w 0x9f25f9c46f1c65 0x9f635d832b0b7a 0xcae30186431f65 0x23d25fcc38b1de1))) (q (q (w 0x189405248f58122 0x19140fd82b508e2 0x1aea052c7d50c1a 0x2ff635a84718002) (w 0x2cfa600c2ff0bdd 0x18343f0869d014a 0x2961c981fb0c8a 0x2aaa3a9caa10ea5)) (q (w 0x16547064aab8d56 0x1d1c1e54c078b26 0x303e20589428e8f 0x3152609c60d1a1d) (w 0x31c260ec4e70aea 0x1ab46de4c1f85ca 0x308e13e8a369843 0x308e6118b771421))))) (q (q (q (q (w 0x36f4221800b2095 0x36f2613c5df1286 0x374c4dd4c298816 0x1cbc32b8b229377) (w 0x30ae0ed87549647 0x30ce5db86b11989 0x30e60a881471071 0x30f62738575151d)) (q (w 0x13ec26e84df1c19 0x16940ae4c418a02 0x30b661689f29887 0x31260a384ed1a11) (w 0x2572627c4cb1d1d 0x17d2325c6270c96 0x23a2324c64903ee 0x313418c4c5f8b1e))) (q (q (w 0x146a626ca5914a6 0x4e426d88e91162 0xf6e1ed850c9163 0x75c64c81e11dd5) (w 0x1ea41188f8f03e6 0x26e20f0c07b16c2 0x2c6c4bf49b98ada 0x1a8c5538d4092ff)) (q (w 0x2512553c2ad0d42 0x38cc5b6827f08ca 0x136c27b49459dd6 0x1a6c5bd4b1b8ac2) (w 0x12446de4b7b9082 0x3d41af86b28923 0x32540f0887086bf 0xad42568e410c86)))) (q (q (q (w 0x356c7bf4c658c22 0x1b0c44e80fb14b6 0x168473840fb90c2 0x2f2c5cb4861880a) (w 0xe945514c7184ca 0x171c22c86dc9547 0x16fc01344598aca 0x16fe1c8876c804f)) (q (w 0x33da36ec5650f7d 0x3f9c5fa476d850a 0x40da36bc5df0dae 0x25fc4c44135826a) (w 0x25fe24a899e8f7f 0x2faa4c4c10f1d81 0x177c714445b88b6 0xb641cb87b2933f))) (q (q (w 0x1ce458346cb8d96 0x5e404a834a8f67 0xe447d34b0782ee 0x1e6c3ba81151a72) (w 0xae01581dd0f3a 0x378c241867117d9 0x225c5228709075a 0x2b943e68a790fce)) (q (w 0x16cc69d41158f86 0x1084639867a83bb 0x1e6e6638c8c8eeb 0x334c7bc81190ae5) (w 0x15ec1ed479d89ca 0x2fae0a88baa87b7 0x385a16dc2db1659 0x50c2b94b2d810e)))))) (q (q (q (q (q (w 0x263a63dcb2d18e7 0xf4c5928b49007e 0x322e32b8aee9907 0x1fda297c52f1595) (w 0x16b44ad47f788ba 0xdfc2b68b1e9597 0xff61fe84329923 0x27ba649ce6b18dd)) (q (w 0x5642b94c9d8bfa 0x1541984ca182c2 0x166c73b4ca580ae 0x203e40787be9953) (w 0x11225e4c5611791 0x4244f44cad8066 0x159e2b388fa996b 0x2f3c4ca8c7711f5))) (q (q (w 0x172c26685cd0816 0x22cc2aa80d51286 0x1d9c1078239037a 0x24844d387410d86) (w 0x1fbc12983410d6a 0x78c2f282791fce 0x1efc2ef88ab134a 0x2702107c6bb0686)) (q (w 0xd0410785559d66 0xf64320420f8d76 0x172e2ef8eeb0bca 0x155635d85550681) (w 0x2f3c3d08bd1132d 0x39543e68b27112e 0x142407c8e6905f2 0x2484001857509ce)))) (q (q (q (w 0x190c0eb89a1133a 0x177c3018cb104ba 0x1ad43a082351932 0x1aec1a187bf06e6) (w 0x15544d389a50d86 0x378c58e82f89157 0x2c1431280f918ef 0x1b0c4558fdf0c76)) (q (w 0x1ad44d2874106e6 0x15544d383430f7e 0x180c64c849303ae 0x9a42ef86bb046a) (w 0x172a455c6bb068e 0x1aec1a388ab04d2 0x6d447d48ab841e 0x270639b89c0997f))) (q (q (w 0x3bac2f2846b0c82 0x83c1a086b50bbe 0x270435a4cc18d76 0x265a4e0c6bb0682) (w 0x225c3d08bd11886 0xdcc36182f90f9a 0x190c4e089a50e82 0x75c0f482350c06)) (q (w 0x22ac4ca8ff51982 0x177c4d08555134e 0x1ad44ce89210006 0x1aec1a187bf068e) (w 0x29e478189968aab 0xbc442487c30812 0x326435982d105ce 0x75c11a86d709ce))))) (q (q (q (q (w 0x26542f2863b0c26 0x2ffc321867f0cb2 0x26944cc83731c56 0x1cd439d8bf5134e) (w 0x1efc10785550e5e 0x24842ef83430682 0x172a107c6bb0d6a 0x1f1c4ca423583e2)) (q (w 0x3f7a173c9a50f7e 0x4c24843418da2 0x2db460183d305d2 0x95c1a0844709ce) (w 0xd0638c87110bbe 0x8d4320846f08fd 0xdbc17383411a92 0x38ac10786b50e82))) (q (q (w 0x1d72173c9990bbe 0x3c0c0eb889d0ace 0x1cbc33f89a70bca 0x38ac321837305ce) (w 0x265c35a85df1332 0xd22173c9a50f7e 0xb9c2de83418002 0xb9e10786bb0d6a)) (q (w 0x3d5c17f8b9f1c65 0x1aec2ef85ef07a6 0xbac8168b388923 0x2eaa173c2e70d76) (w 0x21f22aac4091542 0x3bc7ef86e915ae 0x155453d89211092 0x159e2ef820f09ca)))) (q (q (q (w 0x177c2b387f31895 0x266410c87668acf 0x26843208c6504a6 0x1794775846b12b2) (w 0x1aec1758b390bbe 0x83c173843f1326 0x19fc71589988da3 0x300a36bc5df0e76)) (q (w 0x95c073866905d2 0x1b5c32086d104a6 0x17942358fdf09d6 0x101400686b51dd6) (w 0x83c2ef800b1b7a 0x1d7443746d185ce 0xad41b985611e22 0x26544d287671332))) (q (q (w 0x18443df81d70ace 0x7b46a486d71342 0x256435a86d103de 0x190c173843f1326) (w 0x177c0058dbd1c16 0x2dd433b48ab841e 0x33c45982b700f2 0x190c4558299054a)) (q (w 0x189401d803503ae 0x264c4ac89a10c22 0x190423282e7087e 0x7b46a486b50dae) (w 0x1b440f785df041e 0xec71583408077 0x1ad42ef86d103de 0x212201dc20f0d76))))))) (q (q (q (q (q (q (w 0x180c4cc82151b3e 0xb9c2ef8e2b01ce 0x215bc03b041e 0x1ad4368c7410b7a) (w 0x1b5e35d820f0692 0x1ad4490871702b9 0xade17382b70076 0x1b5c2048d9f0061)) (q (w 0x1ad415b8c270e82 0x10fc336803b0ace 0x2ce2018c20f05ce 0x1cec4cc8cbf0f8e) (w 0x159c4ca80311342 0x1aec35a89a505ce 0xba40e84031942e 0x19a41298d488077))) (q (q (w 0xade3a28888841f 0xf842f281ef1a91 0x102c2218b6d0c82 0x180c3008253042a) (w 0x237a173c5df01ce 0x17f4466456798d2 0x2dfc1ef8bf28daf 0x15cc3a2c5df08fe)) (q (w 0x302a444c5df18ae 0x13bc72a44f589ea 0x3cea490c6d31157 0xe7463881f101e2) (w 0xf3c7198eeb0c7a 0xdbc09989210036 0x3c617280d90bbe 0x31c2490c6411a91)))) (q (q (q (w 0xca454d49598266 0x285e63580309383 0x35d417284ed1ca9 0x320a5bac5df0506) (w 0x2c6074b7f89ce 0x2db413f81f10886 0x2e7e2ef8e331dd6 0x378c30881e11121)) (q (w 0x1a747b14bab856a 0xdcc15a8bab1f1e 0x31da5d5c7bf0c22 0x401c1b98bf38d86) (w 0x2fd63df89ef146a 0x2fce1b9810917e5 0x9f45d589d313c6 0xa5c03b4bab8f7e))) (q (q (w 0x184436f88970f5e 0x23c446e8b950d86 0x2db42328be31756 0x3a7413e8bf50bbe) (w 0x9fc0f887f3006a 0x38cc3128eeb03ae 0x25ca03bc0d918d2 0x1dc469896117e6)) (q (w 0x31a435a874104fa 0x1fcc0eb86250f7e 0x364719827f03e2 0x1cdc13840779dd6) (w 0x2e560de88be8fe7 0x1fcc47184d3019e 0x9947b58cbb054a 0x4436784eb172e))))) (q (q (q (q (w 0x31a407285df0c72 0x7c401a8e9d17c6 0x3bac06c8e3304fe 0x148c1994b97880a) (w 0x31c41ce85210d62 0x2e5c03b86ff0266 0x3bac13f80e50bbe 0xca429640779c66)) (q (w 0x181435a86bb0e2e 0x238a099c5df0c02 0x270435d439d972a 0x181430081331286) (w 0x248203bc5df00ee 0x11543a0413384a6 0xf74008452183a2 0x238c06a8b949383))) (q (q (w 0x352412b86d90e6e 0x13b423586b31d12 0x15cc1f080a10096 0x1484374803d1382) (w 0xa0c35a86bb0646 0x57c03b80d918d2 0x10146f086031ade 0x32c201ec5df0c02)) (q (w 0x2dd412981850e22 0x3642ef85e51a92 0x215c789404b8d6a 0x6161298cb08143) (w 0x1cdc75989211286 0x2a6c025846b0142 0x1dc0af803d0d6a 0xc450b80d90bbe)))) (q (q (q (w 0x1acc07a81b0807b 0xc9424b84991112 0x19a417e8e3b0646 0x94c12b8cb10ece) (w 0x177c39b89210097 0x1de35a80d90d76 0x1da050c2690e81 0x12c6a4407788d6)) (q (w 0x177c050873700ee 0x36463486bb0d6a 0x12c3988bb88097 0x4ca025c6b518d2) (w 0x3c40508cb10e6e 0x102c1e783d70776 0xca464c849300c2 0x39406c85df0096))) (q (q (w 0x12e35d86b518d2 0x13c421d8959173d 0x2db43a2844708ca 0xd400680e50bbe) (w 0x364719827f03e2 0x4a407b40779dd6 0x6c2778e550a9e 0xf3c1eb83fb0776)) (q (w 0x412a050c0e507a6 0x1acc44484f1001a 0x112c49082570db2 0xc8c050840b0886) (w 0x18046f082170652 0x9a403b804b0c06 0x3642ef8c690d76 0x1de13e8a108097)))))) (q (q (q (q (q (w 0x27da050c881117d 0xd6447040d9804a 0x285c01e804a81e3 0x6cc46f403d8062) (w 0x31a45dc404b9206 0x285c018803d1d7e 0x2a82018c0311a62 0x1684554852d0d5a)) (q (w 0x94482403d880a 0x29a446240f79206 0x51404581408253 0x4ce0bc817f1c42) (w 0x181a0a2c0971849 0x20f2141c659080a 0x1a0c6e742fd99ca 0xa7c02b83238872))) (q (q (w 0xc41868c991b7a 0xb4c4b6429f8bbe 0xb4c4c58a04864b 0xca60188c590f7e) (w 0x190221cc3e1131d 0x11ac33f8c27030a 0xbc40eb8eeb0bca 0x13cc18686b506e6)) (q (w 0x1b6c018821f05a6 0x30220c2caef0bbe 0x19fc71983730782 0x284c2b08aef0d6a) (w 0x225c3e58af71d7e 0x19e224bc1850f9a 0x33c67e88cb0962 0x119477581f1006a)))) (q (q (q (w 0x3524239862508d6 0x94c14c82a51242 0x28d46138cb10c22 0x6143e48873092e) (w 0x1b6c2ef8aef0c86 0x278c2798031061a 0xea0c2c21f05d6 0x18e44a78d4f001a)) (q (w 0x94c12e86631a92 0x110c4ba403b8bbe 0x177c65886691b7a 0xa9439a82b6854b) (w 0xc41868aef0076 0x61451d832909e6 0x9f201dc2eb043e 0x232a0c2c75b1c86))) (q (q (w 0x6fc81c42a5837a 0x284a01dc03b12e6 0xc4169803b030a 0x61675f8a128077) (w 0x1efa01dc03b18b5 0x82419142b7898a 0x1aec21f8ab3085e 0xec1ff8aef0d6a)) (q (w 0xee018830d0652 0x3d0c28681230691 0x27d413985ee8647 0xdc17e43298076) (w 0xd1475b850885fb 0x24d476e85d0885f 0x3ad40de83e31196 0x1ab427388f100f6))))) (q (q (q (q (w 0x14242178a0509b2 0x9cc018830d0f72 0x25cc19489e30c22 0x27d475f8a35151a) (w 0x2ea43c7442f8076 0x3c5c1e082eb085e 0x1d6c1a0442f8076 0xc3410f86bb0d6a)) (q (w 0x10bc78b85bd0062 0x1e7c5a98186892f 0x80c27187870e9e 0xe34039806d0f46) (w 0x5b418d81b30722 0x2ecc502813910fe 0x29645298783112e 0xbcc3e187cb0f9a))) (q (q (w 0x1d6c4788a3b06e6 0x3e424b897318f2 0x255418680030bda 0xca44f1803b13ea) (w 0x10bc3df82d31e2e 0x16a4334406d8062 0xa9449a85d106a2 0xbf447881391a8e)) (q (w 0x281401882d318f2 0x13a435684d90f72 0x10bc3df850909ce 0x27d478b8ebf00da) (w 0xd0435a406d8076 0x10bc3ad806d0d76 0xc41868f170b7a 0x232c0de88f080db)))) (q (q (q (w 0x339417480cf068a 0xc41868dbd0026 0x23c406782a480e7 0x39540398c790472) (w 0x19a46d68c990932 0x95c13c8dcf1962 0x1bbc3f7864104a6 0x177c57786bb0bca)) (q (w 0xec4fa850304e6 0x1792036c06d08d2 0x9cc2ef8aef0cfe 0x1ad403686b50076) (w 0xee01d82731dd6 0xaa036cc7302f1 0x572015c7d90562 0xd1c5e140738b6e))) (q (q (w 0x7cc53c832a819f 0x1b0c5dd8b2f1116 0x66c01582f082db 0xb4c3f687cd075a) (w 0x1f8c3138a6c8057 0x229440986df1d5a 0x1ab40b6802b112e 0xc3400185ed09b2)) (q (w 0xe4c0cb86c305a6 0x144c6e8402b86e6 0x222c2ed87d910f6 0x2eec0b689af112e) (w 0xb4c01585090aa6 0xe4c0cb80f90d86 0x386a015c7bf06e6 0x2aa43dc8c670aea)))))))) (q (q (q (q (q (q (w 0x3e401588e109ca 0xec1b98393032e 0x1cdc39888eb00ee 0x33c4718ebf0d6a) (w 0xd0c47388df0f7e 0xae10f8031068e 0x6c2067c1c11175 0xac35d418786be)) (q (w 0x80e54687be8057 0x65a11cc1bb01ed 0x13d43a642a58726 0xa3217ec56106e6) (w 0x2eb417a804d809a 0xe4c3ec87cd1ba2 0xb4782428d85a6 0x22741b98aad1cf2))) (q (q (w 0xc340018ecb1b92 0x80a016c56109b6 0x23bc26d88cd17be 0xc463c838511c2) (w 0x3742101c02b09e6 0x161c097870d0fa6 0xca61c985270a56 0xaa146c28d1149)) (q (w 0x2f6403b432b9712 0xac19588e30eb6 0xc454687bf05a6 0xec2ef816c8657) (w 0x1efc1b982d31d66 0xd061958031151a 0x225c3ec804d1ba1 0xdcc1c98d2f1776)))) (q (q (q (w 0xc64026831686a3 0xe163ec804d85a6 0xcac1b9874d112e 0x80c2878a8d0f7e) (w 0x24ba217c0310056 0x189434d83851042 0x1d342178ff70dc2 0x2a343df832b06e6)) (q (w 0xc401582030a1e 0x189434d892e870b 0x208444b8ff70dc2 0x99c74f442f86e6) (w 0x3bac2f2846b0c82 0x1f3417881d70bbe 0xe441c68b23085e 0xd4401d83850716))) (q (q (w 0x1d34088834111c6 0x143c10f86db06e6 0x1efc01582d30406 0xcac4738031151a) (w 0x4bc0f98db28057 0x23ba101cdd1175a 0xae63c802b07e2 0x279a195c1510ae5)) (q (w 0x2d5c2e540d981b2 0x39c301825303e6 0x29e43d487090c86 0x177c18687e50fd2) (w 0x23743088b990062 0xec24883930d86 0x23bc35d8eb30692 0x3afc47582b50eb6))))) (q (q (q (q (w 0x234c0038031061a 0x32c414f43418056 0x177c018830d01ce 0x3acc01d43518d6a) (w 0x237c01888cd1372 0xac46982b50682 0x2fb21a0c8e311de 0x23aa1c2ca970496)) (q (w 0xd0647183411d7e 0xc18c82db0639 0x1d6c1a042db861a 0x19a4073434191c6) (w 0xe4c01d43f184a6 0x3ae43df442f8062 0x3dbc7b88c98892f 0x1ad4394847089b3))) (q (q (w 0x10be1a0842f08e3 0xd02277c379120d 0x19b45df44f588e2 0x3ea2289c4f50db6) (w 0x120c1c2452185a6 0x3ab4384853108be 0x22945dd86df070b 0x13143df8521112e)) (q (w 0xd0418680030bda 0xac4b28a09085e 0x13d401d86c30062 0x1efa22fc4ef0a26) (w 0x3b8a277c4c50ed6 0xb44751451380ce 0x2e1c6e883190f7e 0x18e47194531825e)))) (q (q (q (w 0x256c65189c11e26 0x27341018531080a 0xc426286b50f7e 0x3c8438642038bbe) (w 0x1314032453183e6 0x161c2988bac8a9f 0x27dc26282030f7e 0x296401d85df0a9e)) (q (w 0xad41d687e514f2 0x259427780ed141a 0x13d422f80770062 0x10bc1a080070056) (w 0x6c48c81c48407 0x15fc2be8011002e 0x354c1c28de2885f 0x148444b88a51776))) (q (q (w 0xdcc18680030d86 0xcae1958ca2870b 0x80c22fc75b17f9 0x2fac1dc42038682) (w 0x1ee47238e610232 0x324c3df434189ca 0x177c262894489df 0x14c612b82e889eb)) (q (w 0xcae19581471945 0x3dba2a7c14d1aad 0x444a7460784ba 0x1ba407483b88cf3) (w 0x1ee423f855514f6 0xc418684e51c8e 0x10fa074c5df0056 0x80a3a7c031061a)))))) (q (q (q (q (q (w 0x1a1406a476b9676 0x390467886b5012e 0xac018830d0bbe 0x1a163b5842b0406) (w 0x35414b82791d11 0x39046788097098a 0xac018830d0bbe 0x1dac21586850406)) (q (w 0x1a161c98384852f 0x13140d0867f0fdd 0xac72085df0d6a 0x1dac36d82970406) (w 0x8d4298835c8343 0x131435a867f0e82 0xc3477585e507c2 0x177c2de802b0062))) (q (q (w 0x8d600982031c82 0xec3e18a791d95 0xd74169837305e2 0x7ac17487bf0872) (w 0xac018830d04ae 0x4c1018e410bbe 0x13140f8429783ae 0xac11a82970873)) (q (w 0x414460142978db6 0xac21c45318cc2 0x1c7438d84d88873 0x18ec2788e550db2) (w 0x95c31e81eb05d2 0x177c018830d0872 0x110c00982031c82 0x2fa47754257888e)))) (q (q (q (w 0x33c414b82570873 0x1b6c0158031061a 0x80c72085df0ed6 0xa5e6728d0684af) (w 0xd7c1dc81430361 0x1d0438b87110e32 0x3bac2f285ef0cfe 0x1c2de8031061a)) (q (w 0x1ad41018e410bbe 0x1c640d8435f898a 0x254c01d818d0b62 0x38cc53c83cf1d96) (w 0x50c178827f0f86 0xfec1dd81d703e2 0xa5c6de8a5f06be 0x13143df82d306e6))) (q (q (w 0xc418682570d6a 0x1dac36d80070056 0x6361018e410bbe 0x63400588f519e1) (w 0xc418685df1c82 0x6843b582030056 0x14841908e8a831b 0xb4c18680030fb2)) (q (w 0x390434186b48343 0x16c0c341b18406 0x2a8438b87110e32 0x10b43a08c991b7a) (w 0x13d435a84c507a6 0x390424681b109a6 0xc4186818d0bbe 0x1b6c10185bd0056))))) (q (w 0x61e1018c750ed6 0xe2c1c98b230075 0x1b20c6c2030062 0x2efa036ce19177a) (w 0x1c10185bd00e6 0xd8c1870db6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9482761497894420947040),(1,1491011),(2,1153060609606950973),(3,1335320),(4,51509329287318229683920247373133037572),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(16,1013430876330508438),(18,16979255381),(19,3657466509564528247292545026968602363369668674),(20,2292184663154700393794777030926374),(21,136904701190168),(22,38388006895679902000275484),(24,16711999542),(28,7674638250120938848389),(29,139654688727166),(30,8523409190181364220072),(36,1121520012474957848),(37,14228324436),(38,767548819398283230912360677397),(39,15503483006),(40,76473745605086036437499958),(50,9372085527155850346583),(53,11275083816),(54,8855265917228092129425),(57,1148544913002217604),(59,138555176222816),(80,554640663098807092004669390889),(81,123709756711120),(82,572019281995685929),(84,7932955736241568268441),(87,112162870763652),(88,255041944849045820856086970372),(89,1080990367828746281),(93,8523413693230765957263),(94,123708950913159),(95,124809201172684),(97,1842025026031910928),(99,4685743240939995267092),(103,116557897015380),(104,7674777891948037767313),(107,1639371844329447468),(108,1139533865390080096),(109,38388006895679902000422967),(111,1270064574820999191),(112,12544200348019135275027),(113,72846082598948770449334408),(114,1966243),(115,8781690634856698331304),(116,75264155657682849755316248),(117,1017913033534840980),(118,16980582641),(119,69823546725040148368744580),(120,14362542166),(121,4612172453919945277469),(122,117661972979867),(123,139102583947292),(125,67133782264491003214312282731416559692),(131,10330559509787341668357),(137,15717068780756244143063044),(138,3445638017387039262688155848982772375653621804),(147,1396198906136027189),(148,8855396523266553020432),(149,116560313360519),(150,11400551742402673942569),(152,76473745587104629921317032),(153,6789226061979496620145),(154,10330505474288394600455),(160,80273342496881),(162,1121506820416020625),(167,824242854582845526),(174,1040453574143000708),(181,122060220809351),(182,571996607144689908808975573042),(183,25692699261630871540932613),(193,257519336601526065335468851208),(194,1144051210724032608),(195,1121523315170582552),(196,77078356133924276428005582),(198,1121528813869064216),(200,140204712927451),(201,74960116002953724585811990),(202,2804229396311381688324),(203,314474553079592963810383011860),(204,1441185968840482837),(206,7342659925882862485639),(207,16644243553),(208,71946615422696261450314445896686911492),(211,9150274191577006022788),(216,9187559539620378026008),(226,9335034403677772824780),(227,1040449724912705683),(228,4685720721842011086868),(229,2031840),(230,1153054010859307153),(232,1139534965237276850),(233,2211045119104011747347490360803356),(234,9408979012007419895970),(238,1148554259388358860),(239,1747425245675167748),(240,127247965378616271093178393),(248,810742502202318980),(252,139104865665236),(257,136904700592152),(258,15435874329),(261,16644833432),(263,628946084324756698403102425256),(265,9335070434673412186245),(268,819750800968704134),(269,1035923583082487942),(270,1035927981732978822),(272,1148557009174143191),(274,10920981455021548027940),(277,8486484173537817460935),(278,1013431976714674321),(279,38387564205347329960124464),(282,41875732759206120008487822300116189208),(283,1144051204818452534),(284,139102583947361),(285,127007083323527),(294,1017926229218066568),(296,1769972931565568044),(298,114860497212371975625351241),(300,314474552969101674194794111049),(301,1933475),(303,12215058486),(304,1139510223473844372),(305,1130507972356915350),(306,102266259734690),(308,2072728),(309,14020966716627682312237),(310,11363685274753373192237),(312,1153060607929049303),(313,139649050722388),(315,129756667912356),(317,26297162171439285639913479),(318,138555177050236),(321,1085494518219399334),(323,16980148387),(324,14094753694022032130095),(326,948300456660596871935522275352),(327,1148536116372553878),(328,100617461899397),(329,77078282337941328869294242),(330,16644177949),(331,1040455772696813703),(335,636377956169786026276125458600),(336,8191322727319388422278),(337,1144046262788145343),(338,38388006967722650617946132),(342,31133049917338539434254358),(347,16711360564),(349,123616797346970017514979344),(350,103064763508823717417771046),(352,1085481873097220241),(355,99136086636478846428848196),(359,14647097636781151133702),(365,767554863178799545422083964932),(371,5111761503278687556086030524661928),(372,837769598330101906),(374,77380661434356521609183406),(379,37782326446705681499455508),(382,1878069770600489013),(384,633902378470167534939766292628),(391,63144820938417884861338463624692416516),(392,84122774044726),(393,3657476037802967013552518815928230494878187526),(399,2109625640725028670359478737354774),(401,544758000001935724834412888197),(402,1387177408398270484),(404,64987511328579828742283317),(405,72544072572557129944342660),(410,1076480171736342663),(416,8523386672183629856921),(422,689133216293068933),(423,105016045502636),(424,76775977105068577602781352),(425,130870721258093759498174490),(426,116556621840445),(428,14362001433),(429,1148544913740849359),(430,631421661876679606973020651655),(432,1396185707164614678),(435,1148550411231879313),(438,1711436584052023325),(439,140204444541135),(442,15033630744),(445,11363433064927097757716),(448,14020088508101261893661),(450,5111481694673263826455454894432297),(460,11437553313092724973609),(461,105015642783906),(462,123155504037984),(463,140200551743650),(464,824256600089084054),(468,2576175536713622981926657091674158),(471,684627416702812257),(472,6247192628587318973648626002313222),(473,119998505593084561550655492),(474,421967749017621098016838501415330152333316),(475,26374619235),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(484,255041945254959779763485745174),(485,812186592599899355134134648836),(486,1000287590490664064107285938198),(493,1013427027905249413),(496,954875284611965060),(501,11363757328498919055401),(504,628946084029563746230748946600),(507,828762948898046100),(510,936862535437025415),(517,963883583378350214),(518,1035941177416278150),(519,1035945575462789254),(520,1035945575865442438),(524,18777455038867376406279992088407121925),(527,136354543165644),(530,7859236312291940171911),(531,1148557009375371469),(533,936832844864520327),(535,9335065932723857768561),(540,127008761290916),(542,548888),(543,1040449724912943272),(544,15053020595190753755202),(546,923326993851793540),(548,932334193106534532),(550,1121523314164293729),(551,986377388634980484),(552,65894242622850078675615876),(554,123709756727446),(556,114860939934234693262360653),(557,1711436586065436741),(559,136904298405984),(563,123709957972109),(568,140204443902048),(569,15503827085),(570,11806479219254102499369),(573,13577312604388730724400),(575,124259579633797),(576,828746454008889398),(578,4575283464424686731308),(579,4685981958111276752969),(581,140752589652175),(583,117110337872005),(584,76171514154718970764501154),(587,140754199715892),(591,12987079838376689000521),(593,1148554809278111897),(597,1035883995092918293),(601,1085485721992159433),(604,932355635596632200),(610,16711590041),(617,8855455092055700259016),(624,12618144960200965808201),(631,64987621964039613358063668),(632,981902380739747986),(636,1139547605123727384),(648,2576138397908276694651119686049814),(649,84122706026505),(655,1139528917520589001),(656,15975159623998408925225),(658,828761849185075333),(663,38388006895661207014055961),(664,5213210689800355978559765790163106),(665,77078356174462170967818414),(666,100059652210741),(667,1387155418165714973),(668,1035942826683719814),(669,7748766872050630666602952947908646),(670,103669226418631032005124134),(673,132506654974148),(675,1139528367697362984),(676,8892371094902989766861),(677,123709756727431),(678,1139543211977023664),(679,118211393142937),(680,8486502191235465855176),(682,69823804979455532377374855),(685,14227767321),(687,32039670540121858879045636),(691,1121512867729408024),(696,1148541614467752086),(697,131951194325124),(709,119688342092277903713206338),(712,127008022798471),(715,311992929976338370547801489474),(716,990910129817165977),(735,14352044305545041469484),(736,1335393),(738,999912929481638033),(741,9298240004068071538852),(750,1013423728363749521),(752,8744644003431160627348),(760,1013422629590696072),(765,120960709206217),(766,68725181423645),(771,8191336262859966767239),(777,127007888580741),(781,7181353014),(782,4686036006804967055413),(783,69517404073944176476626992),(784,76170591758968490735272132),(785,1139534415614607388),(789,122060220711091),(790,1121528813467394229),(792,8523382168584002486419),(793,72543888064565304504762502),(795,77380587593335930254500013),(797,1062973771504853198),(800,1135039063399170220),(804,108203030288100962167283753),(805,32702493085679603648086193128502408789881203933228),(809,13503521126143398363182),(810,13503584177088541343790),(814,1148557009375387855),(818,9372026984761090752713),(819,1080995317645164718),(820,1144046262788145326),(821,1144045712428351662),(823,14020088513050473570349),(825,38388006882169101574660118),(828,5132009244515909125481138698485928),(830,911223011752229737491532685329),(834,623960167806794900689893367849),(837,1013420430231478408),(839,38388006895679900456771609),(840,72846562344937013403631797),(842,9408924972110761820336),(843,68010121088617062100770900),(850,950363987262095510),(869,15385156547615750807578),(872,77682855991273380329758873),(875,684615868541739032),(876,1144052860663316666),(878,973058653721318497156032217154),(884,119861063303365),(885,4612077878327770497053),(886,77078245453459833969107097),(896,89462466222551896017911816),(897,8523409190179820552345),(898,262470492369558262365773406226),(901,4685909891718528278550),(903,117112150016197),(905,279805582297442758076450619465),(912,1153061709319626942),(927,2535563671855448907461402672087084),(929,1148557009912447183),(930,1135039062996590725),(931,54500457405776322641773450942004379652),(932,1769950938648330244),(933,1787965337157812228),(934,4612100396326377136148),(935,1121523315238314152),(936,1823994134176776196),(937,72241841135663475529793704),(938,1842008532686258180),(939,76171182036763894597722162),(940,15385147558008749203476),(941,16980582625),(942,15385147558008749203492),(943,8191322731717166416004),(944,4686035998007800537158),(945,1540300897656692758),(947,9187559539626619551910),(948,309519165997544756919495245870),(949,136904701050904),(950,15905955972),(951,31435871731117794429165575),(952,25388475337673277540712452),(953,12618036865012607426579),(954,500950147141244817284760284631219472728112),(956,122059146608775),(957,4685981958111478079561),(962,1017930077441392789),(964,139104395993301),(965,1445725307562344510),(966,3350811),(970,3318049),(971,1139543211171717268),(972,33854018585804027250196524),(973,945894393560867997995703713862),(974,76473413541208803838730374),(976,1711436586065731629),(980,3449129),(981,3481897),(982,10957834394281592782856),(983,3547433),(984,589386673542727774707744133008072867201028),(985,9335137992517187403981),(986,1783483730447679532),(987,1819512527668027438),(988,120960709206164),(989,257509664014224383754369138696),(990,14352044320389790793794),(991,1474612),(992,139102919499972),(994,93697396390427831495442470),(995,819723857362862133),(998,3547445),(999,16912982191),(1004,3547447),(1005,8855396506223854534768),(1006,14942340130748496445506),(1007,1135043459767762994),(1008,314473646274736963220564008998),(1009,26643054691),(1014,3547457),(1015,138554573168781),(1016,129756533653668),(1017,1139547610023682263),(1018,1148550411634614491),(1019,4132561604457372418052),(1021,2576128491667288936085707345477676),(1024,65894242622850079749456006),(1025,279805582112943788293202976836),(1026,2941257),(1027,1121528813467394201),(1028,27381252195),(1029,140752589611213),(1030,14610298737421724516418),(1031,959367336816746548),(1032,1143998428126150782),(1034,1135039062661013700),(1036,76775645023140106882039943),(1037,524924964663896920307452592181),(1039,2031641),(1041,113260906021007),(1043,140203706269883),(1045,31435871731111196889522201),(1047,959382182840967301),(1048,900800198816596040),(1049,954843394345042004),(1050,119688268305299409180672066),(1051,1387177408666705956),(1052,1134987379439861884),(1053,12618036865013211799574),(1054,1143994578694602878),(1057,3514721),(1058,8080633278769633886343),(1059,963850593599782998),(1060,819735405523927094),(1061,7896021699202881994838),(1062,684627416702812184),(1063,2941225),(1065,3449191),(1066,3481959),(1067,14698602646),(1069,810731505945059460),(1072,8523409190181364228249),(1076,1008886589873487968),(1081,3481969),(1082,7895895594564756512854),(1085,1860053722890649650),(1086,571994192466255513928947007620),(1089,309519165997544756919897989124),(1090,9445881515601102094555),(1091,114855812059160868717305916),(1094,11275534376),(1095,16911933493),(1100,76776087835077566113988807),(1101,51177427936563469212387987540404125700),(1104,1616862092596797462),(1109,1126026915133931667),(1110,51177427936563469212387987541813526534),(1111,12618036865012607639574),(1112,1416267480067650630026432671612520660537311257),(1114,3800421132487614603289),(1115,1085491219550249096),(1121,981897982155816976),(1127,1153060607123661005),(1128,140752589643989),(1130,126454038577249),(1132,314474552710761668426156384304),(1133,136354073264332),(1140,4686035996358532849689),(1145,37783470270965980770877486),(1148,136904298405940),(1151,1085491218744549509),(1158,824258247879999636),(1163,1148557009912176828),(1165,14093884491596093415511),(1166,25388807397082652290990086),(1167,2535516627715661598327391855517716),(1169,14647106643980540108804),(1170,14020088513048997437500),(1171,123709488152729),(1172,14295834787),(1173,1711436584522055740),(1174,126458870415385),(1176,1153054011731747021),(1177,1035946125218201747),(1179,4612068869479248314397),(1181,860288146155643045),(1182,69822771813145524778877060),(1183,99135717629532080812924953),(1184,66498779207020608142491780),(1185,9372026980363782439110),(1187,37480722203628425615786028),(1188,1117016417478811854),(1189,138553499295951),(1191,626465972009548977187404972164),(1192,1085480223628624008),(1195,68010010381126072934875289),(1198,108202919607636519910301769),(1203,1144046262788145325),(1204,990911779084845262),(1205,115758705980227952252215369),(1208,38388006967746290587762729),(1211,126450682798133),(1212,114362699776135),(1213,1121506268646277172),(1214,9187433413538822389784),(1215,126457260597391),(1216,421967748591700400767235875257951832915972),(1217,102770058275970783923052564),(1218,38388006967746290587762736),(1219,20771337599837721755763337266649415684),(1220,11363757346091440709661),(1222,15503769763),(1223,1017921280006226052),(1224,17046683745),(1231,132506654777517),(1236,7859218297892692459652),(1237,123705259704344),(1238,8892344063958235422865),(1239,6641399892413900357687),(1241,9445818456959444811983),(1243,1040435979809603719),(1244,4686035991408582983709),(1245,421967749342211455522458759613479662010372),(1246,1085487370991116421),(1247,124826276857168573095288894),(1248,119860593467525),(1249,117111478493331),(1250,7674750865952830988453),(1252,136349240836228),(1253,33853944816841031409844268),(1255,905324692453400711),(1256,15435874401),(1269,76775681912113108325081253),(1270,981901280825409620),(1277,517249969381994377072934743620515988398126),(1278,1711436586065559581),(1285,2150098843603716468584700197396484),(1297,1396149973305188390),(1299,10330568516986596392967),(1300,132506655056079),(1301,1062973771169046661),(1303,905307647674294295),(1310,12618036868861838114889),(1311,12618036870511105556559),(1312,139104931807257),(1313,123709488275639),(1314,1720444885033271358),(1315,1540282755446382614),(1316,84627943648308485461057558),(1317,124826276812127629019258942),(1318,215423632351545000857203523588),(1319,11363577188362450542617),(1320,1148536116574019782),(1321,3383639),(1322,628933990896997336276363714585),(1323,255044061059611549399232200712),(1324,3383607),(1325,3416445),(1326,77379738971042149819809991),(1327,131401304367238),(1328,136349710737540),(1329,14093884496544566927422),(1330,1153061708313116883),(1331,77077507502626044510847176),(1333,7859209291242790887558),(1335,1116976829422428209),(1336,1013431976714641553),(1337,9445881522747390787746),(1338,1531274456680013844),(1339,140202162667673),(1340,3383679),(1341,1040455773166649551),(1342,1013428127551529110),(1343,959382182841196677),(1344,11437445226701668032534),(1345,1085494518420635783),(1346,11363757328498918924313),(1347,119859049816219),(1348,1148557009912430812),(1349,1067469668241768532),(1350,16711590057),(1351,990909030104211609),(1352,314474553079809160784370073648),(1353,31133234447846165530722324),(1354,14698602649),(1356,1148557009912299708),(1357,131406069620886),(1358,89464311009554755215458329),(1359,17114833145),(1360,8523413684433464918167),(1361,7261734054629468728253337029066822),(1362,8191322753158112985223),(1363,257522661221276443965124845590),(1364,1040455223410835663),(1365,1148555906038292630),(1366,3416405),(1367,4685981958111276490793),(1368,139104396001476),(1370,122060220833990),(1371,3449173),(1372,123709488251030),(1373,38387195238940657773371433),(1374,945851176566060885467527635054),(1375,101715093651496),(1376,1153054010859233485),(1377,123709488177287),(1378,1720444884831944759),(1379,9408852905719019782279),(1380,3137857),(1381,140202431144086),(1382,1992356458997280194564),(1383,2629943),(1384,13503584177088541483054),(1385,11363577185613537116185),(1386,8302016732800453058632),(1387,117111143178387),(1388,1116976830227316788),(1389,9187564039927511089359),(1390,262470492037476332793191841836),(1391,118210788794515),(1392,122609976647877),(1393,1153061706769506511),(1394,3416373),(1395,626465972009548977187404972179),(1396,8154397711225463046279),(1397,120960574726291),(1398,563009332753899549),(1400,633901168695811224612172914893),(1401,9187519004481194483847),(1402,1117016417277452433),(1403,3514709),(1404,140204713124024),(1405,132506654974153),(1406,8043748802220925706402),(1407,968391031363133587),(1408,3383655),(1409,1139543212849635536),(1410,123709353992340),(1411,74960116241681894742327441),(1412,38388006967746290453504048),(1413,140754602959056),(1414,42706561118663945064181780216429183112),(1415,1135030266232520913),(1416,72846562295392469364818062),(1417,15237506058024618049606),(1418,262472304688200871703109369872),(1419,115465033918152339079282710),(1420,98966248267911),(1421,12544348973408069525572),(1422,3121461),(1423,1391681012522254396),(1424,37783433282875301464145940),(1426,117112082866324),(1427,1157563659545469103),(1428,905307647808536721),(1429,1017931177758515355),(1430,110513267875975),(1431,38388006873147058443141158),(1432,1179745),(1433,15033171993),(1434,8855419053362740609158),(1435,15168315597),(1436,1121498015665127448),(1437,10201341976),(1438,314474553079800153585719427120),(1439,1396185707164614694),(1440,2531625),(1441,14227873876),(1442,262474421489152474352848510994),(1443,9445881507351677558937),(1444,124259109773476),(1445,1017933926738911410),(1446,1400688211777126460),(1447,37783433282875301464260644),(1448,1396163716931960851),(1450,140754199961753),(1452,9298239994171863146644),(1453,3449175),(1454,38388006850642805812437047),(1455,1724930340168548422),(1456,3449161),(1457,1153061709319880926),(1458,38387896201690914952200230),(1459,15385147574503101579341),(1460,3800421137435417001991),(1461,421967749342159458715783104809592705564676),(1462,1135039062660972740),(1463,684615869347373080),(1464,124826276857169123924820030),(1465,1139514621721690274),(1467,16912449633),(1468,487303126885849985666127053347903408390188),(1469,1589839394113216572),(1470,4868370109736605151514842136494226),(1471,8338914726746590183592),(1472,1387141674270367780),(1473,886458763716739102561779728391),(1474,12618144956902162448454),(1477,139103389196489),(1478,67103426737414140121596054),(1479,1396149973036736550),(1480,9371945888628964769934),(1481,108207052178212438181470291),(1485,3121495),(1486,3514711),(1488,7785431311701242953865),(1489,936859236566179973),(1490,1265559329550417942),(1491,12544222866021097775177),(1492,17046683673),(1494,1396185707164639270),(1495,968375087236694163),(1496,1945624866401779772),(1497,1013430876867567778),(1498,12544222866021097578525),(1499,959382179619610757),(1500,15033630816),(1501,1711437685778513980),(1504,1540282755446382662),(1505,1245281),(1506,1153054011731607725),(1507,2150190453584585897409895756611588),(1508,116556621946973),(1509,1148555905367113890),(1510,8191322759755786788996),(1511,999920077985456290),(1512,6267579042081335271672296522612780),(1513,13208440776058102145091),(1514,257515709381291302889053274120),(1515,34155733401264832295256072),(1517,1143983578141630485),(1518,886432171444276624983973494887),(1519,4612068869479382556701),(1520,114860497212360430753120276),(1521,98967322140813),(1522,563000536660877337),(1523,17046896766),(1525,1040449725516685447),(1526,277331515939624790701357154348),(1527,9445881507354227957967),(1528,140752589668557),(1531,99136086609449551411879943),(1532,1153061706366836799),(1533,1157565308677652505),(1535,563003285439946777),(1536,8523355139287777976469),(1537,9482775003198496850098),(1538,767599902602380218662916603942),(1539,2576128491667288976621953020477446),(1541,15385147558010427047996),(1542,1157562001888608368),(1544,1391682107537244198),(1545,111225861386506744732450857),(1546,3481929),(1547,140200014946457),(1548,1153061709319733421),(1549,900799097895395409),(1550,123709756711113),(1551,1121500773102067859),(1552,8523346130439054360710),(1553,2064508),(1554,136901479833736),(1555,5152356033651396646854040734843048),(1556,571996610354788228586070671494),(1557,123615100264526885496700934),(1558,1135023662652203101),(1559,13422567496),(1560,138546787393561),(1561,7859141737247776252037),(1562,140203706245310),(1563,139646432944181),(1564,9298127371192272715900),(1565,136901479833748),(1566,1013430326977274009),(1567,819708464737198134),(1568,841831266642862133021270769670),(1570,117112081981461),(1571,122060220833942),(1572,1148541614467260563),(1573,124259109470341),(1574,15237402456538739040278),(1575,140203907621065),(1576,120960574455941),(1577,117111948648584),(1578,120960574963913),(1582,15790975927630359339028),(1583,4686035998007800291353),(1584,122055791108238),(1585,4686035991410395086877),(1586,75264155175732809044402201),(1587,117112082899092),(1588,16711606425),(1590,7674534665130284777605),(1591,118211795779732),(1594,14362091606),(1596,16711491737),(1597,8855342480071024894084),(1598,4612235505416387600413),(1599,89464347903039054343880729),(1600,89464679944432381115809817),(1602,9445872477612233072813),(1603,4686035991410394767380),(1604,38388006841633956014825492),(1605,1148554810352263294),(1606,14093884496544566927454),(1607,12544348966810663755796),(1608,11400650854581838192669),(1610,13577312605488242360361),(1611,136905372737720),(1612,15503769766),(1613,12581147876616525348872),(1614,8855391987228580683805),(1615,123709756727494),(1616,1080982120351064196),(1617,8523395679379461947524),(1618,855785096552194183),(1619,1153061709319774398),(1620,77380144799410672321093833),(1621,140752589611216),(1622,7637681711578803675270),(1623,633901470742785174533928779980),(1625,1148555359436914863),(1626,8486457093106046279701),(1627,279807698323500495343442247728),(1628,9150670551779823460556),(1630,1441214007326769193),(1633,101166278189191),(1636,14020088513048594579485),(1637,16107962480),(1639,140752589553759),(1640,140752588628049),(1641,1139534415078768788),(1642,1153054010859249871),(1644,101165338640517),(1646,1139547060267884750),(1647,124257968619629),(1649,12544902944752088555602),(1650,127008760733831),(1652,959382182505652377),(1654,1022420481855627428),(1655,2031713),(1656,591805162583386717836973244550),(1657,1022418282630906004),(1658,968391031027835033),(1664,108202919607636519171989542),(1668,1148541614467727510),(1670,63477898356985088577031112086896042078),(1672,131951059410985),(1677,38388006850642804537008153),(1679,132506319429833),(1680,140752589652063),(1681,12544348966810663952413),(1682,15973802182),(1684,101167351931028),(1685,1720444885033402430),(1686,93701196901639459355156502),(1687,4686035998005652791334),(1691,4685909891719534927894),(1692,1396163717401862163),(1694,999903580948406407),(1696,108202698242201285109932073),(1697,17614218290707897049534109230584750124),(1698,7674777890300112208007),(1700,1062973768954380456),(1701,990909030104211589),(1706,61147003104704681136571173945312116802),(1708,1711436584052031547),(1711,9445881522749135487159),(1714,13208337187768711176199),(1716,1135029716073300092),(1718,210015244607582),(1720,99135754491495030974652441),(1721,4685743240939995267094),(1722,108312969494662),(1723,10920940888539839766533),(1726,118207567093831),(1728,9335174030110164943016),(1731,1819512527466668073),(1733,1148548762098712766),(1734,1531274456948449348),(1739,886432171444096440866301599782),(1740,122060220211335),(1741,1153060609002537147),(1743,127008694263955),(1744,2941239),(1746,1535794549719973938),(1747,1004420927826411592),(1750,1144052860663341242),(1751,1148557009912316094),(1757,968391031363379333),(1758,8523413684433464918150),(1759,114362699792517),(1761,1080995317645164735),(1766,17114800369),(1768,1396185707164639254),(1769,1396172513025081391),(1771,13208377720165357969481),(1772,1117012568382750917),(1774,2031768),(1776,1148554810150936802),(1777,1711436586065690677),(1778,1076486768202145926),(1782,13422362649),(1784,139104932864184),(1785,140204444491960),(1786,8154397711225463095432),(1787,905324692319182981),(1788,1139534415078654100),(1790,15089819494550180372486),(1791,15385147560759206117436),(1792,123709488251033),(1794,132504910069924),(1798,262470492295739760873408970758),(1800,69521167673658758919274630),(1801,8486470663288422318214),(1804,101165338599559),(1805,981897982155882520),(1806,14093884491596093440062),(1807,968375085223182471),(1808,101165338624135),(1812,132506319233197),(1813,1121527164602957921),(1815,15839584420),(1816,140204444623032),(1817,15839584452),(1819,118211795796118),(1820,120960574890132),(1822,139104932995256),(1824,136905171460193),(1826,8818399452329718177942),(1827,120960709206212),(1829,51177427936563469212387985891740778502),(1833,12617964804669589348377),(1834,137454457340082),(1835,1387141674270367764),(1837,11437553330685045284889),(1839,8191336258459235664014),(1840,120960574963845),(1841,1013429776953188487),(1842,77380587633858430155210914),(1846,77077839584549018143350918),(1848,999917328065290393),(1849,9482747966750479745108),(1855,9445881521099398504670),(1856,15385147558008279416877),(1857,140202162692249),(1859,131957436235919),(1862,17614096554156082120619024945135108102),(1863,140203907621072),(1864,936859236700323973),(1865,1153045213558063254),(1866,11363577188362316300317),(1868,9408852905718818726041),(1874,999917328870719671),(1875,118211594543254),(1876,8892344050210917433480),(1877,108202698242201285311119367),(1880,122060220833927),(1881,17114800353),(1883,950360688592978068),(1884,140754199945369),(1885,15385134050509878386741),(1887,16712081633),(1890,77380661420845722727334094),(1891,2150158272886700134584118252052486),(1895,1950128461331185702),(1896,1616862088905768998),(1897,120410818699412),(1898,118211795820692),(1899,1040442027995627655),(1900,138003609215111),(1901,1013428127148482695),(1904,120960574455955),(1906,15237573608719084118071),(1908,130857387614409),(1909,15503753380),(1913,1400689311288770615),(1915,117111948648646),(1918,14094316844858177626215),(1919,13577312605488242302993),(1920,1135039063399170237),(1924,1819512527802261548),(1929,1008926177124515936),(1933,122060220588179),(1937,116551789518869),(1938,562997787881807901),(1939,14161494171),(1940,999917329071923353),(1941,549710364806472495737670254724),(1942,8264952076524132671509),(1943,129755526832261),(1945,12685050031),(1947,119687567288493311217205314),(1948,13503521126143398363185),(1950,77078245444448234050519202),(1951,1387155418031472669),(1954,1117003218775326857),(1956,1711436585125765173),(1957,130857387704455),(1958,1441220607819104301),(1959,7932928714643804045465),(1960,11437445230550093045801),(1961,14093884498193834369086),(1963,124258304303237),(1972,616566079173800146065191190732),(1977,959367885968556179),(1978,123709488275609),(1980,1139534415213011077),(1981,101167351931016),(1983,1819524075560099884),(1990,122060220711065),(1993,124825428261900238379884582),(1995,945894393560867997995703517246),(1996,15385147574503235821645),(1999,13208422760010325221414),(2001,1022569908321486752808014635049),(2006,13577312602189103489072),(2007,1117019159009239113),(2008,115465033918169381509677135),(2009,1720444884832075831),(2011,45943793214225388021391384),(2012,14905446623357811671084),(2015,14093884496544566591535),(2016,1387137825308483604),(2017,89464532510089730620424200),(2018,83568588398613),(2020,487301963811353665401371977905545115148292),(2021,38387195238940657974698025),(2023,9408965499558397722774),(2026,108202919607636518030991401),(2027,12214607926),(2029,13577312604388730732585),(2033,1135026966690889852),(2037,1148554806459515033),(2039,1143983580289343509),(2040,123156576927769),(2041,136901479374872),(2043,1711436585126035509),(2044,114859316620739711664037924),(2046,12617964804669790674951),(2048,1873531533537984534),(2051,8855247886883912065045),(2052,819701865049923605),(2059,119860593524764),(2060,684615869078872088),(2063,111225344837137533896097839),(2069,1835033),(2070,12214255641),(2083,76171181955672715442585733),(2085,76171182090807096301387908),(2086,132504910110884),(2087,1148554259522642124),(2090,8486466154740724072582),(2092,9150157086437929558069),(2094,77078245453459833969164438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2599273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc020803f1dd5 0x5340d88b310116 0x1aea020c203030e 0xc3402081b18692) (w 0x1d02020c0310056 0xd1475c8cd900e6 0x16f4020876b029a 0x61c36d80070406)) (q (w 0x1ce36d86848083 0x19fc2b0863b12c1 0x390435a8a9502da 0xe140f982830bbe) (w 0x1efc16983731a5e 0xc401585ed098a 0x19b40c382030db6 0x1f720b6c041031a))) (q (q (w 0x237c07d849f1b1a 0x114c2a185490782 0x228c70d8aad1086 0x1c2416f8b4b113a) (w 0x196c46e8b6f04ca 0x10fc3df8e290c86 0xe142ef8e411452 0x1b0c0b688e711a6)) (q (w 0x1c18680030bda 0x80c36d80310056 0x1040c6866d030e 0x3ec645803a81f7) (w 0x2a7c61140418082 0x177c3a940fb8082 0x124c018802b061a 0x18820b6c2031c82)))) (q (q (q (w 0x18ec27286ef08de 0x80c2de80e90dd2 0x3a635a85df000e 0x18e40c3c0ed041d) (w 0x131407489ed13e6 0x1dac07d80410056 0x80c72085df02da 0x118421580ce81d3)) (q (w 0x10461186391c66 0x177c61482030ed6 0xc4186816d0056 0x131443e40cf88e6) (w 0x30a40058017019e 0xac018830d01d2 0x33e2ef816d0ed6 0x3a62ef84c5030d))) (q (q (w 0x61e6a48d8112cd 0x19a415186071285 0x11a40c383451c7a 0x308c0e286391c66) (w 0x16f418685bb1852 0xc407d80410056 0x39042ef816d0ed6 0x61e06784f30406)) (q (w 0x1c320c6c63901d1 0x75c6518587051a 0x19fc1ee85e51872 0xac0c687410a86) (w 0xe4c02080070b7a 0x177c07d803b0062 0x143c1018e410c86 0x1dac26287bf0d6a))))) (q (q (q (q (w 0x63433c8fe2831b 0x33c2798187098a 0x104015816d0bbe 0x4c40e240cf8ed6) (w 0x2bec3a041319fc6 0xa7c24981311716 0x177c720843f0d6a 0x16f40158031061a)) (q (w 0x33c26280410406 0x308a067c76b01f6 0xac2628b7f0472 0x177c067876b0082) (w 0xba472a41318406 0x253c33484e704ba 0xc418680ed0d9e 0x5b62ef84470896))) (q (q (w 0x2f8c0e0842b1191 0x5b43a082350d06 0x1042de86b5098a 0x3904223876b01f6) (w 0x30a400580130406 0x33c22585df0262 0x106018830d0056 0x9741a08ae705d1)) (q (w 0x3a40e886690dde 0x112c07d800701da 0x39042ef80cf088e 0xc4186843f0406) (w 0x10435a84c50056 0x3bc1f040e98ed6 0x179471980431aea 0x155407487410cfe)))) (q (q (q (w 0x10421f84eb0d6a 0x33c22385df1c82 0xac018830d01f6 0xae00382030b7a) (w 0x1d3a020c72914e5 0xb844554043951a 0x198c0e285730d9e 0x3d5c1a88b8b0476)) (q (w 0x3b454685df1c82 0x1cdc02180d9153e 0xe9c0d640cf8d6a 0x6fc01540e9816e) (w 0x4c614f8d2481f7 0xec15a89b91209 0x258c75f8eb313fe 0x2a3401889f713ca))) (q (q (w 0x4c20b6c0cf1846 0x61e3df86b5151a 0x296c18c8fbf13f5 0x1f943f38a5914f2) (w 0x1b0c1868003075a 0x242c458418d8726 0xf8c0c6837906aa 0x23a42c98595030e)) (q (w 0x308c1868003056a 0x3ec0b68139019e 0xc41c9802b0f7e 0x6cc48741878076) (w 0x61e0158187031b 0x71647b83791a35 0x308c546818712c2 0x1efc07d816d019e)))))) (q (q (q (q (q (w 0xc3a0c3c03b0056 0x222c3be87d9020e 0x394c626882d0fca 0x41e26d83930272) (w 0x259408383e30261 0x61c39d89e71412 0x308c35a8a8d0076 0x1efc07d816d019e)) (q (w 0x3ec5fd80310056 0x1efc02186b50056 0x3943ad84908087 0x33e3df80431d7e) (w 0x130425a8e631001 0x13a4356863282db 0x339421b418781ca 0x1a0c7b441d18806))) (q (q (w 0x4422842038986 0x23452f8b90841f 0x211a11ac031061a 0x196c11a883918be) (w 0xc418681631c56 0x2ccc01d802b02ca 0x1cbc2dd82030876 0x36f40c383fb01da)) (q (w 0x1394274850303a2 0xc418686ad09ce 0x58e35a8a8d0056 0x211c02781391a6d) (w 0x2b5c535804f90d2 0xeea0c3c3e30a16 0x61a027c3e3009e 0xc41ff840307a6)))) (q (q (q (w 0x58e0b18a7f0056 0x10dc231808309ad 0x1ca424841878866 0x1ad454681310d6a) (w 0x10c0678163131a 0xf5419141318f7e 0x139c19a860082c7 0x3004284850d0d5a)) (q (w 0x2bac49e8ef70d76 0xc3454686bb02c6 0x100c02741d18062 0x2bac0b181d107fe) (w 0x1aec02180cf0262 0x2a340158031061a 0x19fc12d40438f7e 0x113435a8603009f))) (q (q (w 0x21a41df85730776 0x33c0918c50819f 0x30846a540cf95d6 0x33c5468031061a) (w 0xc418680cf127a 0x1d02067caeb151a 0x39542f286e70cfe 0x142417d82ff1806)) (q (w 0x4c62ef86bb0d6a 0x58e32c86e91505 0x74635885050bc1 0x80e28682ff1dd5) (w 0x1d041c181d10df5 0xf64075835d04ca 0x139c0b182030a0a 0x85409886a90d62))))) (q (q (q (q (w 0x1ad42ef8d251932 0x58e06780150d76 0x139c35d86e90405 0x7460678163080e) (w 0x7442ef81310c05 0x33e067816300c6 0x94c28482ff0b95 0x18c374876709ce)) (q (w 0x2bac2ef8633080e 0x1aec1018ebf01ca 0x12342e840638eb6 0x18c4a18d251032) (w 0x2bac2ef86331d66 0x18e0678ebf01ca 0x1efa067c3791209 0x9746d6406380c6))) (q (q (w 0x33c417080e71caa 0x177c018830d0ae6 0x3d2c20387528263 0x140c3748aa90262) (w 0x1cc42ef874516da 0x3afc5468031061a 0x4c62be857b0aea 0x1ad20b1c0171669)) (q (w 0x4c60158b330262 0x7460158c651bd9 0x10c03180fb0261 0x6c0b140638f7e) (w 0x3acc0e2803a8263 0x25844b18c230056 0x58e0158ff10a8e 0x28320e2d02b0055)))) (q (q (q (w 0x156c0154203837e 0x227c7d9421580c6 0xc3417381e10c86 0x308c361802b0062) (w 0x58c0f0c2b50c22 0x18c3ad8a8d0086 0x1efc0e28eb30076 0x41c1f18c26846b)) (q (w 0xc3411a8a21020f 0x2a3402181630062 0x308c3df8eb30076 0xac03181c50eb6) (w 0x7844ff4215842a 0x10c0318163042a 0x3acc01d875b151a 0x274a0f0c7bf038a))) (q (q (w 0x7844ed89d5020e 0x1d6c7598c230076 0x18c0218163038a 0xc41868a8d0056) (w 0x2a8429641078f7e 0x27740e8895e82c7 0x7bc4e08eea83a3 0x8565658ca303c3)) (q (w 0x74654681d113ad 0x3acc01d89b91201 0xad44f089d303a2 0xc4546895f13ba) (w 0x8561b7821483a3 0x6fc4b280a11419 0x9e41e0803701aa 0x3bac3af86250fde))))))) (q (q (q (q (q (q (w 0x300c0f582e10bca 0x85420485230a62 0x3784269871702c6 0xac072873106de) (w 0x1ad4018830d151a 0x39a050c5df03a2 0x13b472a8b271132 0x7842b98f2b05c2)) (q (w 0xf435a80e508aa 0x2bcc5468031061a 0x97407340d58bbe 0x111c72a88990db2) (w 0x177c2b9904b05c2 0x39e018830d184e 0x179422383f10c81 0x148c07381ef03c2))) (q (q (w 0x309c01e8af301aa 0xc342ef80a10e82 0x10c35a8a8d0062 0xf608387bf00c6) (w 0x10e35a87370389 0x3afc599403d807a 0xac0df802b00c7 0x247a01ec03d0143)) (q (w 0x177c21c40d5820a 0x197c2d98b6281cf 0x41e0d9802a820b 0x4c20b1c017041d) (w 0x1ca448b86f90a7e 0x160409841c58d9a 0x3bcc6e841d18af2 0x130409841e18d86)))) (q (q (q (w 0x83e021891283d7 0x83c01e8bff0055 0x13e02780e4841f 0x405c31d846f1c8d) (w 0x13c00e80ef0dd2 0x139430986b514f6 0x83c48185910bbe 0x59418681b11c82)) (q (w 0xac018803d05d6 0xdcc152404f820e 0x1f9c44b826a81df 0x156457287cd022a) (w 0xc340018a4f0ad2 0x4561c986c306e6 0x2bcc75f8d9f0ae5 0x3b3c44b41b18bbe))) (q (q (w 0x189458686df03e6 0x3bac07385e5006e 0xb4c1b981b103d2 0x177c01e80430062) (w 0x3acc01d86c30d6a 0x1dc48386bb0692 0x594018830d009e 0x10c01e82eb0056)) (q (w 0x41c482404f820e 0x2c7472b404f809e 0x19c45a640e78dbe 0xdcc6b98e5b03c2) (w 0x241a083c6c30272 0x3acc48341b1950a 0x3ec0d981070076 0xac027803d0062))))) (q (q (q (q (w 0x40c1bf80e6820f 0x10c0838c2281cf 0x1dc618802a820f 0x9b436f40438086) (w 0x17b4039420f86fa 0x41c0218031007a 0x21ac10782ba842b 0x3ce40de8ae514b6)) (q (w 0x7843e885950516 0xdcc6b98e5b11d2 0xf416985ed042a 0x1b0c08380310272) (w 0xac027803b0086 0x2847598a0c8057 0xae015810701f6 0xc62d18bef0311))) (q (q (w 0x1c7c221848d195d 0x1efa01dc8851d8a 0x66c179403d8686 0x10e1bc82d31776) (w 0x1efc0be8df718f5 0x13b40ab8528809f 0x3ee0de88b28143 0x315421d84e902d9)) (q (w 0x4132083c3d3183a 0x55e26183cf138a 0x16fa0c4c1fb0449 0x9e479741e1871a) (w 0x229442c8f96841f 0xac52e8ab4842b 0x8d63bc8410844b 0x8e6015859d1109)))) (q (q (q (w 0x391a11dcae1179d 0x96e0e882578dd2 0x16cc528849316c5 0x9e61ef8c6e84db) (w 0x1712146c5b91f9d 0xfe42a7429f8b72 0xa962d08ada8547 0xb3a15dc4c70f65)) (q (w 0xdcc3a642e796d2 0x112c2d68a6685d3 0xb8617087be85f7 0x1102187c11f07b5) (w 0x132434b40c38186 0x208444b8be08643 0xcd61a287be8647 0x1efa181c3030f7d))) (q (q (w 0xc143df4307860e 0xce619c87be860b 0x1efa090c1210f7d 0xc2c3df43098612) (w 0x49617581248617 0x1efa08bc1170f7d 0x4743df411b8236 0x48e09187be823b)) (q (w 0x1efa17fc2ff0f7d 0xcdc3df41e583ca 0xb7616e87be866f 0x1efa1a0c2eb070d) (w 0xe0c3df42df85be 0x79e0f387be8687 0xd220f7c1ef0f7d 0xbac1a5434585d6)))))) (q (q (q (q (q (w 0x7c617581f08693 0x1efa1a5ca8f0f7d 0x305c3df435187ee 0xd7667487be86ab) (w 0x1efa1afccf50f7d 0x2dcc3df436f990a 0xe1629287be8707 0x1efa1c3cced0f7d)) (q (w 0x25043df43a799e6 0xf6653f87be87ab 0x1efa1edcdf70f7d 0x16643df43e19b76) (w 0xfde53587be87e3 0x1efa095c2eb0255 0xbac79942918522 0xfee1758f2c87f3))) (q (q (w 0x1efa201c2eb200d 0x3d5c3df43018602 0xd3e175834e880f 0x1efa032c2eb00c9) (w 0x123c3df44099456 0x10e6175898e885b 0x216a21fc62d0f7d 0xbac4d7444d85d6)) (q (w 0x114e56b87be88a3 0x1092230c2eb0fbd 0x18cc3df442585d6 0x84e10987be88d3) (w 0x1efa075c0eb0f7d 0xbac422426184c2 0x11ce1758b1888df 0x1efa247cc3d0f7d)))) (q (q (q (w 0x3adc3df44918d22 0x134e42587be898b 0x2c1a26bc90d0f7d 0x30cc3df44d985d6) (w 0xbae17589a889d7 0x1efa27ac99f0f7d 0x128c3df406d80da 0x27c401589e88947)) (q (w 0x14161698e948a07 0xbe2095c12b1c41 0x554423450983b2 0xe64505415582b6) (w 0x17d20adc2d30636 0x56a1ccc4fb0d3e 0x76c0ec8b8f072e 0x29643d58a9d02b7))) (q (q (w 0x211a1cbc7c30f92 0x944fc45239986 0xb7c35945258a06 0x12d40f545318daa) (w 0x11a43568b2483d7 0x10cc21d805907ee 0x1fbc3f843f788a6 0x3e32234c0450a16)) (q (w 0x15471b44b58b6e 0x151e08f8c508a87 0x10cc23980330775 0x41c71c84e902da) (w 0x41e60e8c5507a6 0x15d400d8aff14f9 0x32b20b6c5fb0af6 0xf4c59284351b32))))) (q (q (q (q (w 0x7ac57e85a109ca 0x15ec2ba80e50262 0x12cc0b6c16d0bf6 0x17ec0b68ebf1292) (w 0x15dc2bf8afc82db 0x1b4c2d6871e886b 0x156e0128c228aab 0x33222c8c73b092d)) (q (w 0x2ab44c1459986fe 0x7647e145b195ca 0x112c2c2848a8b73 0x6cc47045858886) (w 0x16fe0fd8d2e8b77 0x172e4fc802b1401 0x28122f0c9bd0875 0x26c446c85ef9d66))) (q (q (w 0xc1a2fac02b13f2 0x2eb459f833505a2 0x221c2fa89e48c03 0x180450284a306e6) (w 0x1e9c3d28a5b14b2 0x30ec4cb81fb0462 0x27e4159875b1406 0x183c4b180670056)) (q (w 0x21d44b189d5117a 0xd401b808f0122 0xac4fc89f70066 0x329c502400d801a) (w 0x29647a88bad0716 0x1cdc1698f3f0f86 0x128e01589f903f6 0x221a2fac2d30f89)))) (q (q (q (w 0x2e044f283df03ae 0x1f445728a5b0a0a 0x31e44b181fb0bea 0x280c1bc802b13f2) (w 0xcd40bf45f58eb6 0x265c2fa89048c03 0x265a2facc250c02 0x281415a80c7184a)) (q (w 0xdc464b8df313fe 0x15b459785ee8c03 0x7ec16984a31406 0x27e4300833f132e) (w 0x24141b880f90056 0x17d408f84d313ca 0x340058c7912c6 0x3b447cf400d8b7a))) (q (q (w 0x3e7a251c7e10d3a 0x19143ea87e110aa 0x3482269c393175a 0x2cbc5b285f58aa6) (w 0xdcc2f783930d86 0xcd4169875b1406 0x2d544cb81fb0d7a 0x17be4b1802b13f2)) (q (w 0x18060fd83930fc1 0xcb419882e50a45 0xcfc06789850716 0x19143008997029e) (w 0x27fc361860d056a 0x1cc439d8a03140a 0x27e44b185ef0e6e 0x31e4500800d0056)))))))) (q (q (q (q (q (q (q (w 0x31d44fb400d9402 0x75c17b400d801a 0x53e3228c94819f 0x7b42f482850089) (w 0x24a45d08c5283db 0x192444d42859386 0xbcc0ec81db0d42 0xaac80f42f785f2)) (q (w 0x119424481628557 0x1ab41e985e3086e 0x270c4948ba109ce 0x35140984163850a) (w 0xf4c60e857b1cc6 0x270c2b9808718aa 0x6a2142c163105e 0x174098853f0a8a))) (q (q (w 0x270c2b9848900c2 0x58c62a8463105e 0x270c2b98087086e 0x10ec1e98163105e) (w 0xf4c4e18573010e 0xeea02ec163105e 0x119621d8433010e 0xefc21b809b0871)) (q (w 0xd744e189290776 0x10e60b1882f07a6 0x151429f8ed70469 0x119425b8463002e) (w 0x315449489c3105e 0x21c21b840102c6 0x17621c83d300ba 0x160c05f862f0c75)))) (q (q (q (w 0x24440dc88c6810f 0x2fe26786870d6a 0x9dc11e86bb033d 0x1741ce805d017e) (w 0xcc04e84cf0996 0x12dc04384e7164a 0x10cc23184cb099e 0x27602e83d3086e)) (q (w 0xf4c28f87c1010d 0x57c4d140bf8966 0x244451c86c301ce 0x1ad42aa88ed146e) (w 0x311c31286810d0e 0xfc2f0843b0bd6 0x3b5402e83d30066 0xfc2268528807f))) (q (q (w 0xfe2728ed500ba 0x39e82681d70a5d 0x13cc07385b704e5 0x2fc29f8583209a) (w 0x55c0f840e782da 0x41346e686bb13d6 0x24440738a0e82af 0xd40ab88ed146e)) (q (w 0x160c587904d0876 0xffc05f803f0a7e 0x27402e83d302da 0x2fe02e8ddc807f) (w 0x252c31787350d19 0x104421884931d7e 0xfc05f802b20aa 0x160a01fc3d3013a))))) (q (q (q (q (w 0x1ab40448d1f116e 0x11bc592879705d6 0xf4c01f800b08e6 0x11fc092403f80ba) (w 0x141c28686ad09d2 0xfe02e83d3007e 0x22600b84b707f9 0x10cc28384cb010d)) (q (w 0xeec2228449077a 0xf4c01f84531252 0x2242618978810f 0x101c35683d88113) (w 0xf4c0448086813b 0x8d2043c03f013a 0x5ac2ef85450896 0x114c494809d089e))) (q (q (w 0xf4c01f85070a7e 0x6a2044c08709ce 0x22421b805500a6 0x139c28385450a7e) (w 0x24a404e8087089e 0x14e1e9803f08a6 0xbfc34386bd0415 0x25e40298b490bc6)) (q (w 0x3074273844f164a 0xfc229809d010e 0xfe02e83d31252 0x15ca029c0610339) (w 0xfc76a83e10236 0x7f40fb8e4a80ab 0x214444b85f90f9a 0x191436187590dc2)))) (q (q (q (w 0x9b412d408786fe 0x2f4444b866e8113 0x173a04ec6c30f9a 0x9bc1d640e783d6) (w 0x380208dc2b10cee 0x15b44fe41578d52 0x136084804c82c7 0x5ae64f854b0819)) (q (w 0x6761e184a50841 0x8aa0cfc10f0b61 0x1aa429385cf15e2 0x7de6ba85e48373) (w 0x5aa105cf250ab5 0x31020b5c02b0896 0xb42ad4235859e 0x1a6c77e8b92805b))) (q (q (w 0x117c4b2423d8c8a 0x1ae4b7888d00d6 0x1a8c34d8c911e7d 0x96e62e8af709fe) (w 0x168c396819101cd 0x6462bb842e81cf 0x2b4a137c75b11d9 0x1e240fc415b82b6)) (q (w 0xac62cd88da84ef 0xbae7918fc511bd 0x4e43228511090d 0x1db436786fa85ff) (w 0x32c2648af5015e 0xfe437c40af81a6 0x156a065c6cd05da 0x111c26a40d381b6)))))) (q (q (q (q (q (w 0x8441d042ed8896 0x29e429d416182c2 0x31ba108c6451602 0xb541a9439d8066) (w 0xe863bd88ea86a7 0x24921f0cc450dc1 0x2f1c75543fd8d8a 0xb5416b81db05ee)) (q (w 0x183c17982f90d42 0xc9c532852885ab 0xbde3988df30b46 0xbdc1938a9b1b85) (w 0x30b217bc02b1be6 0x30fc4ca43279792 0x180c7368604881b 0x444e08e048823))) (q (q (w 0x28e42438a1a885f 0x2da43f144319402 0x2eec1fe880d130e 0x1b0c52d8f991d76) (w 0x44416984db06e6 0x31421144398202 0x203470681c30952 0x248c2c985150f26)) (q (w 0xeb46e88ffd158a 0x1f443ff8825113a 0x44408084390fce 0x1b0c63e84db06e6) (w 0x35a062cb5d01b6 0x217427e8de304d6 0x1ef457b87e7112e 0x15a43e58ae50f9a)))) (q (q (q (w 0xba472b81970ab2 0xdcc3618b5d018a 0x8443d240c589b6 0x179435386f681b7) (w 0x2282135c62f0e6a 0x34078416982d2 0x79e0f3806a81e3 0x94c12e83410389)) (q (w 0xac29987211b5e 0x43c12d41c58e52 0xd0602c8e3684b7 0xc12124c24900d5) (w 0xb8418343058d62 0x36846a04439822e 0x51c0a889c88897 0x164182852a88bf))) (q (q (w 0x156a182c15102f6 0x21403544639636 0x11960fd8bd4810b 0x24ca237c6c30b31) (w 0x266a23fc02b028e 0xf8472b44878ef6 0x264a1f0cae514b6 0x1a645bc448980ba)) (q (w 0x916122806a8927 0x12a62c08579002d 0x12ce2da85af1e25 0x37ca25bc3551785) (w 0x238c47684c38672 0x24421aac355096e 0x6fc0d989070986 0x6ec00e435586aa))))) (q (q (q (q (w 0x2f0c5dc44b790d2 0xb7402b832e8987 0x321a02bc3370296 0x280451b82dd89b6) (w 0x244456c8a3903f2 0x5d461280f90242 0x2f44e7895700ae 0x594003833706aa)) (q (w 0x10fc46d40578296 0x11142b98449089e 0x594003811d022e 0x15e0a5805709ae) (w 0x308a1aac14b09ad 0x279c06c89f705ba 0xb7670c84b681b3 0x6dc45f8355022e))) (q (q (w 0xa4402b8337120e 0x45c16e8b3086ab 0xd441488057066e 0x15e19b814b06aa) (w 0x3772148c4cd15a9 0x377216ec0570d76 0x15e16e833900ae 0x4c216ec4cb1605)) (q (w 0x2ac2098c5ad0b66 0xefc2b9862f03ee 0x15cc75f894c83ef 0x1ccc35a43378772) (w 0x21a42e083b88673 0x20e41438337866e 0xd56092850a850f 0xa1a0f5c4cb03d5)))) (q (q (q (w 0x1cc411c42878032 0x5560af81548473 0x156a1dcc5a50965 0xac499443f8ec2) (w 0x135e01585508967 0x13aa028c02b00a1 0x110c2a444e782e2 0x13a663e855a8887)) (q (w 0x3b12275cd1b0ab5 0xfc5ac450b8056 0x8960b682248a23 0x272a072c0e50655) (w 0x1834155432b8c2a 0x147e3078fa28557 0x156a291c61517d9 0x338c56c452b96ba))) (q (q (w 0x65e1b981968a5f 0x156a144c6c30511 0x76c1da40d581aa 0x96e1bf825a876b) (w 0x1aa1e6c2d30799 0x14ce35e8347868e 0x1aa161c2c300d5 0xcf403542c5858a)) (q (w 0xb26164806a867b 0x1aa15fc2bf00d5 0x2640354095812a 0x26e04d806a8133) (w 0x1aa047c08f00d5 0xcec03541e583ca 0x81e103806a8677 0x1aa104c20900d5))))))) (q (q (q (q (q (q (w 0x78c035420d841a 0x7a60f4806a83c7 0x1aa049c09300d5 0x904035403d807a) (w 0x8fe11f806a8483 0x1aa123c24700d5 0x87c10c406b8486 0x86e10f821a8433)) (q (w 0xb2a0f8c21f03e1 0x87c1664243843e 0x27e10f809e8597 0xd22166c21f0689) (w 0x1834043421f843e 0x7de0fb8838810f 0xcb21a2c1e70bcd 0x21240aa839b067a))) (q (q (w 0x1f341788b8105a2 0xdcc36186df112e 0x7dc2b9872f107a 0x189428783450d6a) (w 0x179c0eb85e304fe 0x55619b83bf1392 0x5540f882b7075d 0x178c2f38f1304fe)) (q (w 0xcdc1df89c91d7e 0x112422784450ae6 0x179c13f81f082ab 0xd1c35d427f8bc6) (w 0xd260ed8fc885e3 0x33a1d7c347192d 0x2540bf824901f2 0xdcc0e088c30592)))) (q (q (q (w 0xd1c22482b70ac2 0xef422286211066 0x1c22786db066e 0x27241d7886902ca) (w 0x9fa003c1f70ae6 0xadc19b8007077e 0x2bb400e40079392 0x5540e785eb0c4a)) (q (w 0x272200ec1f7066e 0x33e25b85731d7e 0x3d3a0aac33d0d6d 0x17fc73841cf8676) (w 0x7cc03541f78e4e 0xb1415f826480d7 0xb162b08ff6857f 0x2bdc3e688951ff1))) (q (q (w 0x168415843379042 0xefe2d289e48563 0x1d1a222c0b50435 0x31fc11981fd005e) (w 0xfa45ad87a90ee6 0xbe5b0893f00f6 0x11267bd8ca5019d 0x386a227c0750461)) (q (w 0x1e6a25bc5750af6 0x5f229dc58707c6 0x36fc067453f812a 0x177c332848d052e) (w 0x33a246c3ff1dd2 0x11d22a2c1490286 0x15261c58f51159e 0x5342858a9b0e3d))))) (q (q (q (q (w 0xb3435d454b8b6e 0x70a2aac30d0aa3 0x1ed43c882cf00d2 0x395c1c8838d04a2) (w 0x1f0c65e823107d6 0x28244da87e50f4a 0x1a615a837305a6 0x374c0c4838d0769)) (q (w 0x29643d5831716a2 0x7ec16987c30f92 0x226272808884a3 0x2c0444b892b1a81) (w 0x30121dac7c30f9a 0x3f546a086430d42 0x15d60fd8a591602 0x38da2c1c3df06bd))) (q (q (w 0x7a462545999c22 0x10042a145af8bbe 0x29e411e887a8a87 0x71c24645b39602) (w 0x161c0f98d96838f 0x2c0453c8d0d157a 0x171404f45b58c8a 0x25fc0d7409f976e)) (q (w 0x112c7a845c18a5a 0x17164f581f08897 0x73c12382e3057d 0xf3c4a841cf8676) (w 0x38746be8b70857f 0x4741c245e194f2 0x4740f2830a8bc7 0x17be379834a83cb)))) (q (q (q (w 0x2e322ffc33d0d75 0xf5c65083b910ae 0x13942cc4603879e 0x13941a08e128b33) (w 0xdc1ce43418056 0xcb414d821a806f 0x5661728159175e 0xad430680db0461)) (q (w 0x3e406c890681b7 0x92410e824481b3 0xcbc49d8246843b 0x3142ad42478662) (w 0xa6e22b8596818b 0x2d9c0888101130d 0xc945dd8fb116d2 0x156c26d86c306e6))) (q (q (w 0x2e74452805d13ce 0x1f5c3ec8ae514b6 0x5945048b3f0fa2 0x26640fd833505a6) (w 0x281c17886bb067e 0x11c4509432d8056 0x20d4371432d865a 0x3f542f284830c4a)) (q (w 0x215434c85db1782 0x1f54225853d14b6 0x2dac78481d70fa2 0x7ec19283eb1702) (w 0xcbe2ad837305a6 0x374c5e08ad11fa9 0x94452c8a531602 0xcbe19782d30f86)))))) (q (q (q (q (q (w 0xd42198c939101d 0x143c19880d90296 0x36619a84711426 0x44c01187ad1aed) (w 0x383427b84fd0ada 0x14ac1e4876f0276 0x138415e855b09b6 0x183c1f483930a7a)) (q (w 0x22bc156402383f6 0x279c0908179025e 0x7ec1c9853d0046 0x282419a80d91332) (w 0xfa4178860f02ca 0xac503832d13ae 0x9aa011c4711426 0xbd4508836503ae))) (q (q (w 0x366169832505e6 0x6645c082270795 0x1d543b887b70ff2 0x194406c8d770ea2) (w 0x305442a87e51faa 0x4f409d8ae50f56 0xab43e887d514b2 0xb4c5d680c5141a)) (q (w 0x26d40fd839309a6 0x281c1f4860f1412 0x31a44cc40d98056 0x284c01180d90227) (w 0xbc419689d708e2 0x191404e402382ca 0x3662538946813b 0x1462011c023141d)))) (q (q (q (w 0x11020ccc51b08fa 0x1da431388371856 0x361c7848a22844f 0xda458a426b855e) (w 0x8c26142f586f2 0x91e1238244865b 0x4dc1fa8ba5144d 0x1c40ed87ba826f)) (q (w 0x18340fd84d280e3 0x3c00a82868663 0xd4601f89e2850f 0x2a945d08e91019d) (w 0x6c067439d89da 0x15dc008c011002e 0x16844d9401b8afe 0x18dc12186928793))) (q (q (w 0x6c53942438cd6 0x1b6c14381050797 0x2b8c1ce41058b46 0x88400d849904da) (w 0xa1c07384350b46 0x223c0cf401b8db6 0x3b6c06740e79226 0x9b6624819f91fe)) (q (w 0x195c34a8bc50525 0xa4e05b8444850f 0xe7646885a90021 0x33a21ac5a70021) (w 0x2422222c085011e 0xe9482e44578ac6 0x8c4fb447d8b6e 0x3b646f285268907))))) (q (q (q (q (w 0x126639187250d52 0x16ac376814b1555 0xfce1f985f2894f 0xc2269c69f1bad) (w 0x18d400840318e5a 0x3c00a80ce89fb 0x7cc120400f8032 0x5345658010802b)) (q (w 0x1cb400d40198546 0x65432383f28037 0x1b8431388830d32 0x15846ff83fd0dca) (w 0x120c471419594b6 0x41639681048483 0xd6c1f9c4c70021 0x168c73f86a7050e))) (q (q (w 0xc2a1adc7f50e66 0x179c3c2846b1e02 0x11ae2ef81e70bca 0xf2a181c2df0605) (w 0x91a1e5c5a30e5a 0x3264208805900c2 0x3cf202cc20d0bbe 0x18612983a31c8a)) (q (w 0x72123c3ed17ed 0x7604680831e36 0x6bc13182931045 0x20e0af847d051e) (w 0x14b435483e30ae9 0xe94041408d8a52 0x86e14e821a8107 0x1ac41d281f70151)))) (q (q (q (w 0xe2c82e40a98d52 0xe1c3c241f7997a 0xa3e0d988a884a7 0xf2a149c14d0699) (w 0x1122110c2211536 0x16c10d429d99b2 0x6bc376826300b7 0xa6c28c421b8296)) (q (w 0x1b147ed847b0dca 0xddc3d086290d36 0x11d402b4263856a 0x3a043fb82c48537) (w 0x77e0f081de858b 0x296c6ff80d70dc9 0x1bc70640d78ac2 0xdae1b58d5883c3))) (q (q (w 0x421c3c373169d 0xdcc29043a39262 0x1ccc3fa83a28797 0xc1427743a38cae) (w 0xc161f881210de6 0x922208c5790021 0x3d22049c09303d2 0xd6a224c24f0a46)) (q (w 0x47c003435b801e 0x13940908c66800f 0x11f601f88dc88f7 0x8340e78baf0889) (w 0x8360f485ea839f 0x10a20a7c4ad029d 0xcaa0f0c42103c2 0x2b3c026442187d6))))))))) (q (q (q (q (q (q (q (q (w 0x73e00781ce809b 0x2372145c28b0f31 0x277a214c8e50c16 0x13f205fcfaf017e) (w 0x197454480410b5a 0x18fc1a744ef801e 0x2a6439481310196 0x3c0158a890082)) (q (w 0x16f417884c28083 0x13bc02040cb99de 0x11cc2fd85988083 0x8ec723434f889a) (w 0x154c226c00f0477 0x13be226832688e7 0x13ba113c1fd044d 0x140a277c5530db6))) (q (q (w 0xac2a9844d08ae 0x11cc5a1444d99de 0x2334634840c88af 0x10448a81bf0662) (w 0x13cc2b18327121e 0x33bc065855308ae 0x8ec4f940cb889a 0x1ee4730834e881b)) (q (w 0x10321a7c02b09ca 0x13bc2a9800f01da 0xc9a206c0cb19de 0x32c20684f301da) (w 0x32a40b540cb99de 0xfce1f9840d8e76 0x7ac57181b90a15 0x1cc411c85a30b9e)))) (q (q (q (w 0x296409385e08373 0x4c0ac41278726 0x12843b440138056 0x5663228b3d1522) (w 0x8aa041c5b70105 0x14b435681eb166e 0xac0af8ab908aa 0x42226c5a50ba2)) (q (w 0x6e222bc4bd0992 0xefc2e941b98056 0x12e1a7804a877f 0x14e402981611cc9) (w 0x14b40f586a90d62 0x16940af85cf0a52 0x3c3f987370056 0x154c03b8df1059a))) (q (q (w 0x113447d41618986 0x15b44858553022a 0x173c56d83f2822b 0x6e639885a30372) (w 0x15b446681151229 0x154c26181b902c2 0x5863ad8076822b 0x17fc47d43f38986)) (q (w 0x3afc487861d089b 0xfcc2b68909122a 0x12c26181b9022a 0x12e01580cb0aa6) (w 0x456007823b13cd 0x8ee487833111f5 0x4426385a50b9d 0xa96152873b081a))))) (q (q (q (q (w 0xfce0078bb313dd 0xcc46348f751329 0x27a21f9c2a507e6 0x45401583f31766) (w 0x2ecc4fa43f3801e 0x3c08a81b907e6 0x10362228e1e87e7 0x27bc3dc81190fb6)) (q (w 0x33a239c347075e 0x1ee47308119081a 0x27d2206c34709ca 0x140c63489950c3a) (w 0x37c403b8473081a 0x4540dc83f3068e 0xe3c1ca8484822b 0x21b465e837b1826))) (q (q (w 0xcfc2da87e50f86 0x1834198899902a6 0x43c0768a0d056a 0x281c509807706e2) (w 0x1dc02082f10056 0x154c483856b0ada 0x1042a982a48083 0x14dc1c9812c854b)) (q (w 0xe2c009829c825b 0x8ec4b88153067e 0x1dc447856d121e 0x4e15280410eb6) (w 0xdc4063805100ed 0x242425582b50ada 0xac15280131432 0x18e40ab86f48027)))) (q (q (q (w 0x1cdc3f9848b0022 0x4c48a856d00ee 0xbc42a980410372 0x32c2a9804b022a) (w 0x10634d8a628027 0x42025c0131bb9 0x1ce415d82710792 0x4bc0a9819280a3)) (q (w 0x1462d28050822b 0x3bfc15380af118d 0x19143f2886d075a 0x2fc1c9812712fe) (w 0x2fac4d1852d1436 0x3de44ef81511b32 0x13940b6879d1e52 0x1694518837113e2))) (q (q (w 0x2bd2057c91100a2 0x6dc2e888c708aa 0x154c2d280af022a 0x4c507804b1222) (w 0x169450740bf8196 0x231a0abc0130196 0x55c0db85d109a2 0x24440658a0f0aa6)) (q (w 0x16942e941578026 0x1bfc05f81570e7a 0x32c0098a0f0aa6 0x55e00781d4817f) (w 0x27c42b8854708bd 0x28e40ab8a370ada 0x283c488804b017e 0x4e2a980cb0026)))))) (q (q (q (q (q (w 0x1422025c1fb072d 0x168412b40bf86fa 0x176c65b40cb8b36 0xd42f585e70c4a) (w 0xf5c6df843b07c6 0x21b41f18b12806b 0x205433d8c9f0bb6 0xf5c01a849d03d6)) (q (w 0x64e22f8ea682af 0x6e626f84dd1689 0x24420eacb1f1cad 0x16c19942578bfa) (w 0x16e4bf8ea50d62 0xa9653e84550021 0x24c2f5820f0c81 0x83e00782648127))) (q (q (w 0xe0a132c00f1795 0x3c1dd42bb801e 0xdee00783bc8667 0xe6a1bec00f0e05) (w 0x3c0714383801e 0x576007815c81c7 0x2f321cbc00f0c61 0x3c1cf439b801e)) (q (w 0xeee0078ba0873f 0xf521dec00f179d 0x3c08343c9801e 0xf5600783f6820f) (w 0xa1a1f9c00f0c05 0x3c0304287801e 0x3e007822080c3 0x2ab453c804109f5)))) (q (q (q (w 0x25a2020c77f0efa 0x1394753885703a2 0x16e02d81ae8443 0x63a1fbc1190889) (w 0x16d4436440d986a 0x27c42be80ae88e7 0x49c51b87c30a6e 0x72c51889110c3a)) (q (w 0xf0c24940af9bba 0x58c1b583fd07c6 0x28dc493825b0702 0x1f3458088970062) (w 0x3a0c4f885370f86 0xdc46ee89c70026 0x286c51889df1f5e 0x24440e580af1472))) (q (q (w 0x28c44ef8faf1436 0x1914239867a815f 0xdac2538a3886d7 0x12c415c8faf1436) (w 0xcec0a9853f118e 0x268c51889df1bba 0x377215cc1cb015e 0xe407244739eea)) (q (w 0x169404a84d915ea 0x11540db82a7118e 0x27c40878115018e 0x268c1b88ddd08e6) (w 0xf04312820c8073 0x16bc4f8825b01e6 0x168c08280e5146e 0x377400980391472))))) (q (q (q (q (w 0xdf201cc9a305a6 0x377415c80390676 0x2ba01cc9110396 0x37744d1821f06fa) (w 0x16a057c1cb0072 0x3c6c0a984551cbe 0x16e2d28e7112fe 0x2bc0e580391bba)) (q (w 0x337411682948073 0x115443080110b4a 0x202a079cddd02a6 0x4437f80f30e7a) (w 0x37740a9845510c2 0x168c0548d0881e7 0x54c01c80f31472 0x37740e58911015e))) (q (q (w 0x337453888c68073 0x28dc53e81b70b4a 0x28c46ee861d022a 0x1182054c16d13e2) (w 0x37740548a390036 0x72c01c816d05a6 0xffc49340a99222 0xe46ee80a91436)) (q (w 0x33742e840a98396 0x161c5f840af8b4a 0x1b0c4458a79191a 0x2bc51b873d08de) (w 0x10ea057ca310dfe 0xf442608d090776 0xa945638c49019e 0x286c0578a3902a6)))) (q (q (q (w 0x130453e816d13e2 0x2be6ee8153054a 0xffc0798e991471 0xe405489a3015e) (w 0xe64888ddd0396 0x2e0c2fb83e70abd 0x2ed41e383c30d3e 0x21443e58af70a02)) (q (w 0xb4c2d885050fa2 0x42c00440a9821e 0x1f3419282d301fa 0x2cbc44b82010fb2) (w 0xb4c1b883931776 0x14466a8cdc8013 0xa52057c0390e72 0x28dc0048a3906ce))) (q (q (w 0x271c009850f015e 0x283c01c891102ca 0x266ee8a1b19de 0x72a079c5fd146d) (w 0xa5448840af815e 0x54c19d853f020b 0x4566ee80091346 0x72a0e7c33b039d)) (q (w 0x3374028420188e6 0x2eec0f98a370506 0x1f3452c8897167e 0x8044f885370f86) (w 0xd6c4d18a3905a6 0x37740098115039e 0x72c48883710072 0x45652181ca80a3))))))) (q (q (q (q (q (q (w 0x4544f880af01e5 0x2648880091346 0x2c841e081d71c09 0x27c446d810f04b6) (w 0x54c08a886108aa 0x4c03986c31346 0x24441b880390cda 0x17b40288ddd0396)) (q (w 0x1460578a370012 0x24028835b1471 0x1712004c0390396 0xe615f904d0122) (w 0x1463ae81d901ad 0x35c2057cc9b0a01 0x2ab460a84fb0372 0x1ec057877f0f02))) (q (q (w 0x359440281e080f7 0x310434f84dd07da 0x56a057c4fb01c2 0x3863e687d903f6) (w 0x7f42fc884f1901 0x12842808c41082a 0x1aec19e89a081e7 0x2263948088822b)) (q (w 0x2220adc12f0441 0x11dc479408985f6 0x1f640ad8dd08373 0x191419483e3042a) (w 0x281c50983930c16 0x1aec19e875b1332 0x1d6c50684e50056 0xec2044c02b0112)))) (q (q (q (w 0x205c28084fb09be 0x10409381350f86 0xb4c1c9860b07f6 0x26645038a1313ce) (w 0xac35d833d0eb6 0x2f0c00984f90112 0x1d6c50640418012 0x22454f80408113)) (q (w 0x4002020cbc30012 0xe4c0ea83e102ce 0x2261b982d30d86 0x374c6eb88f31fed) (w 0x1a643e88851112e 0xc940ea87590f9a 0x287c5ed837305a6 0x49e272802b0112))) (q (q (w 0x25fc01b8df504f1 0x3ac40a080fb0b9a 0x169405083bd156a 0xcf43a08003024e) (w 0x1dc01586bb0d6a 0x187452188d6806f 0xdc47288e311e2 0x268201bc0770056)) (q (w 0x283451a80891486 0x139403b803711d6 0x252c2db84d6806f 0xdc7598009069e) (w 0x240098bc30082 0x3ee5f289e8806f 0x265209acbe513e9 0x4d40a0c61d17ca))))) (q (q (q (q (w 0xac35d833d01f6 0x187446b415b80ee 0x239447886bb067a 0x1dc015801302b6) (w 0xdc0048bc30082 0x59e5f289ee82b7 0x1dc009815b11d6 0xdc0048bc30082)) (q (w 0x3acc5f289e682b7 0x72c75988e28397 0x10403b803702b6 0xde5e180090026) (w 0x276419e861d1325 0x1d6c4f086bb0056 0x275c75989dd13c6 0xde5e18009006e))) (q (q (w 0x16640058ae106a9 0x26640af8c470966 0x281c5068a130662 0xe6a020c4e50056) (w 0x334c7bc857d0196 0x6c2020c4e50082 0x28244da82d30096 0xee2025c02b140e)) (q (w 0x311c2cc8053084a 0x26140af838b1c6e 0x12c4cc82b506e6 0xac5038a0d1426) (w 0x42025c04100ee 0x14e2d080cb0af6 0xc09380891469 0x242728013061a)))) (q (q (q (w 0x266c08180868113 0xc4d089a711f6 0x2f4c3e682d48197 0x2c84428889703b2) (w 0x49e36187590dc2 0x22430d8a430195 0x5ac0298ab507c6 0x143c02080770096)) (q (w 0x240158bc30026 0x2a0446b4041806e 0x9e444b8ca10fb2 0x21c36180f90dc2) (w 0xf8c466807706fe 0x311c55a857d025e 0x239c21e8053077a 0xac47288e311d6))) (q (q (w 0x10447188f102d6 0x2401b8bc30026 0x208442c83988083 0x22b2025c0e103f6) (w 0x3f041ca83ab03fa 0x1ebc3e685e118fe 0x21e15a8821102e 0x1a7c64a85b310d9)) (q (w 0x13ec07986a30d36 0x266415a815f010e 0x284c50686450096 0x279c1fd89b51412) (w 0x12e01580b3140e 0x812043c30d0599 0x12742eb40898056 0x143c31183be8197)))))) (q (q (q (q (q (w 0x2ab405740e18e6e 0x6444378a4908ee 0x32c2e98c9500f6 0x1cdc0d980e10b4a) (w 0x224322850f0c36 0x38203dcdf1010e 0x4c03d81090206 0x2cc0c68ba90012)) (q (w 0xdc020804b0056 0x12e00480131786 0x186c1b98f23024d 0x143c07d8141061a) (w 0xac05981350056 0x4c025807702ce 0x10400480371786 0x14b411585d68097))) (q (q (w 0x16942e9857f02be 0x235c471816b0e6e 0x239401b8bc30662 0x1ee47580090056) (w 0x1dc1b98fc5024d 0x23ac47888df00f6 0x10402588e711ca 0xdc0598bc30026)) (q (w 0x2372020c0090056 0xb32020c0411bda 0x1cc424c86b905ee 0x104261802b0b46) (w 0x265201bc009006e 0xbc4004404198d2 0xac4e8404b806e 0x3e41da8e5680f7)))) (q (q (q (w 0x5c1f18d6918ce 0x38dc62382211d4e 0x30dc0a68a951c26 0xac059807b0662) (w 0x14ec623408789ca 0x5345808a791c6e 0x269c4cd814f10da 0x8843a040898056)) (q (w 0x21c044815316aa 0x2642043c02b0166 0x2422044c07b0662 0x8d42c540af8056) (w 0x91c2e3849f174e 0x29e45b08843047a 0x21c443b8aad1602 0x12b40a7886f10da))) (q (q (w 0x1040dd80af122a 0x143c04380890c36 0xac0598165087a 0x32f41c5829c810f) (w 0x54c19f85b50fca 0xcc4483899906e2 0x11fc0438a071426 0x1702043c02b0166)) (q (w 0x8aa044c14d0b4a 0x32e4938cab1016 0xe4c1b983cb1761 0x242425581c881c3) (w 0xac50f8f7513d2 0x1cdc06540f3856a 0x5ac01b80fb8056 0x15242e041038012))))) (q (q (q (q (w 0x40c13e814d0b4a 0xdc025802b01e6 0x16c4cd40f38012 0x5ac07d41038056) (w 0x70c3ca8f7e81f7 0x21cc6098eff0c52 0x26142fe8bbb1126 0x10407d827d06e6)) (q (w 0x2cc0b286451eea 0x186c15a85bd0056 0x14c79441358a1e 0x16e015805a8283) (w 0x5040958cd90ae5 0x4d44d38153067e 0x5ac23f80f30206 0x2401b804b010e))) (q (q (w 0x38413e40878026 0x28d4025801301f6 0x2682079c009006e 0x21c66580f300b6) (w 0x21e0258009006e 0x3ce36687290a95 0x27ca07dc9d1140d 0xdcc177806f1882)) (q (w 0x191c0fb81890462 0x1f943d288170c2e 0xf8c354808d0052 0x53425a8a770b6e) (w 0x40e0fd82b50166 0x5342db808d00d1 0x40c4f38a110bfa 0x3ec0fd80b302ca)))) (q (q (q (w 0x1a601580f31d06 0x1a40dd808311f5 0x1a603481130056 0x3ee39885a30449) (w 0x296c37086c10075 0x3ec1b984750fce 0x12641c5803104fa 0xac03485a30e62)) (q (w 0x27bc054890e8063 0x286405981fb1d06 0x3cc51983731442 0x31a44d0802b141a) (w 0x1cc406540318062 0x4c04382fb0062 0x12c00480370056 0x386466c88308063))) (q (q (w 0x16c4eb403b9836 0x54c19f836b0076 0x11fc4f183311326 0xad401589d90166) (w 0xdcc4f0403b93ba 0x1f942a581f70e52 0x53453b808d0d52 0xac4ec80b31b4e)) (q (w 0x31a44c986ff13ba 0xdc02580310076 0x2c744c440318012 0x32d4472403788de) (w 0xee1c9861d032e 0xf04025c0990d15 0x1a6c0de84ff1196 0x4243e581d515ee)))))))) (q (q (q (q (q (q (w 0xec47889f5149e 0x17fc4ca403b86e6 0x12c2ff88b280b7 0xbcc35184ff0782) (w 0x225c3e681bd0212 0xdcc5dd8891156e 0x12e3ad85bd00ee 0x16a034c5ff11ad)) (q (w 0x17fc4d3404b8096 0x1dc01d80690096 0x130c2de816d0eb6 0xc4004802b0026) (w 0xec10188ea8077 0x100c0ea81148097 0x1dc4f783730d86 0x12c2de816d0eb6))) (q (q (w 0x24009803b146a 0x3acc261403b8062 0x16e050884c8097 0xee004804b0075) (w 0x55c68884cd1745 0x2f72025c60d07ae 0x19145808a791dfa 0x6cc1c580af0c1a)) (q (w 0x225c44587ed197a 0x1dc1b986c31776 0x4c35d82cd1482 0x1a65e180090076) (w 0x2ae456184ed06f5 0x19143ad804b1942 0x238c46b802b11ca 0xc401d855500d2)))) (q (q (q (w 0x10ea025cbc30012 0x16941f984cd003a 0x5b44f781bd118a 0x12c47589a1141a) (w 0x24018803b0aaa 0xb3200ecbe71786 0x7401586bb0106 0x93200ec0090076)) (q (w 0x1ab427683bb079e 0xeb200cca770032 0x25dc1c980c7009a 0x287c4cd89e9056a) (w 0xbc4015850f1432 0x2e0201dcc6900ba 0x17ac0eb81891682 0x2a5400883cf0c72))) (q (q (w 0x12e6348fd70546 0x12c1b883311229 0x14d435a85bd0e82 0x31a42de87410096) (w 0xcc44cc404b8d6a 0x12c03b875b1426 0x4b4487404b98d2 0x12c51a89ef1342)) (q (w 0x1b42025cc6900ba 0x1aec35a804b0db6 0x7400c82f10076 0x18a00cc0090062) (w 0x2475f8375037e 0x334121401d8032 0x141c37e846d07f2 0x1cd42548635119e))))) (q (q (q (q (w 0x183c1da40318056 0x11441928a1f13c6 0x30944478b771fae 0x5c63380f90062) (w 0x3a9c2c383e312fe 0x311c71b85990682 0x534178802b09ca 0x1a645b24017952a)) (q (w 0x1cc50e40318896 0x27cc07387d08077 0xe4c01d85bf1ea2 0x265480482e88097) (w 0x1d32025c04b134a 0x27d4026c3731fde 0xac076804b1476 0x31a400b82f10cda))) (q (q (w 0x12e01d899a802f 0x3846348ebf1331 0xbc400b80ed00ee 0x5e6e68017030a) (w 0xa8c54a80390021 0x373400b802b05e2 0x4c0048019003a 0x4e20f85d08013)) (q (w 0x5e26d89371221 0x6639584271abd 0x1b0c5dd81d30dbd 0x32cc35380ba803b) (w 0x1f5442a81948073 0x4043068a810fa2 0x18e2b0874d0222 0x20fc36f84590841)))) (q (q (q (w 0x1c4a034c88b0f86 0x1de25685c716f6 0xfa430781fb0061 0x2d7c383403185a6) (w 0x21e3078f928107 0x236361878b0535 0x2d4003c119000d 0x2a604581a68133)) (q (w 0x3eba068c4bf01a1 0x39e51889df00b2 0x3ce70c800702fd 0xdcc52d82c51815) (w 0x3ee2b082e90222 0x1352081c2570ab5 0x176424588cf15ea 0x115c66741098afa))) (q (q (w 0x6dc0cd88c708a2 0x23440848a37032e 0x283c1c989111462 0x11746aa410999de) (w 0x174424e82c70cea 0x164c2ca87fd10da 0x3ebc32289bf0b0e 0x15f40328a1b0862)) (q (w 0x27c4084873d0db6 0x28944e389df018a 0x245008a3102ca 0xe4c6778a0f1bba) (w 0xa146ee40c59472 0x156a084ccef141e 0x31408489f1006e 0x268c0048a011472)))))) (q (q (q (q (q (w 0x2bd414a41099222 0x27c44688b0b0227 0x283c0048a010416 0x78c035411599de) (w 0xe2c1cf8b8f0586 0x6dc46380b5035e 0x1c19287c314b2 0x28dc4d1817701f2)) (q (w 0x151c53085ab0e5a 0x1ae6ee8cef141e 0x1ac22281731dc1 0x7a4234412b9bba) (w 0x4d60bb8a6107be 0x1c09a80950529 0x27c40958949017a 0x1cb46ee8a010416))) (q (q (w 0x4240048911022a 0x1112095ccef141e 0x151c0358a611ee6 0x23c530406b9bba) (w 0x2f4003813502f2 0x1cb4095806b1292 0x244410589f1022a 0x283c6ee80091402)) (q (w 0x3762035c10919de 0x42646885d90916 0x20d452985970765 0xba43e185690ab2) (w 0x66208ac55b064a 0xc9408a87c314a6 0x1b8208ac55b09b6 0x26426c412b8372)))) (q (q (q (w 0x26616480951d52 0x3a3c56088d11971 0x25242e841358e66 0x3aa404c81a50172) (w 0x231c26882c9012a 0x33bc507806b036e 0x156a035c9111bba 0x1ac00bc9f1002e)) (q (w 0x268c16980091402 0x2662b6825a80d7 0xcec69483f71ef5 0x377403589f10283) (w 0x3fdc3258a1a829f 0x225402c80e70702 0x205c57b8a391602 0x322434c86c50d8e))) (q (q (w 0x43c2b684e91a46 0x3774035833b138e 0xdcc4ef84db1462 0x24500814f0ab6) (w 0x26c7bd40599222 0x377403580590676 0x7a42f8809280b3 0x504035409387ae)) (q (w 0x41642ad40e79bba 0x2450080e713e2 0x28e43998b4681cf 0xcec6778a0f01ce) (w 0x16602c8ddd00d6 0x3b4c793809f11b5 0x268a035c1770356 0x87c02c409f818a))))) (q (q (q (q (w 0x2a60548294818b 0x37740be81790232 0x1192062c911018a 0x31400b40e787d2) (w 0x268c16980091402 0x47c054817e818b 0x87c062814314c2 0x2a64888ddd00b2)) (q (w 0x20b443c889704c5 0xf34127824b0f62 0x9ec08a81010ea2 0x136c2ad816f06e6) (w 0x27c37f80a913e2 0x1844062812f056a 0x280451289c71462 0x244ef8cef00b2))) (q (q (w 0x31a04fc9a305a6 0x5e407c800714de 0x244410f837102fa 0x2a66ee89a300b2) (w 0x28dc5728a5b0085 0x24441b087890fa2 0x4bc1698cef141e 0x10e04f89a30152)) (q (w 0x28e46778135141d 0x3832021c09f0086 0xaf429e84f709c2 0x39a04fc3e909b6) (w 0x10c00b40a98c1e 0x2450089a305a6 0x176c1e0827e802f 0x2d844ae82c70a8e)))) (q (q (q (w 0x325443688711602 0x19142c385d1093a 0x28040328a1b0862 0x33bc50780590c22) (w 0x27c451c80091bba 0x1a92021c9df1462 0x1c28382170716 0x161c2868431011a)) (q (w 0x28dc39e85d30212 0x283c00b80590086 0x28e40048ddd19de 0x10e4ef8a3113e2) (w 0x225c1c587ed0535 0x28dc39e8bbb1d26 0x10c2a989490afa 0x1646778a0f002e))) (w 0x28c44f88a3906e2 0x244400b8ddd0296 0x87 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9482761497894420947040),(1,1491011),(2,1153060609606950973),(3,117108257235078),(4,1761333),(6,14362550358),(7,1148557008301645974),(8,14631420108),(9,1117016417411662028),(10,828759099465596967),(11,136352865108021),(12,9408979024653212885175),(13,77078356133921526977732761),(14,517250301749823222766139517874676651491356),(16,1013430876330508438),(17,123155570753623),(18,16979255381),(19,3657466509564528247292545026968602363369668674),(20,2292184663154700393794777030926374),(21,2040039),(22,4685909891720541560860),(23,69952732903821922914033695318264324121),(24,2576121063724821755387402550419497),(26,515043809772496720318817951792),(27,4686035991408583024669),(28,77077544396111442143993999),(29,623991297720436953685980258345),(30,136901613223976),(31,16174981321),(32,1121512865716142134),(33,9372063014106857898037),(36,1121520012474957848),(37,623991299749646361289153749033),(38,9371513511723152351285),(39,8855342480071024771124),(40,69293392386903332406522266356896145449),(41,1013432526336352469),(42,968391031362994228),(43,1499188),(44,16643432488),(45,8191322726218802954264),(46,14295834777),(48,77078245372369749291688086),(49,170159960895238068904465755634209785192470),(50,9372085527150213128245),(52,4594123672353767642172445292335061995740315689),(53,2765594610754456557471961152751877937834278953),(54,8855265901834593771572),(56,257509664014224383753630941189),(57,38388006963242140734758953),(59,2535581006038756245751482861297724),(61,16710942817),(65,38387896273766103323918406),(66,84121834545192),(67,124825391327875845083963430),(68,8486515702033475420313),(71,84121834528808),(73,623994323650948694158238326824),(74,84122371432488),(76,562996687229329437),(77,110511187370024),(78,51344007512731205239976233224437727285),(79,95042366073930910531760063616798252182774048496959494),(80,14899929235),(81,123709756711120),(82,572019281995685929),(84,255041945181172799619887079432),(87,16710942748),(88,255041944849045820856086970372),(89,1080990367828746281),(93,8523413693230765957263),(94,123708950913159),(95,11363757328498583478292),(97,2150173129678328833665701832228880),(101,77379738971039950930772121),(103,9798992004),(104,8892263000812868173969),(105,4685909891720541708343),(106,26297272851903727293145113),(107,1032552009625782555438439956524),(108,2515298598248234991777954761556012),(109,38387564200829983886983176),(111,1270064574820999191),(112,4686035995256873721897),(113,8892344067253683232904),(114,8855477608954727702660),(116,1148539962515472529),(117,1017911383931650100),(118,16980582641),(119,4686036006801745813524),(120,1753174),(121,959367885968515208),(122,117661972979867),(123,139102583947292),(125,1032479775828377674836450123826),(129,136345281011765),(130,2031760),(131,8302025742198798221365),(137,1117016417277452317),(139,84122639949876),(141,111232981829720296198225965),(142,84122639835188),(144,117108257234996),(145,117107988668468),(146,684629066775560245),(147,1416267480067650672121834985191979179359674388),(148,8855396523266553020432),(149,7707828194347000226594525142286382),(150,38387195184879868917915677),(152,1148549861341847756),(153,6789226061979496620145),(154,1148554260596400341),(155,31133049957863237821300743),(162,1121506820416020625),(170,140754199961640),(172,1416267480067610104824027446399264823448043566),(174,127008492937348),(176,136904298168416),(177,1711436586065502237),(180,13245334262552964833289),(181,1121520016971981000),(183,25692699261630871540932613),(193,257519336601526065335468851208),(195,594278926857269683802431062151),(198,16107044889),(201,9150553449942435963012),(206,99135754568062822179741766),(207,8892344071655152361618),(208,71946615422696261450314445896686911492),(226,9408979025202901401653),(227,9372026980363044200601),(230,1153054010859307153),(232,1139542661952872654),(238,1148554259388358860),(239,32038858757267530294009860),(240,446468079780808867878734050117595882135570),(242,6936804518167793008680),(243,11073388584),(245,123709689569481),(246,8338811121961370976389),(247,11074052148),(248,774709854475821097),(252,139104865665236),(258,15435874329),(259,96218475716648),(260,127005338427432),(261,47834460495901),(263,12483674284),(264,124826276857169123924754470),(265,9335070434673411792948),(266,130568674500338612504674366),(268,819750800901324841),(269,631421964071222995438592532521),(270,69520023849405603923410984),(271,1116994424627699753),(275,230484381442216198711414741526715674851204344075051026),(277,8486484173537817460935),(279,38387564205347329960124464),(283,1144051204818452534),(284,1148554810285105371),(285,72542264363734361841147932),(287,6789194543930004275240),(288,123159664394264),(290,828753601908244520),(292,828759099466383400),(296,765081100343942785382335553577),(297,64080447983982726102556724),(298,114860497212371975625351241),(300,314474552969101674194794111049),(303,12215058486),(304,1139508573870653492),(306,140204578291884),(308,2072728),(309,122112945239815046927032358),(310,9408924968811555791001),(311,139103321653272),(312,1153060607929049303),(313,139649050722388),(315,1139547061341659350),(316,118211795386501),(317,26297162171439285639913479),(322,1080987619922878617),(323,77380661425349872177651920),(324,14094753694022233456687),(325,33854018585804027250221100),(326,1148555357826039958),(327,9663881232),(328,1013429776952729672),(329,968358042457481349),(330,16644177949),(331,1040455772696813703),(334,7010591510956648611986),(335,1148531717184864401),(336,8191322727319388422278),(341,13577312601638340780073),(342,31133049917338539434254358),(344,1117016417613045964),(347,16711360564),(349,139100905914420),(350,103064763508823717417771046),(351,132504910110856),(352,1085481873097220241),(357,1080961229026328617),(359,14647097636781151133702),(365,767554863178799545422083964932),(366,1139543212849635529),(367,12550823988),(368,12013690932),(371,65965028594442885849791366539604541461),(372,563000536660877332),(373,116558433525781),(374,1080984321119551632),(376,16711360552),(378,309517049897614463419134705680),(381,1148544363515273416),(382,1878069770600489013),(383,314470925970277389025424105497),(384,633902378470167534938625310772),(385,846779546632224820),(386,77682818931132251730288692),(387,828760198978109492),(388,846774597487591476),(389,846777896022474804),(391,1013427027905290373),(392,84122774044726),(393,3657476037802967013552518815928230494878187526),(399,2109625640725028670359478737354774),(400,8302016734450324480084),(401,15938549880221713530900),(402,1387177408398270484),(403,138552692973661),(405,4132561606655657492524),(406,15033172055),(407,20290020555591709126856521648341308876485720053723279682224132),(409,109411205955716),(410,136901614051380),(411,12581242458804897357860),(412,140204444623073),(417,139100906020916),(418,124257967702056),(419,136901614051368),(420,487301963811353665401371977905545115148325),(421,990909030103982132),(422,689133216293068933),(424,1144046810798473288),(425,130870721258093759498199066),(428,14362001433),(430,959382182505422900),(431,968391031027605556),(432,1396185707164614678),(435,1148550411231879313),(438,1711436584052023325),(439,9445872477611964604468),(442,15033630744),(448,14020088508101261893661),(449,12819292332),(450,828760197904244788),(451,4612235508163019161636),(459,1040451924875976851),(462,1153045214631993548),(463,17114325164),(464,594257162724064806676216750104),(465,1148550411634614478),(467,1022418281489924148),(468,2576175536713622981926657091674158),(471,1121528813467148328),(474,6267574083974059259697620790468649),(475,26374619235),(484,8117526743274465820724),(490,8855396536463914467380),(492,959382182840803380),(493,905324690439970868),(501,11363757328498919055401),(504,990910129816936500),(510,1711436583985127484),(515,124258303909940),(516,1062973771168653364),(517,963883583378350214),(518,9408911438769273659538),(519,1035945575462789254),(520,1139532216055480524),(524,18777455038867376406279992088407121925),(527,136354543165644),(532,8486403077402335715352),(533,936832844864520327),(534,117110337478708),(535,1085487370789486725),(536,76775940166535082154901577),(538,1148541615004664012),(540,828752501658509364),(542,548888),(543,572010484829167686),(544,15053020595190753755202),(545,1085494518420775117),(548,7707625168250699820634121687228469),(550,136892821864476),(551,89464347903039054343880709),(553,117111142899764),(555,123709689569425),(556,114860939934234693262360653),(557,1711436586065436741),(559,1117010915356762244),(561,1531277205459083332),(563,123709957972109),(565,623994323872359171437967605800),(568,140204443902048),(570,11806479219254102499369),(573,968391031631585332),(574,1085484618385784856),(575,1121514518138265747),(576,828746454008889398),(577,123159664861280),(579,569507428882049346893318266934),(580,959366786456289334),(581,140752589652175),(582,9372026980363044200594),(583,1013430326977044532),(584,72846562344937013403631668),(587,140754199715892),(593,38387453524891682654838822),(602,140202162569369),(603,8302030245798761136152),(604,932355635596632200),(609,1835160),(610,950360687451996212),(617,13208377720164351336521),(624,12618144960200965808201),(627,7859002109165579575348),(628,549486988999696413),(629,4685864854623078293529),(632,981902380739747986),(634,132506654711860),(641,14227914836),(648,1135024217777578132),(649,84122706026505),(655,124825391327875845084078121),(657,33853944744784538091667500),(658,1139537163924963430),(661,4685864854624353722423),(663,102767844941436704780861492),(664,1148542163887808564),(665,140754199715880),(667,1387155418165714973),(673,968391031363018887),(674,10268893316),(675,120960574496901),(678,1139543211977023664),(679,118211393142937),(680,1121496372974362665),(685,8322211925),(691,1121512867729408024),(705,968391028141760564),(706,1153060058173178063),(712,1121528813467148340),(728,15384998935372755279892),(732,89464532510094128935411720),(733,117657945423901),(735,38388006922706995309355049),(741,14362132566),(750,1013423728363749521),(753,828760198239789108),(759,77682818922123403543650356),(762,140752588628061),(766,68725181423645),(767,16711606312),(768,38387896273771601955577897),(782,4686036006804967055413),(783,69517404073944176476626992),(789,122060220711091),(800,1135039063399170220),(809,13503521126143398363182),(810,13503584177088541343790),(819,1080995317645164718),(825,38388006882169101574660118),(830,911223011752229737491532685329),(839,38388006895679900456771609),(869,15385156547615750807578),(875,684615868541739032),(878,973058653721318497156032217154),(884,119861063303365),(885,4612077878327770497053),(896,89462466222551896017911816),(898,262470492369558262365773406226),(901,4685909891718528278550),(903,117112150016197),(927,2535563671855448907461402672087084),(929,1148557009912447183),(932,1769950938648330244),(933,1787965337157812228),(936,1823994134176776196),(939,76171182036763894597722162),(941,16980582625),(945,1540300897656692758),(950,15905955972),(951,31435871731117794429165575),(954,500950147141244817284760284631219472728112),(957,4685981958111478079561),(964,139104395993301),(966,3350811),(972,33854018585804027250196524),(973,945894393560867997995703713862),(976,1711436586065731629),(983,3547433),(986,1783483730447679532),(995,819723857362862133),(998,3547445),(999,16912982191),(1004,3547447),(1006,14942340130748496445506),(1008,314473646274736963220564008998),(1014,3547457),(1015,138554573168781),(1021,2576128491667288936085707345477676),(1025,279805582112943788293202976836),(1027,1121528813467394201),(1028,27381252195),(1030,14610298737421724516418),(1032,1143998428126150782),(1034,1135039062661013700),(1037,524924964663896920307452592181),(1039,2031641),(1043,140203706269883),(1045,31435871731111196889522201),(1053,12618036865013211799574),(1065,3449191),(1066,3481959),(1067,14698602646),(1081,3481969),(1085,1860053722890649650),(1101,51177427936563469212387987540404125700),(1114,3800421132487614603289),(1128,140752589643989),(1130,126454038577249),(1133,136354073264332),(1148,136904298405940),(1151,1085491218744549509),(1165,14093884491596093415511),(1166,25388807397082652290990086),(1169,14647106643980540108804),(1171,123709488152729),(1174,126458870415385),(1188,1117016417478811854),(1189,138553499295951),(1205,115758705980227952252215369),(1208,38388006967746290587762729),(1212,114362699776135),(1213,1121506268646277172),(1214,9187433413538822389784),(1215,126457260597391),(1216,421967748591700400767235875257951832915972),(1219,20771337599837721755763337266649415684),(1237,123705259704344),(1238,8892344063958235422865),(1243,1040435979809603719),(1244,4686035991408582983709),(1245,421967749342211455522458759613479662010372),(1247,124826276857168573095288894),(1256,15435874401),(1300,132506655056079),(1303,905307647674294295),(1310,12618036868861838114889),(1311,12618036870511105556559),(1314,1720444885033271358),(1315,1540282755446382614),(1317,124826276812127629019258942),(1318,215423632351545000857203523588),(1321,3383639),(1322,628933990896997336276363714585),(1323,255044061059611549399232200712),(1324,3383607),(1325,3416445),(1328,136349710737540),(1336,1013431976714641553),(1338,1531274456680013844),(1339,140202162667673),(1340,3383679),(1347,119859049816219),(1349,1067469668241768532),(1353,31133234447846165530722324),(1361,7261734054629468728253337029066822),(1363,257522661221276443965124845590),(1366,3416405),(1367,4685981958111276490793),(1371,3449173),(1373,38387195238940657773371433),(1375,101715093651496),(1376,1153054010859233485),(1378,1720444884831944759),(1380,3137857),(1382,1992356458997280194564),(1390,262470492037476332793191841836),(1391,118210788794515),(1394,3416373),(1396,8154397711225463046279),(1402,1117016417277452433),(1403,3514709),(1404,140204713124024),(1408,3383655),(1410,123709353992340),(1412,38388006967746290453504048),(1413,140754602959056),(1416,72846562295392469364818062),(1419,115465033918152339079282710),(1428,905307647808536721),(1429,1017931177758515355),(1430,110513267875975),(1431,38388006873147058443141158),(1432,1179745),(1433,15033171993),(1436,1121498015665127448),(1437,10201341976),(1439,1396185707164614694),(1450,140754199961753),(1456,3449161),(1458,38387896201690914952200230),(1459,15385147574503101579341),(1460,3800421137435417001991),(1461,421967749342159458715783104809592705564676),(1467,16912449633),(1470,4868370109736605151514842136494226),(1472,1387141674270367780),(1474,12618144956902162448454),(1480,9371945888628964769934),(1485,3121495),(1486,3514711),(1491,12544222866021097775177),(1492,17046683673),(1501,1711437685778513980),(1504,1540282755446382662),(1505,1245281),(1508,116556621946973),(1515,34155733401264832295256072),(1519,4612068869479382556701),(1522,563000536660877337),(1525,1040449725516685447),(1528,140752589668557),(1532,1153061706366836799),(1535,563003285439946777),(1537,9482775003198496850098),(1539,2576128491667288976621953020477446),(1541,15385147558010427047996),(1542,1157562001888608368),(1544,1391682107537244198),(1545,111225861386506744732450857),(1546,3481929),(1548,1153061709319733421),(1550,123709756711113),(1551,1121500773102067859),(1553,2064508),(1554,136901479833736),(1559,13422567496),(1562,140203706245310),(1565,136901479833748),(1568,841831266642862133021270769670),(1572,1148541614467260563),(1575,140203907621065),(1582,15790975927630359339028),(1584,122055791108238),(1585,4686035991410395086877),(1588,16711606425),(1590,7674534665130284777605),(1607,12544348966810663755796),(1610,13577312605488242360361),(1611,136905372737720),(1614,8855391987228580683805),(1618,855785096552194183),(1630,1441214007326769193),(1633,101166278189191),(1640,140752588628049),(1641,1139534415078768788),(1647,124257968619629),(1655,2031713),(1664,108202919607636519171989542),(1684,101167351931028),(1685,1720444885033402430),(1686,93701196901639459355156502),(1692,1396163717401862163),(1694,999903580948406407),(1696,108202698242201285109932073),(1697,17614218290707897049534109230584750124),(1714,13208337187768711176199),(1718,210015244607582),(1733,1148548762098712766),(1741,1153060609002537147),(1743,127008694263955),(1746,1535794549719973938),(1766,17114800369),(1769,1396172513025081391),(1774,2031768),(1777,1711436586065690677),(1782,13422362649),(1784,139104932864184),(1785,140204444491960),(1788,1139534415078654100),(1790,15089819494550180372486),(1798,262470492295739760873408970758),(1804,101165338599559),(1806,14093884491596093440062),(1815,15839584420),(1816,140204444623032),(1819,118211795796118),(1834,137454457340082),(1835,1387141674270367764),(1839,8191336258459235664014),(1849,9482747966750479745108),(1855,9445881521099398504670),(1856,15385147558008279416877),(1859,131957436235919),(1862,17614096554156082120619024945135108102),(1880,122060220833927),(1881,17114800353),(1887,16712081633),(1891,2150158272886700134584118252052486),(1897,120410818699412),(1901,1013428127148482695),(1906,15237573608719084118071),(1915,117111948648646),(1920,1135039063399170237),(1924,1819512527802261548),(1939,14161494171),(1947,119687567288493311217205314),(1954,1117003218775326857),(1958,1441220607819104301),(1961,14093884498193834369086),(1981,101167351931016),(1999,13208422760010325221414),(2006,13577312602189103489072),(2007,1117019159009239113),(2011,45943793214225388021391384),(2012,14905446623357811671084),(2015,14093884496544566591535),(2016,1387137825308483604),(2018,83568588398613),(2021,38387195238940657974698025),(2026,108202919607636518030991401),(2027,12214607926),(2029,13577312604388730732585),(2037,1148554806459515033),(2041,136901479374872),(2060,684615869078872088),(2069,1835033),(2070,12214255641),(2083,76171181955672715442585733),(2087,1148554259522642124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2599273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d44db82ed150d 0x3047698af4811b 0x1744010808d000e 0x860a581ab035e) (w 0xa3400386d500d5 0x844a4857b017a 0xe9410d81af0072 0x164004814b0b56)) (q (w 0x33bc5078ddd0086 0x115a010c9f1002e 0xe62e985d90b3a 0x2450081030041) (w 0x10e0f885ea8043 0x10a035c1b71221 0x10ac3b680ab08da 0x4c1878059000e))) (q (q (w 0x283c6ee802109a2 0x13440098b0519de 0x33bc5078021020a 0x126c3218d2a8087) (w 0x222c207838b14f2 0x2f42d485dd0172 0x10c2a989491776 0x1e2451b837f0296)) (q (w 0x24500820b13e2 0x41426889111472 0x33bc50780170042 0x110c00940439bba) (w 0x82c4f884d10146 0xa540048a010042 0x33bc50789110086 0xa241a98798811b)))) (q (q (q (w 0x29e469582670302 0xe2c1c181a90fda 0x177405c88971116 0x25245dd84770b52) (w 0x27c40a5808d0aa6 0xdfc36182950416 0x10c2f68065146e 0x37740048a011472)) (q (w 0x19b400b8cef141e 0x7e2021c9110042 0x413c0e640198032 0x2a8a032c7331582) (w 0x1a84428812f0b56 0x15b437585b11526 0x231c03289f1021e 0x286c1f4860f00d6))) (q (q (w 0x33bc50780591402 0x28dc488837113be 0x5c01080430032 0xa1c73f40178012) (w 0x1ccc00cc5a70976 0x33bc5078021002e 0x33bc50783a30086 0x5e00b80210086)) (q (w 0x861d68ac91a55 0x5c004828503f1 0x10e6ee8cef141e 0x2bdc27f83c10875) (w 0x136c087856d18ba 0x28dc1bf828513e2 0x2450089110086 0x25c6778a0f099a))))) (q (q (q (q (w 0x10e00b8ddd020a 0x5fc096800713e1 0x16410f80731c32 0x19b400b80971472) (w 0x4140218277146e 0x246ee8cef141e 0x26b202cc9111346 0x25244f880990782)) (q (w 0x9dc51b814b01c6 0x16400489110086 0x283c0828017012e 0x4a02ccddd19de) (w 0x25c2668059057e 0x283c0828043002e 0x10a009cddd19de 0x33bc5078017189e))) (q (q (w 0x1dec48040138026 0x5e4878909122a 0x2352021c60b05fd 0x3c400b81b50742) (w 0x166009802b0012 0x5c02c81b511b9 0x4c015800901e2 0x5c0da88f080b3)) (q (w 0x24078802b00b2 0x2ccc12040598026 0x166004805900cb 0x3401181bb002d) (w 0x4c015800900b2 0x190c3a181d0802f 0x7ec1cf80291832 0xfa41a381c5056a)))) (q (q (q (w 0x243c48488fb0d72 0x2f0c63481bb01ee 0x2407880170e52 0xcb461780130056) (w 0x3ca014c00901e2 0x2df202cc095068e 0xb8c172872700c2 0x3fac1d2814b0d56)) (q (w 0xf0c76340618b0e 0xba42c4858d16d2 0x240c03b84db1006 0x12b448588fd1792) (w 0x144c72b406b85a6 0xab412880a9025e 0x2cc40358059056a 0x242c015890905a6))) (q (q (w 0x244c4668373095a 0xcfc015806080d7 0x4cc70c800680c3 0x1dc1938b3100e7) (w 0x1ac47d833f00c2 0x244c0df88cd06e6 0x6ec482890f1212 0x5c009802b0012)) (q (w 0x19200bcc2f0052 0x9a200bc0170012 0xac004852500ba 0x122446b40298026) (w 0xac0148a1c80c3 0x17447740298026 0x1de63488f080d7 0x23aa046c05d11c9)))))) (q (q (q (q (q (w 0x174481409780ba 0x233400489050ab6 0x3e451780628133 0x94402e8e571206) (w 0x23ec04c837305e2 0x6fc4668b31028a 0x241448789091216 0x4c01580090376)) (q (w 0x2403280170826 0x17642bd839c802f 0x19622b8b0a80c7 0x238204cc7310472) (w 0x58400940a3801a 0x6dc46040ab8b7a 0x82c4f480590183 0x235a062c02b11ca))) (q (q (w 0x316062861d05e2 0x12606282f10091 0x187436184e91329 0x2fc419084d4818b) (w 0x8e42d58b0b0b0a 0x31410589f50e62 0x3840cd80ee818b 0x2c2c22b80c0818f)) (q (w 0x31c50f87310472 0x175a071c02b1336 0x18e468845700c6 0x5e40bf808b0621) (w 0x18c0008e19000e 0x187446b81b71166 0x1b82073c6db0b7a 0x225c6a086990336)))) (q (q (q (w 0x3f408581a110b2 0xb4c12883eb05e6 0xaac09540ef86e2 0x127426a85531fb6) (w 0x2c2c0318bf10ba6 0x1cc401580b30b56 0x1fac43987e714b6 0x15ec21a85d681e7)) (q (w 0xe6398803908ae 0x8e401c81b71165 0xfa407380ef134e 0xac15a861f01c6) (w 0xe406289e88073 0x1b6c02480b30416 0x5c009802b0156 0xe600481b30146))) (q (q (w 0x2c2c14881b71171 0x18744f187310472 0xe44ec89930156 0xe600b80130056) (w 0x302024c5ff0025 0x34a461280070102 0x20601588e5067e 0x15742b787fb02b1)) (q (w 0x89a060c127017e 0x246c6098c9508f2 0x29e4439879b1a02 0x2eec44588931602) (w 0xe5406080fd0336 0x19144b8809d071e 0x3061f482b506e2 0x1960db8065114d))))) (q (q (q (q (w 0x30447887310472 0xad4009802b0c3e 0x31621e80090146 0x37cc0db80731195) (w 0x187c06080c5067e 0x10f410585670102 0xac05980090146 0x2ac02482b50026)) (q (w 0x307c0a5829c80e7 0x37cc4f189710716 0x1cc4ec88dd067e 0xac01c80ab0092) (w 0x6cc1b880170026 0x1ce0db81288073 0x403181b71189 0x16f4169875700e6))) (q (q (w 0x23ac05586db0026 0x5c00481b30072 0x18e19f80728003 0x2ac00089a1193a) (w 0x4c0d9803911d6 0x2ac00b4001802e 0x235c30e89aa8073 0xac0d9808d050a)) (q (w 0xe40008013002e 0x37cc01b8a1e8103 0x23944cd89e9068e 0x24c40840378056) (w 0x23c41a3809b02fa 0x2ae75986db0c3a 0x26c049831102f9 0x1b6c05588d7068e)))) (q (q (q (w 0x4c04081b3006e 0xde01c8001002e 0x23140d9805911d5 0x2eec51a4059836e) (w 0x1f3429988970e62 0x6cc2b6853711d6 0xdc4d0805913de 0x4c01c837f002e)) (q (w 0xa142a840378092 0x400b80130093 0x342dd4059806e 0x31c50f40818012) (w 0x94429b40939336 0x2ae30e89f5145a 0x24c05585fd1329 0x4c01580811d66))) (q (q (w 0x23ac2388a348103 0x26844f781b3025a 0xac02c80811432 0xe400b80130b7a) (w 0x6cc0464059806e 0x318419940818056 0x25e401a84950a22 0x10cc2e484b70af6)) (q (w 0xf4c35a810703d6 0xad436d8c69183a 0x6cc03b86450c1a 0x4c0008eb30102) (w 0xdc01c8059002e 0x6cc2fe8566806b 0x4c02c8039006a 0xcc6308124806b))))))) (q (q (q (q (q (q (w 0x10ec2888011092a 0x7ac2e4857b1dee 0x30741e986b5020e 0xde03186db0067) (w 0x23ac0db81451189 0xdc4f7856d17ca 0x401c8059006a 0x2452000c0170026)) (q (w 0x2424487861d1d66 0xe4009844d0056 0x11d201ac001002e 0x3cc585801117f2) (w 0x1cc411c80f9160a 0x1241288915064a 0x2448288fb0476 0x242c47e802b1212))) (q (q (w 0x243c01c803506e6 0xde00980170002 0x76117891b0039 0xa3c00e80991229) (w 0xbc448889f037a 0xad448588fd0b7a 0xac484890f0c1a 0x1c694401d89e6)) (q (w 0x25c41c58f7b194a 0x233419f8df3122a 0x24244878373003a 0xa14019401d8056) (w 0x241401b801d1202 0xe400b86db0012 0x760098001006a 0x1c409b80bf1135)))) (q (q (q (w 0xe5463488cd05d6 0x245411d809d12e2 0x7448184db1d66 0xdcc01a82b50c1a) (w 0x242447e890b0072 0x5c0008905121e 0x6009802b0012 0x287a00bc06b13c1)) (q (w 0xb9c549401d94aa 0xbe26d82d31246 0xce28c80b10a2d 0x383403e84a50845) (w 0x28fc0e085891e6e 0x136c3ff8825147a 0x35a01ac7490eca 0xb3c43180351d02))) (q (q (w 0x136c1698b691bfa 0x4440808bff06e6 0x217c02887d0806b 0xed401783eb16d6) (w 0x136c1698b6903f6 0xbe174811106e6 0x2dac135807f0e01 0x1f443d387650382)) (q (w 0x7ec07d87510e92 0x2ffc26d82d316d2 0x237a01bc1110202 0x304419240398082) (w 0x4a020c2d303f6 0x1cec81540498d6a 0x12600980010092 0x35b2023c047019d))))) (q (q (q (q (w 0x16630b861912d6 0x29142dc838f0655 0x228c6f1845b0512 0x2e743f687af14b6) (w 0x295c28e882d104a 0x1b0c1b983e90c1e 0xfc75f89d680c7 0xfbc041406b837e)) (q (w 0x4a038c5950c9e 0x4a03bc0011b9a 0x24745c0407b80f6 0x233203ec2d305e6) (w 0x6ec02480130a66 0x4c39a8b7680ff 0x1f0c03e40818002 0x1c2c525813b027a))) (q (q (w 0x163c0dd83730726 0x23ec00480490146 0xbc447840838376 0x1fc04080130106) (w 0x4c7f9804900f6 0x8dc478407f8092 0x20e0248b3a8103 0x1d2c03480dd1f81)) (q (w 0x155c40684490a46 0x20fc37086df08b2 0x209452987cd14b6 0x14740378075105a) (w 0x10f4000866d00c6 0x194436183730b1e 0x28c1f482590c9e 0x18e30780090092)))) (q (q (q (w 0x76c3bb86dd070d 0x1be21e8acd027e 0x20fc03484590891 0x1bc0fe80871116) (w 0x19b42708b8509c6 0x3f2c2c7843d0002 0x193c32886c306e6 0x12405183e904b2)) (q (w 0x1be031860f0012 0x1a4451838f1489 0x19b40378a53173a 0x1b0c1b9858f0002) (w 0x12405182590ca2 0x3f5a034c60f0012 0x2402480a31f96 0x38640038c3a80df))) (q (q (w 0x2d5419f87351192 0x704009800100de 0x35942ab8e8c800f 0x215441f8bbb08b2) (w 0x20944148a5314b6 0x1a8c16b864f170a 0x18c03482590d42 0x16400383730d86)) (q (w 0x1ec30783e91f96 0x28c2c7807f087a 0x1e04180090092 0xac4f48fcb0071) (w 0x28c03f8013000e 0x1ad2003c0090092 0x4c000866d181a 0x1594013851e80b3)))))) (q (q (q (q (q (w 0x1f0c3e483b5182a 0x4ec09e81bb00fa 0x28b421e82d3055a 0xac50f83e90c1e) (w 0x2402480a30026 0x1fc003805906e6 0x12400980070102 0x1c6e68000800f)) (q (w 0x163c1a840078026 0x11f400040278002 0x4c1788049000e 0x14cc40d8e7280b3) (w 0x237c01c858f0726 0x4336805913ea 0x2402480a30026 0x16600080131b9a))) (q (q (w 0x2402480270145 0x12407688ee804f 0x2762031c0130002 0xa6009802b0052) (w 0x2b940dd800500f9 0x2d9409d87d10d82 0xe4c3858b3f07ea 0xb4c00383511576)) (q (w 0x7ec00480490146 0x4009873500b2 0x5c00380270052 0x182002c0070092) (w 0x14031801798d2 0x160248013000e 0x4c015803b143d 0xd42013c0010cda)))) (q (q (q (w 0x1b6c00080270b7e 0x4024847c8053 0x4c0028029002e 0x373402c8049000e) (w 0x1a32002c0130002 0x2a2c45d8643099e 0x1f6445281c10e1a 0xe4c2df8b3f1ce6)) (q (w 0x433689f50b1e 0x7ec16980090146 0xac4f480490072 0x144e98dcd0026) (w 0x4009800700b2 0x2cbc2fa8030800b 0x7ec1b982d30726 0x4c75f8000800f))) (q (q (w 0x2402480050482 0x2d942c385d4800b 0xe4c07086c30aa6 0x3734478401785a6) (w 0x28c06980010026 0xba2014c0090092 0x287c51683e9006a 0x433680130056)) (q (w 0x34c2ad8561087a 0x1400480490146 0x400983471c62 0xba014c0050052) (w 0x287c51683e90c1e 0x433680130056 0x34c2ad8561087a 0xbe00480490146))))) (q (q (q (q (w 0x60c18d8223066d 0x170c28a8705174e 0x1f4416785891e6e 0x1584174810106e6) (w 0xb4c014827b087a 0x28c002855b09b6 0x3692018c0090092 0x105440684630d8a)) (q (w 0xf9401885c7094a 0x156c2b082e9059e 0xb4c014827b087a 0x124051800509b6) (w 0x3cda018c8410012 0xb3c0188bc1033a 0x10f42ad856105d2 0x136c169802904f6))) (q (q (w 0x2402480a3000a 0x21ea018c8250ffe 0x161c28a88171a5a 0x106c20b85c708c6) (w 0xd62ad856109b6 0x2e9c2118229066d 0x163479b85c31c1a 0xc401a8bc10b12)) (q (w 0x1f443ff88251082 0x1cbc33680511012 0x37f41b9802f0002 0xba4167885f0202) (w 0x9ec21e855b0ac2 0x1426d82d30052 0x285400480490146 0x3f52017c0130056)))) (q (q (q (w 0x183c6e98a3f0caa 0x1f44412885107d2 0x217c4338051005e 0x9ec1b982e9059e) (w 0x19b416980d30052 0x158426d843d0002 0x2402480a30ab6 0x29345234029800a)) (q (w 0x287c412858f087e 0x266c19f8e3105fa 0x4009802b11ca 0xba408881010052) (w 0x124051855b0ac2 0x132014c0050012 0x158401483e9087e 0x12405180050ab6))) (q (q (w 0x3eda014c0770012 0xa412083af09b6 0x142ad80130002 0xbe00480490146) (w 0x1cec017815511ad 0x1240148241075e 0xbe00080130012 0x40098dcd004d)) (q (w 0x3734516832e804f 0x156c003860f07d2 0x1d4400080130e76 0x248c433827b0276) (w 0x136c169816f055a 0x140148241005e 0x12421e80090146 0xbc0518025004e)))))))) (q (q (q (q (q (q (q (w 0x1e0048049000a 0x12405186d70ab5 0x156a013c0050012 0x2405180052032) (w 0x3f041a440318092 0x21443e682f305f2 0x10f453a85b11042 0x239c002855b06e6)) (q (w 0x183c00480a307d2 0x124009802b11ca 0x140188fc5005e 0xac5aa899a8063) (w 0xc400380010e76 0x12401482410026 0x167c00840358012 0x174c2ec848b098e))) (q (q (w 0x4c000873b0aa6 0x2402480290482 0xee5aa899c8073 0x138451e8cd103c1) (w 0x22440808a5316c2 0x1c45dd82e91116 0x439d84db0d86 0x4c002855b06e6)) (q (w 0x28c1f480290482 0xd430780090092 0x2d544d3402f805e 0xc401d8039005e) (w 0x904000873b000e 0x4c00480490052 0x1e00980011b9a 0x287c4cd81bb0059)))) (q (q (q (w 0x4c0158e3118d2 0x2402480a30002 0xca014c027000a 0xbf4016858f104a) (w 0xa400384db13c6 0x17f40138013068e 0x158417481110202 0x2402480a30ab6)) (q (w 0x26c0bf4029800a 0x9c00983470052 0x156c2b082e901f2 0x1400480490146) (w 0x400983471c62 0x31a40254029804e 0x19b4009802b143e 0x28c00280250002))) (q (q (w 0xb601380090092 0x163c5dd8b9b0065 0xdcc26d80130102 0x158417481110202) (w 0x2402480a30ab6 0xbe014802d000a 0xbc0708a2d006d 0x10f4000866d005a)) (q (w 0x158401482e9000e 0x2402480a30ab6 0x8c0098dcd000a 0x12405180270002) (w 0xcfc02540298012 0x19b40158a1f0d7e 0x1240518005004a 0xa41d7873b0012))))) (q (q (q (q (w 0xb60008013004e 0x4040888569130d 0xb4c02080e116d2 0x40098027075e) (w 0x1b0c26d80710052 0x12405180050ab6 0x201c4c9402f8012 0x1c4ed89e3005e)) (q (w 0xa40008013004e 0xbc3e34007805a 0x12405180050ab6 0x1afc19f802d0012) (w 0x9c00080290e76 0x2f7c48a402f8026 0x1426d855b134e 0xcfc00480490146))) (q (q (w 0x4014873b0d7e 0x5a018c013004e 0xc4017899d03f6 0x1c35f84cb067e) (w 0x28c002855b005a 0xebc39d80090092 0x400980270052 0x600080131b9a)) (q (w 0x33a002c5810821 0x367c2464007816a 0x4e13880ca8013 0x5e39980190745) (w 0x334a00cc4050a9d 0x2e42013cdf90e1e 0x2b7c06740298582 0xc12016cbeb080a)))) (q (q (q (w 0x64c0008497066a 0x13941f88583000a 0x9a002c0011846 0x9e2a383c9017a) (w 0x33bc507857d0695 0x79c55f84c505e2 0x125a017c0010242 0xc667780010e6a)) (q (w 0xce4ee8aaf13b1 0x3f2c0e0806d1181 0xce000858f0066 0x31a424484871341) (w 0x33bc01583350066 0xbc02e81210062 0x1024530402f8002 0x13142f7830a8063))) (q (q (w 0xcd424b8af904e6 0x484279802f19de 0x9a017c001001a 0x48401784830afa) (w 0x1661180050002 0x9e000803d0d75 0x1542008543086d 0x9e2017c00107a6)) (q (w 0x146ee40338246 0xde0008056806b 0xe600083431b35 0xd4002875b0985) (w 0xf435b40059846 0x17c0bd40358002 0x9d40678085047e 0xd7416f838907be)))))) (q (q (q (q (q (w 0xc2c26283070872 0x1436d8121157e 0xee476800103ce 0x1ba2020c6450c01) (w 0x2fac0678397005a 0x42c1835f09ca 0x6dc01488c6805b 0x2444115897f1462)) (q (w 0x123c296860f0082 0x283c158845f1436 0x11ec2c1802d13be 0x17436186ff061a) (w 0xec0068001000a 0x2e414a400d99de 0x107c05e840f1622 0x286c30086431222))) (q (q (w 0x123c008850f0d86 0x1a2401840298002 0x2e406882c11722 0x107c2eb81b7118e) (w 0xb62ef84f51222 0x1437f830d0052 0x123c00884bb00ba 0x33bc0118121160a)) (q (w 0xb450d40298002 0xc3425d80290c1e 0x2c1424780110dfe 0x277c67780230242) (w 0x175a008c00100ba 0x1cf4488841f0226 0x1437f86db0022 0x8c0908b05091e)))) (q (q (q (w 0xec006800119de 0x33bc241400d91da 0x8e1ef90468023 0x1c5479382e11ca9) (w 0xd3414f81a9019e 0x197c41380b90242 0x117c29440298002 0x139423d858303ba)) (q (w 0x2a2016c0010146 0x12bc018c0790566 0x4628780108077 0x29840b881ef0045) (w 0x2c2c24d87190bba 0x231c57a806d0172 0x1b6c2f6840f036e 0x4d420f805d000a))) (q (q (w 0x2c1446d80bd1222 0x8e000848f0242 0x298420487ef18d9 0x2bd405c8b0b0052) (w 0x286c2ef81b7118e 0x236c48880bd0046 0x123c5828135083e 0x28e4016850f0022)) (q (w 0x3400286db0242 0x7d47dc400d8002 0x23b2008c31d0632 0x4019400d801a) (w 0x3640f800c8047 0xc3ee8d430021 0x2c5c16d83c5061a 0x15c4d140118ec6))))) (q (q (q (q (w 0x2372006c001001a 0x40068029856e 0x161c758805a805b 0xf8c6a04033948a) (w 0x4bc3508e370093 0x1f64429831d062e 0x183c01988a5113e 0x2ce4472839303f6)) (q (w 0x401586bb056e 0xb6017802c8067 0x44788741092d 0x33c0988eb08097) (w 0x136000847f08f6 0x9c01180330009 0x23aa016c02d001a 0xce46b88e50082))) (q (q (w 0x1466e682b711e1 0x1341ba40558002 0x8c00286db0096 0x340168055005e) (w 0x3ac405080ce805b 0xb4025c16b00a6 0x340518023005e 0xbc025902a805b)) (q (w 0x32011c00d0046 0x8c1ac402f804e 0x3f2c6174023805a 0x902016c02b13a2) (w 0x12e287802d1d7e 0x814026c8b51bd9 0xbc01580230096 0x25a025c00d007e)))) (q (q (q (w 0x342c7802d155e 0xf5460e81ea805b 0x243a029c00107a6 0xcc020833500e6) (w 0xb412080530166 0x8c287800d0056 0x12c00286c3005e 0x139c2a2402d8002)) (q (w 0x48419a817902fe 0x34015802d11ca 0x14c506402d8002 0x1f644528f5313ba) (w 0x4e445a81fb063a 0xac10280050d1e 0x12c0168393001a 0x32016c02f0046))) (q (q (w 0x2f0a019c00100a2 0x4014404b80ba 0x403688c48053 0x1561f48aa680a3) (w 0x5ec028806717ad 0xfa40fd8121066a 0x4bc59d80010076 0x12c059802900aa)) (q (w 0xbc006802b0046 0x232a014c02d0066 0x37cc48a81b700da 0x40068121066a) (w 0x8e403288cc8077 0x90401d88f10e62 0x8c287800d0052 0x11c2014c02d0066))))))) (q (q (q (q (q (q (w 0xa44728a1f13a2 0xa6016800d0056 0xbc01488b500d5 0xce4496800d0046) (w 0x34015803f003a 0x8c014802d005e 0xb60df8028803b 0x33c4a583e3030d)) (q (w 0x18341ec85071056 0x114c40a8a0d0d5a 0x1b6c1e983d500a6 0xb40268001000a) (w 0xbc0118029003a 0x141028028800b 0x1202002c00d0056 0x235c0908b39085a))) (q (q (w 0x40b4000800d000a 0x160008057000a 0x36067808f0439 0x81c15d8303041d) (w 0x214124824506de 0x82415d401d8002 0x3404781e5048a 0x421c801d019e)) (q (w 0x8e3068040803b 0x1bfc0e380a51435 0x11c62040299462 0x407c811d022e) (w 0xbe1038244805b 0x2cec00082b719dd 0x94c1854033837e 0xfe00082b68077)))) (q (q (q (w 0xee00080050075 0x1061c981fb0421 0x40f3803d0075 0xb42698c8e808f) (w 0x156c078402d81f2 0x144be8c968097 0x27bc4f389f10002 0xc22026c033000a)) (q (w 0x408b40518002 0x15e000811c80a7 0xb7a02cc00105c1 0x40f7405b8002) (w 0x17e00088f880bb 0x14ba030c0010575 0x41c240638002 0x19e00083a680cb))) (q (q (w 0xc02034c00107b5 0x4203406b8002 0x1be000821280db 0x982038c00101d5) (w 0x44bd40738002 0x1ee000849080ef 0x14c203ec00109e9 0x42c8407f8002)) (q (w 0x20e00083448103 0x79a01ec0010079 0x455f40878002 0x23e0008438811b) (w 0x178a027c001009d 0x423540938002 0x600081de812f 0x2340478edb0019))))) (q (q (q (q (w 0x2140174099810e 0x23c01d800d00c2 0x83a017c087011a 0xa6402c805300e6) (w 0x153416e819f0072 0x1860768a0f0e72 0x18450787390025 0x156c07880ed0bda)) (q (w 0x4e6118033009a 0x1864718ebf11d9 0x28c2009c0330026 0xcc0098a0d0eb6) (w 0x330c12240139846 0x234047800d010a 0xd2006c5ed010e 0x3447188ed0e76))) (q (q (w 0xfc507400d8066 0x2ca446340738066 0x28e448889b90566 0x9b40cf8053028e) (w 0x12449340858102 0x2eec350888b1602 0x24442b68379165e 0x2144ef860f03f6)) (q (w 0xd9c08240498102 0x12604080491472 0x231c55b80631651 0x26e45dd82b31122) (w 0x1514488856d06f2 0x21626d88ff0102 0x1543b7813b013d 0x2444307852b0ada)))) (q (q (q (w 0x2140408a2513be 0x28c26d81fb0726 0x2046278a38810b 0x127401888c6813b) (w 0x1ccc2d58b0b039a 0x27404089df1472 0x1cc02480a3010a 0x1840268013001a)) (q (w 0x17c518400d8066 0x344758033141a 0x33c0298178801b 0x4e59680690a8a) (w 0xcc503802b141d 0x196c1074031801a 0x286c002807d00f6 0x18bc39c80391d7e))) (q (q (w 0x17421740399846 0x5342d2885702ba 0x12675f8a1b1452 0x20c48883c118c5) (w 0x5c51c85df09b6 0xedc77240618102 0x1654329828b10ca 0x222c53c8a451a56)) (q (w 0x26e45dd82a9055e 0x184488856d06f2 0x12405184db0726 0x5c51c804d0072) (w 0xc4040800d1436 0x239401588ec802f 0xea00bc00d002e 0x234717801d0de2)))))) (q (q (q (q (q (w 0x23404b401d810e 0xac5184031800a 0x3600680171432 0x207c0064017a056) (w 0x244200bc0171d7e 0x634006403981aa 0x20412f400d802e 0x344d089991346)) (q (w 0x3eb406c400d8066 0x325433b86c90236 0x2abc01187e510da 0xad41c980410c8a) (w 0x1cc47140178c22 0x7201dd02b0066 0x24c067401d8012 0xf8c296862b02a2))) (q (q (w 0x1c242c386990be6 0x9ba020c6451c3a 0x29e402040498132 0xf46f840419602) (w 0x23b4024802e809b 0x134476801d009a 0x1bfc006866d1846 0x9c476401d8076)) (q (w 0x2442017c03b0132 0x3ebc020888b02c6 0x27c450d89df0726 0x1404682f1011e) (w 0xbc47686c3010e 0xbe00e8027001a 0xbc004803111d9 0x34336801d0db6)))) (q (q (q (w 0x2601d80270dfe 0x260048027103d 0x1b2c3c680df06c1 0x2b7422082d906d2) (w 0x1d6c01488ec803b 0x237403b89de8053 0x1063ad8a1a805f 0xc00b8029005d)) (q (w 0x2401d800d0cda 0xec61180411846 0x36c0b48f9e8053 0x7ec322860d0046) (w 0x2400682050726 0x215c03740298052 0x5342d2801902ba 0x1a7459f40198bbe))) (q (q (w 0x29641c981f51f7e 0x64476404194f2 0xec014802b1846 0x66014802b103e) (w 0x140c014c9b91211 0x643618023000a 0x126004800d056a 0x26e4024802b1221)) (q (w 0x1415a80230a06 0x3400c86c30012 0x23404d804e8013 0x19b4017802711da) (w 0x5200cc81f001a 0x9c00c4015854e 0x140528502805f 0xad44dc89108093))))) (q (q (q (q (w 0x2401780490096 0xad44dc80af001a 0x12402586c30046 0xbe004800d005e) (w 0x3d340b182550039 0x205c44e81ff0fb2 0x1f8410a87e51116 0xfa44df85931ea6)) (q (w 0x10c41c9852b0c8a 0xc43618a1b1f5e 0x27c451288ed1846 0xc00280a303f2) (w 0x2437f800d0cda 0x12640f802f0826 0x2c241c980150945 0x10a44728645002b))) (q (q (w 0x191430580148097 0x140a00ac03d0b96 0x10c484404d8086 0x12c00a804d09d6) (w 0xd402f87371846 0xac01e804706ca 0x3400280870092 0xbc20980090076)) (q (w 0xd60048a00802b 0x2b1439f8c0709ed 0x1b0c26d8a790082 0xda409d813d0a56) (w 0x113c3a4403d86ee 0x70c17a879103ea 0x1e943fe886d0cfa 0xad430880330006)))) (q (q (q (w 0xc4a021c377001a 0x164c28a8c07182a 0x29e401e8ac5103a 0x1b0c51280030086) (w 0xad44dc802f0a56 0x7e46118015001a 0x4f400289f10012 0x7201ec0350276)) (q (w 0x296c5b387a107fa 0x1f943f3864d14b2 0xe4c3618cbd0042 0x30a00ec2b51372) (w 0x205c43682550cfa 0xc44587a50ffa 0x8600686110066 0x4439f84190751))) (q (q (w 0x294c53c804105b6 0x19cc2c9802114b2 0x741b48377007a 0xe4c15a852b1372) (w 0x27c45128c2309b6 0xc002803503f2 0x5430880090066 0x27c2008c02f001a)) (q (w 0x5400880350072 0x1492008c005005e 0xac0018c23002e 0x2401780150022) (w 0x140a004c005001a 0x8c01440178046 0x1b0c00b802b056a 0x1400680150022))))))))) (q (q (q (q (q (q (w 0x15c22f40098012 0x168c396800f00d6 0x5344bf8e5e801f 0x104c17d84b50112) (w 0xc4008cc490b46 0x19b4476808d001e 0x642098087001a 0x28e45008033141e)) (q (w 0x337a007c81f0012 0xb437283c100ce 0x2c045568a5b1816 0x562b687e50fce) (w 0xaf4097806302e9 0xa9c11f81f3063e 0x1a00bc08d075a 0x1e0ba81af00ae))) (q (q (w 0x1f6452d83811375 0x20b441280ff05a2 0x2a4c00f805700ca 0x1c09785451076) (w 0x231c04a80170716 0xde42d58015036e 0x286c1f489110ada 0x23404780311f5e)) (q (w 0x21c006866d0006 0x942ad84db0826 0x28e45128a0f0032 0x1401989f1001e) (w 0x1e0138ddd0012 0x29da007c053019d 0x1143f785e90d5a 0x33c02b805d07ae)))) (q (q (q (w 0x312400d8edb1e8a 0x243368a3913be 0x17b40084015801a 0x2451c8033141e) (w 0x1441ab8f268023 0x53414986b10542 0x2c02b805d14ee 0x168c0088a1b01ca)) (q (w 0x3433680151472 0x28040198009141e 0x2ca414a400b91da 0x13345748a708023) (w 0x5cc06781b7118e 0x4c2a2801100a6 0x362c25c86668023 0x1f3c1cf80ad0596))) (q (q (w 0x17a435780510502 0xf5c02287ef08ce 0x4402b805d0122 0x942f689110b56) (w 0x3a008c9df0cda 0xa542668b29052e 0x177c03689110a8a 0x28e44ef80111436)) (q (w 0x283c476800b13e2 0x3400280330012 0x12c4054400f800e 0x1a744c0401180f2) (w 0x58c1b68381078e 0x296452d8c0b1a72 0x15b465e87e50fce 0x83a009c55b06f2))))) (q (q (q (q (w 0x5602c818b00e2 0x1ed41ee82670c81 0x17449185e70bca 0x343368003003e) (w 0x33c0298014802f 0x2d405b8d8b002e 0x231c0d581af1d0e 0x17b402a8011025e)) (q (w 0x16ac30882b5004a 0xe341c8838b1472 0x289400789110026 0x3400389f10cda) (w 0x283c476800b0006 0x4600280330012 0x43411887af0645 0x99c784875100ea))) (q (q (w 0x6bc59580bb041e 0x4f409d83150356 0x104c2878005025e 0xe2c2ad83790ada) (w 0x300c58540158bbe 0x5dc06780c900b2 0x86430480b5069a 0x3d405d80b50816)) (q (w 0x104c0d581af0bba 0x6dc46385df0716 0x16ac00980111436 0x289400789111472) (w 0x2c476800d0a1e 0x244f88033141e 0x5e0018007000a 0x1274605886f1929)))) (q (q (q (w 0x30d406683c10c86 0x83c0c780a703da 0x6600281ad1656 0x32541e08c0b10dd) (w 0x1744780849d0bd2 0xd8c2788541088e 0x83c132805b00fe 0x1dd200dc66d000a)) (q (w 0x21bc119851b083a 0x302c3d387ff104a 0x99c0f680010782 0x102c30486430036) (w 0x86400c81a30172 0x942ad84db0a1e 0x343088413056a 0x177c1c585ab000e))) (q (q (w 0x3a2000c05d003e 0x412e8661081a 0x15140a481430116 0xe2c1bc856d002e) (w 0x542ad81b7118e 0x16ac00980111436 0x3c30889111472 0x23b40068a25056a)) (q (w 0x27c40198a0f0016 0xc00380050012 0x151469e80ce8003 0x231c000805700a6) (w 0x16ac009838b036e 0x289451c800f1222 0xc50788ed0016 0x27c4003800d0066)))))) (q (w 0x640f80050012 0x4004803f11e1 0xe000803b1d66 0xe00180091751) (w 0xc0008eb30075 0x235c01f89a28003 0xdc000902d0002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  intro h15 h16 h28 h32 h44 h58 h59 h64 h78 h79 h108 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2599273 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,(R Z4130 u60 60),Z956,Z956⟩,Z1800,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z172,Z3841,Z172,Z172⟩,(R u85 Z1110 85),(R u37 Z1971 37),Z2888⟩,⟨⟨Z469,(R Z3949 u78 78),Z469,Z469⟩,Z1331,(R (R Z2143 u44 44) u58 58),Z3225⟩,⟨⟨Z618,Z4043,Z618,Z618⟩,Z1520,Z2372,Z3436⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,Z4154,Z990,Z990⟩,(R Z1839 u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z191,Z3884,Z191,Z191⟩,(R u85 Z1169 85),Z2017,(R u57 Z2927 57)⟩,⟨⟨Z501,Z3986,Z501,Z501⟩,Z1368,Z2207,(R Z3259 u123 123)⟩,⟨⟨Z696,Z4061,Z696,Z696⟩,(R u79 Z1596 79),Z2413,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u116 116),(R u37 (R Z1888 u5 5) 37),Z2803⟩,⟨⟨(R Z349 u69 69),Z3911,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1218,Z2048,Z3105⟩,⟨⟨(R Z534 u15 15),Z4006,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1434,(R u101 Z2307 101),(R Z3314 u96 96)⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4093,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,Z1712,(R u16 Z2439 16),Z3551⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),(R u101 Z1932 101),Z2850⟩,⟨⟨(R u1 Z421 1),Z3930,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z558,Z4023,Z558,Z558⟩,(R u85 Z1493 85),Z2341,Z3341⟩,⟨⟨Z920,Z4112,Z920,Z920⟩,Z1760,(R u114 Z2586 114),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z969,Z4135,Z969,Z969⟩,Z1811,(R Z2646 u123 123)⟩,⟨⟨Z177,Z3868,Z177,Z177⟩,(R u21 Z1131 21),(R u101 Z1985 101),Z2900⟩,⟨⟨Z475,(R Z3954 u78 78),Z475,Z475⟩,(R Z1339 u122 122),(R (R Z2166 u108 108) u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4047 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R (R Z1550 u78 78) u96 96),Z2383,Z3443⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,Z4158,Z1005,Z1005⟩,(R Z1843 u44 44),Z2768⟩,⟨⟨Z286,(R Z3896 u78 78),Z286,Z286⟩,(R u32 Z1187 32),Z2024,(R u121 Z2940 121)⟩,⟨⟨(R Z508 u78 78),Z3992,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1375,(R (R Z2219 u108 108) u123 123),Z3291⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4079,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,(R Z1601 u96 96),(R u79 Z2417 79),Z3510⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1041 u116 116),(R u101 Z1894 101),Z2813⟩,⟨⟨Z386,Z3916,Z386,Z386⟩,Z1227,Z2052,(R u57 Z3117 57)⟩,⟨⟨(R u79 Z543 79),Z4010,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1441 u96 96),(R u101 Z2316 101),Z3319⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4098 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1735 u50 50),Z2464,Z3568⟩⟩,⟨⟨⟨Z147,Z3823,Z147,Z147⟩,(R u21 Z1077 21),(R u101 Z1936 101),Z2856⟩,⟨⟨(R u65 Z440 65),Z3935,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,(R u121 Z2100 121),Z3187⟩,⟨⟨(R u16 Z570 16),Z4028,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u32 Z1504 32),Z2346,Z3385⟩,⟨⟨(R u114 Z925 114),Z4117,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1773,(R (R u114 Z2592 114) u122 122),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z4139,Z979,Z979⟩,Z1817,Z2666⟩,⟨⟨Z182,Z3876,Z182,Z182⟩,Z1154,(R u101 Z1995 101),(R Z2908 u116 116)⟩,⟨⟨Z479,(R (R Z3958 u60 60) u78 78),Z479,Z479⟩,Z1353,Z2181,Z3239⟩,⟨⟨(R u16 Z672 16),Z4052,(R u16 Z672 16),(R u16 Z672 16)⟩,(R u32 Z1558 32),Z2390,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1014 u28 28),(R Z4162 u60 60),(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1851,(R u114 Z2791 114)⟩,⟨⟨Z300,Z3901,Z300,Z300⟩,(R u32 Z1197 32),Z2030,(R u121 Z2944 121)⟩,⟨⟨Z515,Z3996,Z515,Z515⟩,(R Z1392 u123 123),(R u37 Z2278 37),Z3296⟩,⟨⟨(R u79 Z776 79),Z4083,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u37 (R u1 Z1666 1) 37),(R u79 Z2424 79),Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3786,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨(R Z403 u80 80),Z3921,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1235,Z2057,(R u121 Z3138 121)⟩,⟨⟨Z547,Z4014,Z547,Z547⟩,(R u21 Z1467 21),Z2325,Z3325⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4102,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1751,(R (R Z2483 u80 80) u108 108),Z3574⟩⟩,⟨⟨⟨Z155,Z3828,Z155,Z155⟩,Z1102,(R u101 Z1940 101),Z2863⟩,⟨⟨(R u65 Z447 65),Z3939,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1310 u28 28) u58 58),Z2112,Z3199⟩,⟨⟨Z599,Z4032,Z599,Z599⟩,(R u32 Z1512 32),Z2351,Z3412⟩,⟨⟨Z930,(R Z4121 u60 60),Z930,Z930⟩,Z1783,Z2613,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z4150,Z983,Z983⟩,Z1822,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z186,Z3880,Z186,Z186⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨Z489,Z3982,Z489,Z489⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3246⟩,⟨⟨(R u16 Z683 16),Z4056,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1571,(R Z2408 u15 15),Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3747,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z4166 u60 60),Z1023,Z1023⟩,(R (R Z1869 u108 108) u116 116),(R u114 Z2796 114)⟩,⟨⟨(R u79 Z335 79),Z3906,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u32 Z1202 32),Z2044,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z522,Z4000,Z522,Z522⟩,Z1424,(R u37 Z2290 37),Z3304⟩,⟨⟨(R u16 Z792 16),Z4089,(R u16 Z792 16),(R u16 Z792 16)⟩,(R u101 (R u65 Z1692 65) 101),(R u79 Z2428 79),Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3792,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u37 Z1908 37),Z2838⟩,⟨⟨(R u1 Z408 1),Z3926,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1248 57),Z2064,Z3155⟩,⟨⟨Z554,Z4018,Z554,Z554⟩,(R u85 Z1482 85),Z2335,Z3331⟩,⟨⟨Z894,Z4107,Z894,Z894⟩,(R u114 Z1755 114),(R (R Z2487 u80 80) u108 108),Z3579⟩⟩,⟨⟨⟨Z160,Z3832,Z160,Z160⟩,(R u85 Z1106 85),(R u37 Z1960 37),Z2882⟩,⟨⟨Z459,(R Z3944 u78 78),Z459,Z459⟩,(R (R Z1314 u28 28) u58 58),(R Z2139 u44 44),(R Z3207 u122 122)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4037,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u32 Z1516 32),Z2361,Z3427⟩,⟨⟨Z944,Z4126,Z944,Z944⟩,Z1796,(R Z2619 u59 59),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z959,Z4131,Z959,Z959⟩,Z1801,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z174,Z3854,Z174,Z174⟩,(R u85 Z1111 85),(R u37 Z1972 37),Z2893⟩,⟨⟨Z471,(R Z3950 u78 78),Z471,Z471⟩,(R Z1336 u122 122),Z2148,Z3227⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4044,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1533,(R Z2379 u78 78),Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,Z4155,Z992,Z992⟩,(R Z1840 u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z264,Z3885,Z264,Z264⟩,(R u85 Z1170 85),Z2019,(R u57 Z2928 57)⟩,⟨⟨Z505,Z3989,Z505,Z505⟩,Z1369,Z2211,(R Z3260 u123 123)⟩,⟨⟨(R u79 Z761 79),(R Z4062 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,Z1597,Z2414,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1038 u116 116),(R u101 Z1889 101),Z2806⟩,⟨⟨(R u16 Z358 16),Z3913,(R u16 Z358 16),(R u16 Z358 16)⟩,Z1220,Z2049,(R u57 Z3106 57)⟩,⟨⟨(R u79 Z539 79),Z4007,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1435,(R u101 Z2310 101),(R Z3316 u96 96)⟩,⟨⟨(R u16 (R Z799 u15 15) 16),Z4095,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,Z1723,(R u16 Z2444 16),Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u101 Z1933 101),Z2851⟩,⟨⟨Z429,Z3931,Z429,Z429⟩,(R u121 Z1274 121),(R u57 Z2080 57),(R Z3183 u58 58)⟩,⟨⟨Z562,Z4024,Z562,Z562⟩,Z1496,Z2342,Z3351⟩,⟨⟨(R u114 Z922 114),Z4113,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1765,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z4136,Z970,Z970⟩,Z1813,Z2653⟩,⟨⟨Z178,Z3873,Z178,Z178⟩,(R u21 Z1133 21),(R u101 Z1986 101),Z2905⟩,⟨⟨Z476,(R Z3955 u78 78),Z476,Z476⟩,(R Z1340 u122 122),(R (R Z2167 u108 108) u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z656 79),Z4048,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1553,Z2385,Z3447⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1010 u28 28),Z4159,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R Z1844 u44 44),(R Z2776 u50 50)⟩,⟨⟨Z289,Z3898,Z289,Z289⟩,Z1189,Z2025,(R u121 Z2941 121)⟩,⟨⟨(R Z510 u78 78),Z3993,(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1389 u123 123),(R (R Z2220 u108 108) u123 123),Z3292⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4080,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,(R u32 (R u16 Z1609 16) 32),(R u79 Z2418 79),Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u101 Z1895 101),Z2814⟩,⟨⟨(R Z400 u80 80),Z3917,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1229 u96 96),Z2054,(R u57 Z3118 57)⟩,⟨⟨(R u79 Z544 79),(R Z4011 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1442 u96 96),(R u101 Z2317 101),Z3321⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4099,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1737 u50 50),Z2469,Z3569⟩⟩,⟨⟨⟨Z149,Z3825,Z149,Z149⟩,(R u21 Z1080 21),(R u101 Z1937 101),Z2858⟩,⟨⟨(R u65 Z441 65),Z3936,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u121 Z2102 121),Z3193⟩,⟨⟨(R u16 Z576 16),Z4029,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1507,Z2347,Z3401⟩,⟨⟨(R u114 Z927 114),Z4118,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1774,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z4140,Z980,Z980⟩,Z1818,(R (R Z2671 u50 50) u60 60)⟩,⟨⟨Z183,Z3877,Z183,Z183⟩,(R u85 Z1156 85),(R u101 Z1996 101),Z2909⟩,⟨⟨Z480,(R Z3959 u78 78),Z480,Z480⟩,Z1355,Z2183,Z3240⟩,⟨⟨(R u16 Z675 16),Z4053,(R u16 Z675 16),(R u16 Z675 16)⟩,(R u32 Z1560 32),Z2394,Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1015 u28 28),Z4163,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R (R Z1865 u108 108) u116 116),(R u114 Z2792 114)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3902,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u32 Z1199 32),Z2031,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z516,Z3997,Z516,Z516⟩,(R Z1393 u123 123),(R u37 Z2281 37),Z3298⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4084,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,(R u37 (R u1 Z1672 1) 37),Z2425,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3787,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),Z1905,Z2829⟩,⟨⟨(R Z404 u80 80),Z3922,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1239 57),Z2058,(R u121 Z3143 121)⟩,⟨⟨Z548,Z4015,Z548,Z548⟩,Z1470,Z2329,Z3326⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4103,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u114 Z1752 114),(R (R Z2484 u80 80) u108 108),Z3575⟩⟩,⟨⟨⟨Z156,Z3829,Z156,Z156⟩,(R u85 Z1103 85),(R u101 Z1941 101),Z2865⟩,⟨⟨(R u65 Z449 65),(R Z3941 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1311 u28 28) u58 58),Z2117,Z3200⟩,⟨⟨Z605,Z4033,Z605,Z605⟩,(R u32 Z1513 32),Z2353,Z3415⟩,⟨⟨Z936,Z4122,Z936,Z936⟩,Z1784,(R Z2615 u59 59),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R Z4151 u60 60),Z985,Z985⟩,Z1824,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z187,Z3881,Z187,Z187⟩,(R u85 Z1166 85),Z2009,(R u57 Z2924 57)⟩,⟨⟨Z495,Z3983,Z495,Z495⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3251⟩,⟨⟨(R u16 Z684 16),Z4058,(R u16 Z684 16),(R u16 Z684 16)⟩,(R u79 Z1591 79),Z2409,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1026,Z4167,Z1026,Z1026⟩,(R (R Z1870 u108 108) u116 116),(R u114 Z2797 114)⟩,⟨⟨(R u79 Z343 79),Z3907,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1205,Z2045,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,Z1428,(R u37 Z2296 37),Z3307⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4090,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,(R u101 (R u65 Z1698 65) 101),Z2429,Z3531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),(R u37 Z1910 37),Z2839⟩,⟨⟨(R u1 Z411 1),Z3927,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1251 57),(R u57 Z2067 57),Z3158⟩,⟨⟨(R u79 Z555 79),Z4020,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1487 85),Z2336,Z3333⟩,⟨⟨Z897,Z4108,Z897,Z897⟩,Z1756,Z2488,Z3589⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R Z2884 u64 64)⟩,⟨⟨Z463,(R Z3945 u78 78),Z463,Z463⟩,Z1317,(R (R Z2140 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨(R Z615 u108 108),Z4038,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1517,Z2366,Z3428⟩,⟨⟨Z945,Z4127,Z945,Z945⟩,Z1797,(R Z2620 u59 59),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3658,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z967,Z4132,Z967,Z967⟩,Z1808,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z175,Z3861,Z175,Z175⟩,(R u85 Z1112 85),(R u37 Z1974 37),Z2894⟩,⟨⟨Z472,(R Z3951 u78 78),Z472,Z472⟩,(R Z1337 u122 122),Z2152,Z3231⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4045,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1544,(R Z2380 u78 78),Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R Z4156 u60 60),Z996,Z996⟩,Z1841,Z2753⟩,⟨⟨(R Z270 u5 5),Z3886,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1171 85),Z2022,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z506 u78 78),Z3990,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1372,Z2214,(R Z3262 u123 123)⟩,⟨⟨(R u79 Z768 79),Z4063,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u79 Z1598 79),(R u79 Z2415 79),Z3508⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,(R Z1039 u116 116),(R u101 Z1890 101),Z2811⟩,⟨⟨(R u16 Z370 16),Z3914,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1221,Z2050,(R u57 Z3111 57)⟩,⟨⟨Z541,Z4008,Z541,Z541⟩,Z1436,(R u101 Z2311 101),Z3317⟩,⟨⟨Z830,Z4096,Z830,Z830⟩,Z1725,(R u16 Z2450 16),Z3564⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z2853⟩,⟨⟨(R u65 Z434 65),Z3933,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1277 121),(R u121 Z2093 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z565,Z4025,Z565,Z565⟩,Z1500,Z2343,Z3352⟩,⟨⟨Z923,Z4114,Z923,Z923⟩,Z1770,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z4137,Z971,Z971⟩,Z1814,Z2654⟩,⟨⟨Z180,Z3874,Z180,Z180⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R Z2906 u116 116)⟩,⟨⟨Z477,(R Z3956 u78 78),Z477,Z477⟩,Z1341,(R (R Z2169 u108 108) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z657 79),Z4049,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u32 Z1554 32),Z2387,Z3449⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1011 u28 28),Z4160,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1845,(R Z2778 u50 50)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3899,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u32 Z1191 32),Z2028,(R u121 Z2942 121)⟩,⟨⟨(R Z511 u78 78),Z3994,(R Z511 u78 78),(R Z511 u78 78)⟩,(R Z1390 u123 123),(R (R Z2221 u108 108) u123 123),Z3293⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4081,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2420,Z3514⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1045 21),(R u101 Z1896 101),Z2815⟩,⟨⟨(R Z401 u80 80),(R Z3918 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1230 u96 96),Z2055,(R u121 Z3132 121)⟩,⟨⟨(R u79 Z545 79),(R Z4012 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u21 Z1449 21),(R u101 Z2320 101),Z3322⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4100,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1749,Z2475,Z3570⟩⟩,⟨⟨⟨Z150,Z3826,Z150,Z150⟩,(R u21 Z1083 21),(R u101 Z1938 101),Z2859⟩,⟨⟨(R u65 Z443 65),(R Z3937 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1294,(R u121 Z2106 121),Z3194⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4030,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1510,Z2348,Z3403⟩,⟨⟨(R u114 Z928 114),Z4119,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1775,Z2594,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z4148,Z981,Z981⟩,Z1819,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z184,Z3878,Z184,Z184⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R Z2910 u116 116)⟩,⟨⟨Z481,(R Z3960 u78 78),Z481,Z481⟩,Z1358,Z2188,Z3241⟩,⟨⟨Z677,Z4054,Z677,Z677⟩,(R u32 Z1562 32),Z2399,Z3473⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,Z4164,Z1017,Z1017⟩,(R Z1866 u108 108),Z2793⟩,⟨⟨(R u79 Z331 79),Z3904,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1200 32),Z2042,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z520,Z3998,Z520,Z520⟩,Z1422,(R u37 Z2285 37),Z3301⟩,⟨⟨(R u16 Z790 16),Z4085,(R u16 Z790 16),(R u16 Z790 16)⟩,(R u37 (R u1 Z1677 1) 37),(R u79 Z2426 79),Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3789,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1061 85),(R u37 Z1906 37),Z2830⟩,⟨⟨(R Z405 u80 80),Z3923,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 Z1242 57),Z2060,(R u121 Z3144 121)⟩,⟨⟨(R u79 Z550 79),Z4016,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u85 Z1475 85),Z2330,Z3327⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4104,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1753,(R Z2485 u80 80),Z3577⟩⟩,⟨⟨⟨Z157,Z3830,Z157,Z157⟩,(R u85 Z1104 85),Z1957,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z3942 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1312 u28 28) u58 58),Z2135,(R Z3205 u122 122)⟩,⟨⟨(R Z612 u80 80),Z4034,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u32 Z1514 32),Z2356,Z3418⟩,⟨⟨Z941,Z4123,Z941,Z941⟩,Z1785,(R Z2616 u59 59),Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z988,Z4152,Z988,Z988⟩,Z1825,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z188,Z3882,Z188,Z188⟩,(R u85 Z1167 85),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z499,Z3984,Z499,Z499⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3252⟩,⟨⟨(R u16 Z686 16),Z4059,(R u16 Z686 16),(R u16 Z686 16)⟩,Z1592,Z2411,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1029,(R u37 Z1878 37),(R u114 Z2798 114)⟩,⟨⟨(R u79 Z344 79),Z3908,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1214,Z2046,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z532,Z4004,Z532,Z532⟩,Z1429,Z2299,(R Z3312 u96 96)⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4091,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,(R u101 (R u65 Z1703 65) 101),Z2435,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z2840⟩,⟨⟨(R u1 Z414 1),Z3928,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1265 121),(R u57 Z2070 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4021,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1488 85),Z2339,Z3337⟩,⟨⟨(R Z906 u50 50),Z4110,(R Z906 u50 50),(R Z906 u50 50)⟩,(R u114 Z1757 114),(R Z2511 u50 50),Z3591⟩⟩,⟨⟨⟨Z162,Z3835,Z162,Z162⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R Z2885 u64 64)⟩,⟨⟨Z465,(R Z3947 u78 78),Z465,Z465⟩,Z1325,(R (R Z2141 u44 44) u58 58),(R Z3210 u122 122)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4039,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1518,Z2367,Z3432⟩,⟨⟨Z946,Z4128,Z946,Z946⟩,Z1798,Z2636,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3660,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z968,Z4134,Z968,Z968⟩,Z1810,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z176,Z3866,Z176,Z176⟩,(R u21 Z1130 21),Z1983,Z2899⟩,⟨⟨Z474,(R Z3952 u78 78),Z474,Z474⟩,(R Z1338 u122 122),(R (R Z2164 u108 108) u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4046,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R (R Z1547 u78 78) u96 96),Z2382,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,(R Z4157 u60 60),Z1001,Z1001⟩,(R Z1842 u44 44),Z2767⟩,⟨⟨Z285,Z3895,Z285,Z285⟩,Z1182,Z2023,(R u121 Z2939 121)⟩,⟨⟨(R Z507 u78 78),Z3991,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1373,(R (R Z2217 u108 108) u123 123),(R Z3263 u123 123)⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4064,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,(R u79 Z1599 79),Z2416,Z3509⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,(R Z1040 u116 116),(R u101 Z1891 101),Z2812⟩,⟨⟨Z380,(R Z3915 u60 60),Z380,Z380⟩,Z1224,Z2051,(R u57 Z3112 57)⟩,⟨⟨Z542,Z4009,Z542,Z542⟩,Z1440,(R u101 Z2313 101),Z3318⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4097 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1727,(R (R Z2456 u44 44) u64 64),Z3566⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,Z1076,(R u101 Z1935 101),Z2855⟩,⟨⟨(R u65 Z437 65),Z3934,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1280 121),(R u121 Z2096 121),Z3186⟩,⟨⟨(R u16 Z566 16),Z4027,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u32 Z1501 32),Z2345,Z3378⟩,⟨⟨(R u114 Z924 114),Z4115,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1771,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R Z4138 u60 60),Z972,Z972⟩,Z1815,Z2657⟩,⟨⟨Z181,Z3875,Z181,Z181⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R Z2907 u116 116)⟩,⟨⟨Z478,(R Z3957 u78 78),Z478,Z478⟩,Z1352,Z2170,(R Z3237 u59 59)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4051,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u32 Z1557 32),Z2388,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1013 u28 28),Z4161,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1848,(R u114 Z2790 114)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3900,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u32 Z1193 32),Z2029,(R u121 Z2943 121)⟩,⟨⟨Z512,Z3995,Z512,Z512⟩,(R Z1391 u123 123),(R Z2222 u123 123),Z3295⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4082,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,Z1659,(R u79 Z2421 79),Z3515⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3784,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R u101 Z1898 101),Z2823⟩,⟨⟨Z402,Z3920,Z402,Z402⟩,(R Z1232 u96 96),Z2056,(R u121 Z3137 121)⟩,⟨⟨Z546,Z4013,Z546,Z546⟩,(R u21 Z1456 21),(R u101 Z2322 101),Z3323⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4101,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u114 Z1750 114),(R Z2482 u108 108),Z3572⟩⟩,⟨⟨⟨Z151,Z3827,Z151,Z151⟩,(R u21 Z1085 21),(R u101 Z1939 101),Z2862⟩,⟨⟨(R u65 Z446 65),Z3938,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1305,(R u121 Z2109 121),Z3198⟩,⟨⟨Z594,(R Z4031 u60 60),Z594,Z594⟩,(R u32 Z1511 32),Z2349,Z3408⟩,⟨⟨(R u114 Z929 114),Z4120,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1782,Z2604,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z4149,Z982,Z982⟩,Z1821,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z185,Z3879,Z185,Z185⟩,(R u85 Z1158 85),(R u101 Z1998 101),(R Z2911 u116 116)⟩,⟨⟨Z488,Z3981,Z488,Z488⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z3245⟩,⟨⟨Z678,Z4055,Z678,Z678⟩,Z1566,(R Z2406 u15 15),Z3475⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1020,(R Z4165 u60 60),Z1020,Z1020⟩,(R (R Z1868 u108 108) u116 116),Z2794⟩,⟨⟨(R u79 Z334 79),Z3905,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1201,Z2043,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z521,Z3999,Z521,Z521⟩,Z1423,(R u37 Z2287 37),Z3302⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4086,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,(R u37 (R u1 Z1678 1) 37),(R u79 Z2427 79),Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3791,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2837⟩,⟨⟨Z406,Z3924,Z406,Z406⟩,(R u57 Z1245 57),Z2061,(R u121 Z3150 121)⟩,⟨⟨(R u79 Z551 79),Z4017,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1481 85),Z2332,Z3328⟩,⟨⟨Z883,Z4105,Z883,Z883⟩,(R u114 Z1754 114),(R (R Z2486 u80 80) u108 108),Z3578⟩⟩,⟨⟨⟨Z158,Z3831,Z158,Z158⟩,(R u85 Z1105 85),Z1958,(R Z2881 u64 64)⟩,⟨⟨Z455,(R Z3943 u78 78),Z455,Z455⟩,(R Z1313 u58 58),(R (R Z2138 u44 44) u58 58),(R Z3206 u122 122)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4036,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u32 Z1515 32),Z2358,Z3424⟩,⟨⟨Z943,Z4124,Z943,Z943⟩,Z1788,(R Z2618 u59 59),Z3639⟩⟩⟩,⟨⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z989,Z4153,Z989,Z989⟩,Z1831,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z190,Z3883,Z190,Z190⟩,(R u85 Z1168 85),Z2016,(R u57 Z2926 57)⟩,⟨⟨Z500,Z3985,Z500,Z500⟩,(R Z1367 u59 59),(R Z2196 u59 59),(R Z3258 u123 123)⟩,⟨⟨(R u16 Z687 16),Z4060,(R u16 Z687 16),(R u16 Z687 16)⟩,(R u79 Z1595 79),(R u79 Z2412 79),Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1036,(R u37 Z1882 37),Z2799⟩,⟨⟨(R u79 Z346 79),Z3909,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1215,Z2047,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z533 u15 15),Z4005,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1430,(R u101 Z2304 101),(R Z3313 u96 96)⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4092,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,(R u101 (R u65 Z1704 65) 101),Z2437,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u37 Z1913 37),Z2849⟩,⟨⟨(R u1 Z417 1),Z3929,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z557 79),Z4022,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u85 Z1490 85),Z2340,Z3339⟩,⟨⟨(R Z908 u50 50),(R Z4111 u60 60),(R Z908 u50 50),(R Z908 u50 50)⟩,(R u114 Z1758 114),(R u121 (R u114 Z2516 114) 121),Z3593⟩⟩,⟨⟨⟨Z163,Z3840,Z163,Z163⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z2887⟩,⟨⟨Z466,(R Z3948 u78 78),Z466,Z466⟩,Z1328,(R Z2142 u58 58),Z3211⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4041,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1519,Z2369,Z3433⟩,⟨⟨Z954,Z4129,Z954,Z954⟩,Z1799,Z2639,Z3653⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
