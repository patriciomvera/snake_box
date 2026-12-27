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
private def s2599273 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10939924496) (lf 155653) (lf 155653)) (lf 1925295) (lf 15906480325) (lf 1153054011597390000)) (node (node (lf 92919001325701) (lf 14228414548) (lf 92919001325701) (lf 92919001325701)) (lf 12282405043) (lf 14295916741) (lf 1153061709118554302)) (node (node (lf 10256632912558071889926) (lf 15033983072) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12819325083) (lf 139103322218701) (lf 3506473)) (node (lf 29140078370853) (lf 14295867589) (lf 909419) (lf 3490139))) (node (node (node (lf 1089541) (lf 10939990040) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 14027448519) (lf 17181909176)) (node (node (lf 927837190414786694) (lf 16912769148) (lf 927837190414786694) (lf 927837190414786694)) (lf 103916265447589) (lf 999917328870719638) (lf 1157563659344281824)) (node (node (lf 84122774184073) (lf 15772221512) (lf 84122774184073) (lf 84122774184073)) (lf 68723570810925) (lf 15101321435) (lf 3408183)) (node (lf 30239321546759) (lf 127008023109831) (lf 139104396091565) (lf 3408231))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 62128917192777) (lf 1711436586065690716)) (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (lf 11437260579116744491030) (lf 16711753881) (lf 3211529)) (node (node (lf 4093878293) (lf 15772336214) (lf 4093878293) (lf 4093878293)) (lf 69823216672815) (lf 17248821457) (lf 3342661)) (node (lf 127005875298439) (lf 12101532526851584983048) (lf 140203907735783) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 2031644) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 6107603027) (lf 1153060608667254972)) (node (node (lf 83417800140907063963435012) (lf 109963377180726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107875993) (lf 1810525) (lf 3293467)) (node (node (lf 237585) (lf 138553901154406) (lf 237585) (lf 237585)) (lf 581699) (lf 13208364209916567371814) (lf 3178833)) (node (lf 101716168335525) (lf 1925325) (lf 62129722695729) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 13087408144) (lf 286739) (lf 286739)) (lf 3288703013) (lf 15906480269) (lf 811091)) (node (node (lf 110512261177481) (lf 15033720928) (lf 110512261177481) (lf 110512261177481)) (lf 12282388627) (lf 1761367) (lf 141304359002361)) (node (node (lf 12282175639) (lf 16107724912) (lf 12282175639) (lf 12282175639)) (lf 9224227824150620029082) (lf 1135030266232520908) (lf 3244331)) (node (lf 99517413531813) (lf 1630279) (lf 1958123) (lf 3211615))) (node (node (node (lf 2483200005) (lf 10201096216) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 13893165199) (lf 8389615675)) (node (node (lf 7674638247921714299016) (lf 100066832859176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846777897163571348) (lf 16711868617) (lf 3227907)) (node (node (lf 10268876937) (lf 139651399532616) (lf 10268876937) (lf 10268876937)) (lf 139100905971885) (lf 17114587355) (lf 3522871)) (node (lf 56628540137479) (lf 7896134315035445444742) (lf 15906480301) (lf 3539303))) (node (node (node (lf 2617319431) (lf 12080021532) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 132506252353743) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 101717107859607) (lf 1117015867253129368) (lf 3178773)) (node (node (lf 12819062935) (lf 139652339056726) (lf 12819062935) (lf 12819062935)) (lf 12819292335) (lf 1892579) (lf 3408201)) (node (lf 8486322024707295297670) (lf 13490512069) (lf 140203907735727) (lf 3506545))) (node (node (node (lf 40133852209157) (lf 11275624488) (lf 40133852209157) (lf 40133852209157)) (lf 132503030833321) (lf 14295916691) (lf 1720444884832075870)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (lf 136901614280873) (lf 68725718605853) (lf 3326241)) (node (node (lf 794641) (lf 2031723) (lf 794641) (lf 794641)) (lf 1630403) (lf 131407143297191) (lf 3424597)) (node (lf 828759099802173604) (lf 1794243) (lf 13577312605488510795824) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 123154966773776) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 6376005711) (lf 2056419)) (node (node (lf 112161729912964) (lf 1925155) (lf 112161729912964) (lf 112161729912964)) (lf 33538661834773) (lf 1540282755446358038) (lf 141304358969569)) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860085) (lf 53332690034775) (lf 3211569)) (node (lf 11342749829) (lf 47833655336967) (lf 68727060930637) (lf 3490145))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 1712209) (lf 16980599003)) (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 16711950549) (lf 3326211)) (node (node (lf 1270046982634954770) (lf 15772319828) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 138551150149804) (lf 1843297) (lf 3408193)) (node (lf 100617059377319) (lf 57729259987013) (lf 62129856897103) (lf 3244397))) (node (node (node (lf 4765048839) (lf 13422362652) (lf 4765048839) (lf 4765048839)) (lf 3288703017) (lf 132506252353741) (lf 139105067049149)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 855785096552530086) (lf 8255168603) (lf 3326231)) (node (node (lf 122056126677134) (lf 131956428636256) (lf 122056126677134) (lf 122056126677134)) (lf 1144019321196298414) (lf 129757540286628) (lf 3539273)) (node (lf 26940786647049) (lf 14027399365) (lf 131407143362735) (lf 3424627))) (node (node (node (lf 40134926082057) (lf 12215148598) (lf 40134926082057) (lf 40134926082057)) (lf 1080961229026328744) (lf 8043744303020015894674) (lf 14093884496544365527102)) (node (node (lf 954862087049461892) (lf 16644489270) (lf 954862087049461892) (lf 954862087049461892)) (lf 1116994424494424216) (lf 68725987057693) (lf 3309861)) (node (node (lf 319523) (lf 17046683755) (lf 319523) (lf 319523)) (lf 46734412161093) (lf 130857387475110) (lf 3359063)) (node (lf 828759099802157192) (lf 6241787981) (lf 132507192107217) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 16644177936) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 5302181903) (lf 1859763)) (node (node (lf 13892722831) (lf 16107462768) (lf 13892722831) (lf 13892722831)) (lf 1387137825643986964) (lf 14430134423) (lf 141304224686305)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 8389107765) (lf 69825364418639) (lf 3473717)) (node (lf 6641602578041397330052) (lf 98531217785703672605851654) (lf 16980517101) (lf 3228003))) (node (node (node (lf 11074117765) (lf 15771828248) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 53331750395977) (lf 16846119099)) (node (node (lf 82814444134824463330082835) (lf 11275165736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396149973036711974) (lf 16711852185) (lf 3514795)) (node (node (lf 14698111123) (lf 139652204838996) (lf 14698111123) (lf 14698111123)) (lf 4228309039) (lf 15101321437) (lf 3547567)) (node (lf 127005875314855) (lf 44535120437257) (lf 69826438291535) (lf 3244399))) (node (node (node (lf 13355835527) (lf 15435874332) (lf 13355835527) (lf 13355835527)) (lf 7583703081) (lf 132506252353681) (lf 1153060609606910172)) (node (node (lf 46732801155093) (lf 16644472884) (lf 46732801155093) (lf 46732801155093)) (lf 855784546461073558) (lf 14967070931) (lf 3490073)) (node (node (lf 999903581216882830) (lf 15435915366) (lf 999903581216882830) (lf 999903581216882830)) (lf 499761) (lf 61029808365607) (lf 3260747)) (node (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 62129856946257) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 1597603) (lf 84122371432583) (lf 84122371432583)) (lf 3959857203) (lf 12544200348022960848916) (lf 140204578824415)) (node (node (lf 47830433718279) (lf 13423370312) (lf 47830433718279) (lf 47830433718279)) (lf 12685107379) (lf 105180088500219139439820828) (lf 3375401)) (node (node (lf 1368227) (lf 139654083887216) (lf 1368227) (lf 1368227)) (lf 11953868503918561476612) (lf 57731273269289) (lf 3490135)) (node (lf 1417379) (lf 7315628109) (lf 1153054011731837136) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 92368640737296) (lf 286725) (lf 286725)) (lf 1925307) (lf 13758931085) (lf 1007715)) (node (node (lf 110512261111941) (lf 14362001443) (lf 110512261111941) (lf 110512261111941)) (lf 12550840499) (lf 117112149942421) (lf 1153061709118423230)) (node (node (lf 10268893331) (lf 15436636262) (lf 10268893331) (lf 10268893331)) (lf 16845889723) (lf 139103053717709) (lf 3522857)) (node (lf 29139809902597) (lf 13758931077) (lf 876643) (lf 3178845))) (node (node (node (lf 1409359877) (lf 92369177608216) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 16040730831) (lf 2056315)) (node (node (lf 3288473609) (lf 17046683683) (lf 3288473609) (lf 3288473609)) (lf 101716973625493) (lf 16711868629) (lf 3162371)) (node (node (lf 10268893333) (lf 131954818023496) (lf 10268893333) (lf 10268893333)) (lf 68723570810909) (lf 140202833862863) (lf 3424567)) (node (lf 56628540153895) (lf 127007486173319) (lf 132507057627309) (lf 3424615))) (node (node (node (lf 7231862348606289805445) (lf 286748) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 62127843385361) (lf 1711436586065690684)) (node (node (lf 12013756563) (lf 139649252048936) (lf 12013756563) (lf 12013756563)) (lf 105015777091763) (lf 1117015867253227720) (lf 3227913)) (node (node (lf 6241361941) (lf 131955757547606) (lf 6241361941) (lf 6241361941)) (lf 12819325111) (lf 1153045214564942032) (lf 3227975)) (node (lf 6715398561535624495238) (lf 12101532530700077023240) (lf 132507192058063) (lf 3441009))) (node (node (node (lf 1122313) (lf 16912449564) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 5704933395) (lf 2089087)) (node (node (lf 83418980732527781374738436) (lf 116560447045686) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614297257) (lf 53332555817045) (lf 3326235)) (node (node (lf 794653) (lf 139653412798566) (lf 794653) (lf 794653)) (lf 680003) (lf 13208337187768711561254) (lf 3342673)) (node (lf 101716705222823) (lf 1695939) (lf 13577312605488510992464) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 109960827043856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 110512261243017) (lf 15435874339) (lf 110512261243017) (lf 110512261243017)) (lf 12550824083) (lf 52232641470535) (lf 141304359002353)) (node (node (lf 14429659287) (lf 2031683) (lf 14429659287) (lf 14429659287)) (lf 1548349) (lf 1135028616763703500) (lf 3309867)) (node (lf 11611218085) (lf 47834058006599) (lf 1925347) (lf 3318163))) (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 16040845519) (lf 8523833435)) (node (node (lf 936845489248256140) (lf 11274838056) (lf 936845489248256140) (lf 936845489248256140)) (lf 828761849185206420) (lf 14430052505) (lf 3252619)) (node (node (lf 12416393353) (lf 117661971955796) (lf 12416393353) (lf 12416393353)) (lf 103916332548268) (lf 17114587351) (lf 3391803)) (node (lf 88858040197222780681601030) (lf 8486466157489704943750) (lf 9298240007368015970476) (lf 3211625))) (node (node (node (lf 4764803079) (lf 12214255644) (lf 4764803079) (lf 4764803079)) (lf 3288719401) (lf 123709085573265) (lf 141304224768237)) (node (node (lf 29138736029715) (lf 116560312827956) (lf 29138736029715) (lf 29138736029715)) (lf 105015642841255) (lf 6376104027) (lf 3227925)) (node (node (lf 12819030159) (lf 126458870415456) (lf 12819030159) (lf 12819030159)) (lf 140200551833775) (lf 15839543492) (lf 3424585)) (node (lf 1384489) (lf 110514274869385) (lf 132507191861423) (lf 3539313))) (node (node (node (lf 40134925950981) (lf 12080021539) (lf 40134925950981) (lf 40134925950981)) (lf 132503030833297) (lf 14698602707) (lf 1720444884832075838)) (node (node (lf 117110136316053) (lf 12214689846) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280857) (lf 53332555767885) (lf 3178789)) (node (node (lf 1297089471120080912) (lf 2031851) (lf 1297089471120080912) (lf 1297089471120080912)) (lf 1728707) (lf 130857387704518) (lf 3473749)) (node (lf 792726454291169416) (lf 1925339) (lf 13577312605488242360368) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 126453501706256) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 7449747535) (lf 2056403)) (node (node (lf 1171471) (lf 1335403) (lf 1171471) (lf 1171471)) (lf 33538661720085) (lf 1540278906820018198) (lf 141304358904033)) (node (node (lf 12282159239) (lf 17046683715) (lf 12282159239) (lf 12282159239)) (lf 68723570860061) (lf 53332690001999) (lf 3375413)) (node (lf 12148121765) (lf 56630687948871) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 11074084997) (lf 123155503644696) (lf 11074084997) (lf 11074084997)) (lf 91277957943850287122137102) (lf 53331750412361) (lf 16980598971)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 34638307680279) (lf 15101239449) (lf 3350935)) (node (node (lf 1270064574820999186) (lf 131955623329876) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 1564735) (lf 6510338141) (lf 3440961)) (node (lf 96218610196615) (lf 40136939708425) (lf 62129856897071) (lf 3309933))) (node (node (node (lf 11208302727) (lf 14227767324) (lf 11208302727) (lf 11208302727)) (lf 62125695672361) (lf 123709085556881) (lf 141304224653533)) (node (node (lf 29139004497941) (lf 12080472116) (lf 29139004497941) (lf 29139004497941)) (lf 855785096552530070) (lf 104576584825608357357961242) (lf 3375385)) (node (node (lf 122058542629014) (lf 16644833376) (lf 122058542629014) (lf 122058542629014)) (lf 4228358193) (lf 15839297700) (lf 3162443)) (node (lf 57727112224777) (lf 13490495625) (lf 8855513644349823500462) (lf 3506547))) (node (node (node (lf 79790579942186610048679940) (lf 548899) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1080961229026328720) (lf 1744981) (lf 141304358985967)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 4228358203) (lf 68725718556749) (lf 3211559)) (node (node (lf 417827) (lf 17047576702) (lf 417827) (lf 417827)) (lf 42336097181701) (lf 1071983720075411622) (lf 3408215)) (node (lf 385069) (lf 7315529805) (lf 141303419363505) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 139647641436176) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 7449862223) (lf 1728691)) (node (node (lf 11745222791) (lf 2031651) (lf 11745222791) (lf 11745222791)) (lf 1387141674136010772) (lf 14967038151) (lf 141303956250849)) (node (node (lf 1677910037) (lf 123158724870216) (lf 1677910037) (lf 1677910037)) (lf 4094009373) (lf 12913153249393756520526) (lf 3506485)) (node (lf 1368103) (lf 127007486189767) (lf 16175177933) (lf 3309923))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 62127843418185) (lf 9372081034554964132026)) (node (node (lf 10134659219) (lf 15771959336) (lf 10134659219) (lf 10134659219)) (lf 1396149973036711958) (lf 16711950537) (lf 3547567)) (node (node (lf 14698373275) (lf 123159664394326) (lf 14698373275) (lf 14698373275)) (lf 8523341879) (lf 17248821471) (lf 3178821)) (node (lf 127004935774343) (lf 57729259970569) (lf 69826438291503) (lf 3285391))) (node (node (node (lf 11208417415) (lf 876572) (lf 11208417415) (lf 11208417415)) (lf 62125695639569) (lf 8855446076609906966728) (lf 1153060609606910140)) (node (node (lf 46731190509573) (lf 138550545711156) (lf 46731190509573) (lf 46731190509573)) (lf 101717107974313) (lf 14967070875) (lf 3522841)) (node (node (lf 1946361873) (lf 15772467302) (lf 1946361873) (lf 1946361873)) (lf 175926021685296) (lf 56631493189671) (lf 3293515)) (node (lf 10920940892388331929608) (lf 1695949) (lf 62129856946225) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 13422362659) (lf 92919001325703) (lf 92919001325703)) (lf 3557187603) (lf 1531274456545771540) (lf 140204578824383)) (node (node (lf 47832447000599) (lf 14228676692) (lf 47832447000599) (lf 47832447000599)) (lf 12685107355) (lf 105181121531399715726917660) (lf 3408169)) (node (node (lf 1466531) (lf 16913465468) (lf 1466531) (lf 1466531)) (lf 13758963909) (lf 62129453998121) (lf 3539287)) (node (lf 1532077) (lf 14027432133) (lf 1153054011731837104) (lf 83572547584016))))) (node (node (node (node (node (lf 155655) (lf 98965710602256) (lf 155655) (lf 155655)) (lf 1053944579064430754) (lf 15906611405) (lf 1007699)) (node (node (lf 92919001391241) (lf 14362632278) (lf 92919001391241) (lf 92919001391241)) (lf 12148170899) (lf 14832804037) (lf 1153061708313116862)) (node (node (lf 100615582834835) (lf 1597547) (lf 100615582834835) (lf 100615582834835)) (lf 12550824091) (lf 1008927827197329612) (lf 3162411)) (node (lf 10773096719422698307588) (lf 14295801989) (lf 1007723) (lf 3277149))) (node (node (node (lf 2483101701) (lf 98966247473176) (lf 2483101701) (lf 2483101701)) (lf 15906218125) (lf 14966972615) (lf 8523849851)) (node (node (lf 792713258540826760) (lf 17046986878) (lf 792713258540826760) (lf 792713258540826760)) (lf 103915996881045) (lf 16711950551) (lf 3187075)) (node (node (lf 10268893321) (lf 16644636744) (lf 10268893321) (lf 10268893321)) (lf 68723570745373) (lf 15101321423) (lf 3473719)) (node (lf 56627600613383) (lf 127008023044231) (lf 16980484301) (lf 3457383))) (node (node (node (lf 1105927) (lf 1335324) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 101553901283135817486237712) (lf 1711436586065559612)) (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (lf 101717107957927) (lf 1008923978503880856) (lf 3358995)) (node (node (lf 6241624093) (lf 16644751446) (lf 6241624093) (lf 6241624093)) (lf 140200551866551) (lf 1859683) (lf 3342663)) (node (lf 8486322024707362447522) (lf 12101532530700077006856) (lf 132507192058031) (lf 3457393))) (node (node (node (lf 22541666164743) (lf 17046683676) (lf 22541666164743) (lf 22541666164743)) (lf 132503030849681) (lf 6107619411) (lf 69827243532351)) (node (node (lf 99516071190675) (lf 117659958689846) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297241) (lf 68725718605909) (lf 3211553)) (node (node (lf 204817) (lf 16107044971) (lf 204817) (lf 204817)) (lf 811075) (lf 13208364209916567142438) (lf 3375445)) (node (lf 101716168335497) (lf 1794255) (lf 13577312605488510992432) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 1695823) (lf 679987)) (node (node (lf 7379382255801213173892) (lf 15436374118) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6863008549520194945170) (lf 52232641372183) (lf 141304359002337)) (node (node (lf 100615582834823) (lf 2031811) (lf 100615582834823) (lf 100615582834823)) (lf 4094124085) (lf 1135030266232471756) (lf 3326251)) (node (lf 99517145063557) (lf 56630151028807) (lf 2056427) (lf 3375457))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 14966972559) (lf 8523833403)) (node (node (lf 936845489248256136) (lf 13087604776) (lf 936845489248256136) (lf 936845489248256136)) (lf 846776247694688404) (lf 16711868569) (lf 3293443)) (node (node (lf 828746454143238280) (lf 123159530176596) (lf 828746454143238280) (lf 828746454143238280)) (lf 138551150198964) (lf 17114587343) (lf 3350935)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 1957999) (lf 3228009))) (node (node (node (lf 2617434119) (lf 548892) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 132505178579145) (lf 139105067180253)) (node (node (lf 46730922074131) (lf 117659824472116) (lf 46730922074131) (lf 46730922074131)) (lf 100617327796375) (lf 6241869851) (lf 3211543)) (node (node (lf 14966841495) (lf 15033262176) (lf 14966841495) (lf 14966841495)) (lf 17114325175) (lf 15839543460) (lf 3457353)) (node (lf 22542605918217) (lf 14027399367) (lf 140203773452495) (lf 3359091))) (node (node (node (lf 22541666230281) (lf 12080930868) (lf 22541666230281) (lf 22541666230281)) (lf 132503030800529) (lf 14430134419) (lf 1720444884831944766)) (node (node (lf 117110136283269) (lf 15772074038) (lf 117110136283269) (lf 117110136283269)) (lf 136901614182553) (lf 68725987057749) (lf 3195173)) (node (node (lf 1335331) (lf 16912449643) (lf 1335331) (lf 1335331)) (lf 1859779) (lf 130857387704486) (lf 3490133)) (node (lf 828755251310133384) (lf 1053962173398220994) (lf 13577312604388730732592) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 9664552976) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 6375989319) (lf 2056371)) (node (node (lf 9731956871) (lf 1925283) (lf 9731956871) (lf 9731956871)) (lf 1387141674136125476) (lf 1540282755446259734) (lf 141304224751857)) (node (node (lf 118209782145159) (lf 17047249022) (lf 118209782145159) (lf 118209782145159)) (lf 4094074925) (lf 69825498701911) (lf 3391797)) (node (lf 11611185285) (lf 47834057990151) (lf 13429734148749316948012) (lf 3539297))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 62127843434569) (lf 17114816731)) (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (lf 30239992635415) (lf 16711852233) (lf 3416479)) (node (node (lf 1270064576834273307) (lf 16644735060) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 4228341815) (lf 6510338129) (lf 3473729)) (node (lf 127005338443943) (lf 57729796874311) (lf 69826572574799) (lf 3342701))) (node (node (node (lf 13355786375) (lf 14362001436) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 132506252353737) (lf 141304224653501)) (node (node (lf 46731190542357) (lf 15772057652) (lf 46731190542357) (lf 46731190542357)) (lf 828762948696850582) (lf 14967087323) (lf 3408153)) (node (node (lf 122058542629006) (lf 138553498501216) (lf 122058542629006) (lf 122058542629006)) (lf 516157) (lf 1892455) (lf 3195211)) (node (lf 10920688686960707141640) (lf 936859236700815496) (lf 9372026984762365821102) (lf 3539315))) (node (node (node (lf 79791760533807327459983364) (lf 1597475) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1466419) (lf 51132995510293) (lf 141304358887647)) (node (node (lf 47830433718291) (lf 139650191573046) (lf 47830433718291) (lf 47830433718291)) (lf 94905178124558541550665754) (lf 51132995575837) (lf 3227943)) (node (node (lf 811043) (lf 16644964464) (lf 811043) (lf 811043)) (lf 46734143692805) (lf 62129454243913) (lf 3424599)) (node (lf 10994736881380318609442) (lf 6241755205) (lf 141303419347121) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 10200776728) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 7449731087) (lf 137454121795762)) (node (node (lf 13892706439) (lf 2031779) (lf 13892706439) (lf 13892706439)) (lf 101716973740197) (lf 14430036119) (lf 1157564759124410592)) (node (node (lf 1677910025) (lf 126457259802696) (lf 1677910025) (lf 1677910025)) (lf 8389107757) (lf 12913288357932669026382) (lf 3522869)) (node (lf 30239724216359) (lf 127008023060679) (lf 16175177901) (lf 3342691))) (node (node (node (lf 11074183301) (lf 16644243480) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 44535388905489) (lf 2072701)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 1396146124410372118) (lf 15101141145) (lf 3383707)) (node (node (lf 119859250946194) (lf 126458199326806) (lf 119859250946194) (lf 119859250946194)) (lf 8523341871) (lf 15101305041) (lf 3260741)) (node (lf 127005875364007) (lf 12101532530700077023300) (lf 110620845065368920025317422) (lf 3342703))) (node (node (node (lf 13355901063) (lf 1925148) (lf 13355901063) (lf 13355901063)) (lf 7583703057) (lf 8265082710607389065360) (lf 1153060609606779068)) (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974297) (lf 14698569883) (lf 3162395)) (node (node (lf 237593) (lf 131956831289446) (lf 237593) (lf 237593)) (lf 1597507) (lf 61029808136231) (lf 3342667)) (node (lf 10920940892388331913224) (lf 1679555) (lf 62129856716849) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 13423108168) (lf 110512261111943) (lf 110512261111943)) (lf 3959873587) (lf 1531270608053633044) (lf 140203773386943)) (node (node (lf 47832446984211) (lf 14362894422) (lf 47832446984211) (lf 47832446984211)) (lf 16845873339) (lf 139103322218715) (lf 3424553)) (node (node (lf 1859747) (lf 17047683198) (lf 1859747) (lf 1859747)) (lf 14295834821) (lf 1621357445551800360) (lf 3391835)) (node (lf 1925293) (lf 15906513101) (lf 1085498367919390896) (lf 9663905808))))) (node (node (node (node (node (lf 286727) (lf 100065222246416) (lf 286727) (lf 286727)) (lf 1417261) (lf 14832738445) (lf 1007667)) (node (node (lf 110511187435657) (lf 15033172003) (lf 110511187435657) (lf 110511187435657)) (lf 12550856883) (lf 990909030104334484) (lf 1148555359906676926)) (node (node (lf 10268893319) (lf 16107044931) (lf 10268893319) (lf 10268893319)) (lf 16845856923) (lf 1135030266232520916) (lf 3195179)) (node (lf 10773132750418740527108) (lf 7822338331541218279556) (lf 1941739) (lf 3293533))) (node (node (node (lf 4630585349) (lf 100065759117336) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 16040714439) (lf 8389615707)) (node (node (lf 936828446616682632) (lf 98967321215016) (lf 936828446616682632) (lf 936828446616682632)) (lf 846777897163571364) (lf 15101255833) (lf 3195139)) (node (node (lf 12416393367) (lf 138551887888456) (lf 12416393367) (lf 12416393367)) (lf 139100906021045) (lf 17114603743) (lf 3506487)) (node (lf 56628540203047) (lf 8486466157489772093634) (lf 16980484269) (lf 3506535))) (node (node (node (lf 1543577607) (lf 11274616860) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 101553901350691461298487312) (lf 14020088513050138345532)) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015777091751) (lf 1117010369560772760) (lf 3391763)) (node (node (lf 10403111055) (lf 138552827412566) (lf 10403111055) (lf 10403111055)) (lf 17114325179) (lf 13060772241828601151522) (lf 3375433)) (node (lf 8486285992611741450374) (lf 114912455614661) (lf 140203907735759) (lf 3482023))) (node (node (node (lf 40134925950983) (lf 11274616867) (lf 40134925950983) (lf 40134925950983)) (lf 97318390276241) (lf 14698586323) (lf 69826438225983)) (node (node (lf 117110136283283) (lf 123157516910646) (lf 117110136283283) (lf 117110136283283)) (lf 101716973658265) (lf 51133398294557) (lf 3244321)) (node (node (lf 794649) (lf 16108052592) (lf 794649) (lf 794649)) (lf 1614019) (lf 127008828350631) (lf 3391829)) (node (lf 6789194545579406164104) (lf 1925327) (lf 111225344864161882050265136) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 5436465223) (lf 1666398938913718322)) (node (node (lf 95117487743109) (lf 876579) (lf 95117487743109) (lf 95117487743109)) (lf 1482805) (lf 1540282755446358086) (lf 141304358969585)) (node (node (lf 12282159251) (lf 16912449603) (lf 12282159251) (lf 12282159251)) (lf 8389107771) (lf 1826911) (lf 3359023)) (node (lf 12148088997) (lf 56630687899719) (lf 1941613) (lf 3408225))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 16040714383) (lf 17114833147)) (node (node (lf 936845489248239752) (lf 109962437656616) (lf 936845489248239752) (lf 936845489248239752)) (lf 846777897163456660) (lf 15101239497) (lf 3318163)) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (lf 138551150198956) (lf 9371954918371161194702) (lf 3375425)) (node (lf 88859811120685952352403462) (lf 44535120453701) (lf 69826572574823) (lf 3178861))) (node (node (node (lf 4764917767) (lf 1597468) (lf 4764917767) (lf 4764917767)) (lf 7583703087) (lf 114912724066449) (lf 139105067180221)) (node (node (lf 46731190509587) (lf 123157382692916) (lf 46731190509587) (lf 46731190509587)) (lf 105015642742935) (lf 6376087635) (lf 3293463)) (node (node (lf 104463940632718) (lf 15772418144) (lf 104463940632718) (lf 104463940632718)) (lf 17114325167) (lf 15168209060) (lf 3490121)) (node (lf 57727649128487) (lf 13490512009) (lf 140203773452463) (lf 3391859))) (node (node (node (lf 40134926016521) (lf 12214255651) (lf 40134926016521) (lf 40134926016521)) (lf 797232803100295312) (lf 14698569875) (lf 1720444884026638398)) (node (node (lf 954846693886673028) (lf 131953610063926) (lf 954846693886673028) (lf 954846693886673028)) (lf 833265998702641304) (lf 53332555767837) (lf 3227941)) (node (node (lf 303139) (lf 16913358972) (lf 303139) (lf 303139)) (lf 1613893) (lf 127008761233574) (lf 3539285)) (node (lf 828759099802173576) (lf 5436448837) (lf 141303419363565) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 7449731143) (lf 1859795)) (node (node (lf 11745239183) (lf 16107044899) (lf 11745239183) (lf 11745239183)) (lf 1387141674136125460) (lf 14967038163) (lf 141304224751841)) (node (node (lf 7896026202252887867526) (lf 116561655005256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094074909) (lf 69825364451415) (lf 3424565)) (node (lf 12148056197) (lf 56630687883271) (lf 13429788191944845393964) (lf 3195235))) (node (node (node (lf 10000375941) (lf 10201423896) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 62128917192783) (lf 17114816699)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 14295834777) (lf 3449251)) (node (node (lf 12550627475) (lf 138552693194836) (lf 12550627475) (lf 12550627475)) (lf 8523341883) (lf 1585320401457348688) (lf 3522881)) (node (lf 100616656707719) (lf 44535120453641) (lf 69826572574767) (lf 3211631))) (node (node (node (lf 11208351879) (lf 15033171996) (lf 11208351879) (lf 11208351879)) (lf 3288670225) (lf 132505178546321) (lf 139104127525053)) (node (node (lf 46730922074117) (lf 131953475846196) (lf 46730922074117) (lf 46730922074117)) (lf 855785096552431766) (lf 14832853203) (lf 3473689)) (node (node (lf 122058542596238) (lf 139653010145376) (lf 122058542596238) (lf 122058542596238)) (lf 516145) (lf 57731273252903) (lf 3244363)) (node (lf 10920940892388331929636) (lf 647245) (lf 1974385) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 1335363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3691421747) (lf 1531274456545771588) (lf 141304358887615)) (node (node (lf 30238247673863) (lf 13422362691) (lf 30238247673863) (lf 30238247673863)) (lf 12819341499) (lf 68725718556701) (lf 3309863)) (node (node (lf 1351843) (lf 138554572243056) (lf 1351843) (lf 1351843)) (lf 11953832472922519257092) (lf 62129454243881) (lf 3473751)) (node (lf 1433773) (lf 7315497029) (lf 141303419117745) (lf 3506559)))) (node (node (node (node (lf 873787397950718084) (lf 10200834072) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 100949364644900102929432590) (lf 17249018041)) (node (node (lf 13892968591) (lf 16912449571) (lf 13892968591) (lf 13892968591)) (lf 103915996995749) (lf 118211661586583) (lf 1157564759124345056)) (node (node (lf 1261021641035644936) (lf 13422649416) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8389107741) (lf 140202833862875) (lf 3359031)) (node (lf 56628003282983) (lf 127007083520135) (lf 139104396091597) (lf 3359079))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 62128917192781) (lf 68727732019293)) (node (node (lf 14161191059) (lf 16644374568) (lf 14161191059) (lf 14161191059)) (lf 1396149973036613654) (lf 16711950489) (lf 3178761)) (node (node (lf 33537051025429) (lf 14362173526) (lf 33537051025429) (lf 33537051025429)) (lf 69823216705591) (lf 17248821469) (lf 3293509)) (node (lf 127005338427527) (lf 12101424440460528091144) (lf 110621361578709332567638062) (lf 3375473))) (node (node (node (lf 13356032135) (lf 16107044892) (lf 13356032135) (lf 13356032135)) (lf 91882494582086001678942224) (lf 5839167571) (lf 1139548160517701820)) (node (node (lf 46732801122309) (lf 13087719478) (lf 46732801122309) (lf 46732801122309)) (lf 136901614297269) (lf 9224371956933029675162) (lf 3195163)) (node (node (lf 6509797401) (lf 16644882534) (lf 6509797401) (lf 6509797401)) (lf 565315) (lf 13208364209916567371846) (lf 3359055)) (node (lf 97318121824421) (lf 1794253) (lf 62129722695761) (lf 3375485))) (node (node (node (lf 84122371432581) (lf 14227767331) (lf 84122371432581) (lf 84122371432581)) (lf 3691405331) (lf 1531274456545656852) (lf 1153061709118554334)) (node (node (lf 47832446984199) (lf 15033172035) (lf 47832446984199) (lf 47832446984199)) (lf 12819325107) (lf 139103053766869) (lf 3457321)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (lf 13490495621) (lf 893035) (lf 3440987)) (node (lf 1532079) (lf 14832738501) (lf 1153054011731607728) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123a4c0c38f091d 0x21824c1c3930a26 0xa041694985862e 0x2626312866c930f) (w 0x11da4c5c45f0921 0x19b24c6c6410c0a 0x36414b498f8c0a 0x1dc24c9c2771323)) (q (w 0x265e3a389958fde 0x1f824ccc7ef0e3d 0x67415c499b8fc6 0x1c240c281f50682) (w 0x1aa435286ab0dd6 0x15b24cec00b0d46 0x16bc335499f8c32 0x268e309867e9343))) (q (q (w 0x18c44d2c5990cb1 0x26a64ca86d2934f 0x1c9c33686070575 0x1de435b86b90fe6) (w 0x183424849ab8eea 0x26be3178658935b 0x7a4d8c45f08f5 0x1fb24d9c0e501d2)) (q (w 0x26de3ef89b58fde 0x26e60818107003d 0x178c320899b0f81 0x26be34489ae9377) (w 0x26f625c84c1122d 0x26f449284b71269 0x20b425a882e896f 0x246a25bc4b7107a)))) (q (q (q (w 0x24924dec4c1097e 0x26f44a989bf897a 0x270e25d88329383 0x27164e0883d105a) (w 0x271e3b887ef0ec9 0x11e622f848f08f2 0x1d524e4c7e30e61 0x18bc32e49cb8fba)) (q (w 0x273e3f7878c939b 0x1f3635e87cd0c1d 0x274617382eb117d 0x1dda4e9c7d90e2d) (w 0x1c4a4eac7a50f8e 0xd3416b49d79332 0x276e1a6814e93b3 0x1d9a4eec34d05a5))) (q (q (w 0x27863c789df8fc6 0x1dc24f1c5990a95 0x1e4c3c849cf939e 0x27964e487148f23) (w 0x19a24f3c7d90ed1 0x19124f4c48f0c0a 0xbb446c49eb8fd2 0x196a4f6c9d1114e)) (q (w 0xcec33649ef8c5e 0x27ce3f7872e93e3 0x1b7a4e6c68d1399 0x1b3408046df8fba) (w 0x27d60c482048d9b 0x27de42480eb10a5 0x23244fcc4c111b1 0x27f613b829893f7))))) (q (q (q (q (w 0x1e7c4ffc7ef0f7d 0x236407589349403 0x28162cc86609407 0x1f02357c6af0d9d) (w 0x1e2c3ad46cf8fc6 0x281e0fa83d90e16 0x28262c485c90409 0x7a505c1b705a9)) (q (w 0x10744f44a0d81ce 0xc2c32e44198832 0x1acc386441d89c2 0x263c247470d83ea) (w 0x1b4635986d093d3 0x7a507c7e30e29 0x23c2486c89d121a 0x1982508c2e105da))) (q (q (w 0x1e4c38d4a138b3e 0x285e14c8a158eda 0x286e13b8a1988fa 0x12ae25584c11289) (w 0x12ac49284ad1231 0x28763e3876a8957 0x81250fc1b105ad 0x27cc3f64a21868a)) (q (w 0x288e3c9876c93e7 0x1882512ca1508f9 0xba43104a278d12 0x5dc0bc81ec9453) (w 0x28b63f7879e9457 0x11f2517c63109bd 0x1c2c0fa4a318c1a 0x1fb64ff87ec8e17)))) (q (q (q (w 0x18024ffc1bb03dd 0x28d62d08a3384d2 0x26e24c7c98f0921 0x21c24dcc8fb1102) (w 0x28de0bc817b05aa 0x23d40868105003d 0x274c3f24a39922a 0x28360768a0c9477)) (q (w 0x153251ec5fd0d3d 0x26643ef4a3f8b1e 0x189419d86450572 0xfec1fe854a9483) (w 0xb7c4134a4388b6 0xbac4624a45904a 0x2072522ca4505ca 0xcec15c4a4782c6))) (q (q (w 0x27264e487e09493 0x292e38a87e30df5 0x16aa526c16310a5 0x136c2974a4f8802) (w 0x136e0ab814f084a 0x2072528c37d0a9d 0x18e430e4a53862e 0x295e35d87ea94ab)) (q (w 0xa5a52cc1690ff5 0xb1c0ac4a5b8c1a 0xf644e587b694bb 0x1de44f44a5f8b7a) (w 0x1c9c35b86b90fe6 0xcec28a82b90e46 0x29860bf854c93d3 0x1fcc531c7d90ee9)))))) (q (q (q (q (q (w 0x27c4533c48f14cb 0x14544f486070c1a 0x29a63ec874a93d3 0x295e3948a570c85) (w 0x1c8a535c62f0cfd 0xae4391c7f30fb2 0x1bc3fd4a6d8cda 0x29c63eb86a894df)) (q (w 0x16aa539c00b0e12 0x29d62a5854f043e 0x16ac10c821f03e1 0x29e6194820494ef) (w 0x1f0c37ec7d90df9 0x5fc2f681d714f7 0x29f62a5854f0b1e 0xaa453cc32714f1))) (q (q (w 0x3cc19984da94ff 0x2c53887569503 0x163c3214a7187b2 0x2a1630a86869507) (w 0x2a1e35a87e10c89 0xaaa544c13d02b1 0xe1453a49f593ea 0x2a3613b82949517)) (q (w 0x123a547c2810555 0x1f8c3a44a918a2a 0xa0c1024a938ece 0x2a5e2d2854c952b) (w 0xd4254cc2770571 0xd460ab81510602 0x1acc3584a9b81e6 0x31e14280c68d63)))) (q (q (q (w 0x153c10c85f5149d 0xba40c7854d03e2 0xd0c10d82048d67 0xa044c382ab0552) (w 0x2a7618f881c949f 0x1f7a54fc2870c39 0x1e4c3bc4aa1932a 0x123c552c7271547)) (q (w 0x1a9439d8376954f 0x2aa61ec87530e77 0x2622555c2870409 0x1f7c3f9864506aa) (w 0x1dd435e86b7155b 0x189422f848f0ee2 0xcec54c46bd89da 0x13bc06e847a955f))) (q (q (w 0x2ace1b7854e9563 0x264a55ac6250c89 0x1f943204ab78632 0x2ae623d87690d6e) (w 0x291a55dc45f091d 0x168c1f64abd82ce 0xda42ff85fb0842 0x17fc10c85f8957f)) (q (w 0x2b0e24d86849583 0x2122562ca3f0c85 0x13c44294ac7863e 0x8d40f181c289e3) (w 0x2b2631b820483c7 0xaf2565c0f309b5 0x9dc24a8acd954a 0x164c3214acf81f6))))) (q (q (q (q (w 0x2b4e3c9874e95a3 0x76c1e187018e02 0x9642bd844115ab 0x2b662ed864295af) (w 0x212236dc6bb0db5 0x279c3f24adb81aa 0xdbc320847f15bb 0x2b7e2a6854f0b1e)) (q (w 0x2b86322860508f5 0x1adc35c87e50eda 0x2a35cc7170e36 0x1aae35586a98d52) (w 0x1ade35b876908f5 0x191414b87e50c1a 0x5fc2a947178d72 0x2a42572c58f15c7))) (q (q (w 0x117c23d8ae7938e 0x2bae18c871695d3 0x11ea22ec45d0bf1 0x1c543b382990c1a) (w 0x304062815895db 0x2952577c63b0c3a 0x3645754a5588d6 0x2bc638687bc95d7)) (q (w 0x154a579c3f70c81 0x1ebc2ca4af583be 0x2bde1ec87530d4a 0x5e40de8aab05a5) (w 0x2bee06a884a95f3 0xa9a57ec0c908fd 0x1aec3814aff8502 0x1ca635d87288e07)))) (q (q (q (w 0xa1400f4b018572 0x2c160da82049607 0x2c1e220857b0785 0x3644fe4b0980e2) (w 0x1c7635d871c93fb 0x2c0a539ca7303e9 0x2c2e15782a9032e 0x2bfa586c58f0c81)) (q (w 0x10041c34b0f8326 0x1acc2a6854f006a 0xb7c5474b11831e 0x2bb606c8aec9627) (w 0x2bb423f817f1565 0xa5a559c0d90ece 0x2bb630386b98d72 0x2c56575831901b2))) (q (q (w 0x1c240fa4b1789da 0x2c6630582b88e13 0xf6258dc0710781 0x6345814b1d8eae) (w 0x27d2581c2af0552 0x27d62c6861505fa 0x1f8423b86050c89 0x1f1258fc6b50ece)) (q (w 0x1a3c4bb47c58f8e 0x1a544bc4b218d12 0x1532590cb2112fe 0x7841f682050b52) (w 0x19fc0e186350c6e 0x2b0c24d823d058e 0x17c0bc83690c42 0x2c8e02083868937))))))) (q (q (q (q (q (q (w 0x2142592cad30779 0x1aec3e54b2781aa 0xaa235dc7370bda 0x86c1544b29807a) (w 0x2cb606c82989657 0x2b6a597c7c70e99 0x30c1464adb81b2 0x2cc6549847c8187)) (q (w 0x2cce35a876708fd 0x261a59ac2df15fd 0x169c2a64b3785be 0x2cee1b7847c9673) (w 0x181c3364b3d8a9e 0x2d064ef86d4967f 0x70a5a1c4eb08ed 0x1a8c0054b459622))) (q (q (w 0x13bc43146a58d4a 0x1ad43b3847a968f 0x291c0af88629693 0x2d364ca87129697) (w 0x1a8a37fc7c70dfd 0x124a351c00b0e76 0x2b34249473b9352 0x2d4607d8277169f)) (q (w 0x2b2235ec5150d79 0x5cc5964ac98b1a 0x14a43434b5382de 0x1afc03b4b558c6a) (w 0x2d66344886496af 0x2d6e42589e910c9 0x78a5aec62f0d01 0x117c54841e382f2)))) (q (q (q (w 0x2d86303866896bf 0x2a7a5b1c4b50751 0x2c0a5b2c2050c96 0x5e40da82e914f2) (w 0x70c1408a7e96cf 0xd400f4a7f82f2 0x7c430d8285090e 0x2c0c0c482150556)) (q (w 0x11a400f4487941a 0x2834155861d031a 0xf9c2848487152a 0x12d41d483db07ca) (w 0xba458189f50946 0x17c5068567036a 0x7a243c36902f2 0x183415e4509832e))) (q (q (w 0xe142a749f58926 0x1c7c3b889f4941b 0xae454082bc8e3f 0xa5c303864493eb) (w 0x1ad438a87e11503 0x1b763ed86dc8d6b 0x2a420efc1df0a99 0xa2430e4715939e)) (q (w 0xd1c3434a9588d2 0x2da656482051607 0x2d8e1b484a316c5 0x2a063f4871b1501) (w 0x21225b5c4b91579 0x2af41758b6d82c6 0xef41b78a7c96df 0x1d1c45382590af6))))) (q (q (q (q (w 0x1dc446287ef0372 0x2374548844113d2 0x1a54344845f11ae 0x27ec46588db119a) (w 0x2dac2b383890336 0x201a465cabd095a 0x2b5c031806f015a 0x27a447088ef1152)) (q (w 0x1bc056881a94fb 0x230c5b8cad700c6 0x29f653e8b211252 0x18c03780ad101d) (w 0x12ac459894315ae 0x1a5426084ad14fa 0x29fc11a81bd0d12 0xf9c1c4819b16ce))) (q (q (w 0x12b41d484290842 0x17c0bc89b30982 0x2c2a53ec369157a 0x70c0fb81ff065e) (w 0xda458881791366 0x2d9e55e856700be 0x261c30e810508e1 0x86c10282f705fa)) (q (w 0xa040de8b130552 0x232c4d98a7d16ce 0x13041d483e707ca 0xda40bc8b6f095a) (w 0x2dac55e856700be 0x29ac4f488dc9197 0xea446d88cd084a 0x12b42608a4505d6)))) (q (q (q (w 0xe240cd88cb0c42 0x4642b4805f06d2 0x13bc57448cb957a 0x251c4bf886301ba) (w 0x29f63198637126e 0x2c825b3c4ad1579 0x1dcc1de8b5f0882 0x19c3544b6b8e92)) (q (w 0x2c843ab8ad70fae 0x34406f8b5f07b2 0x11f43bb84e309d6 0x1d343b387c708ee) (w 0x117c5b583bd0fc6 0x324084812c8d53 0x1d941df847d00c6 0x2d7c3b887ef0e8e))) (q (q (w 0xb94354857b1642 0x117c4b6890f113e 0x11c453e861c8d53 0x8140cc8287001e) (w 0x29d42a5854f0b3a 0x5e40cd86a906de 0xa3c2b383690712 0x251c55e81bd1196)) (q (w 0x218a354c1b91182 0x1dc43f787651562 0x1aa42208b2116be 0xf6c4a3892708be) (w 0xda41d4840d07ca 0x232c1c48b6700be 0x2ce42388b648d53 0xe1c020800f0a9a)))))) (q (q (q (q (q (w 0x3c238861c8eaf 0x169c1028199050e 0x192e2a5854f0c96 0x203c3b3c06f15ad) (w 0x12ae45984ab1286 0x1aa4325c7570c95 0xf6c0de828f02f2 0x17c1b483a907ca)) (q (w 0x232c0dc856716ce 0x1aa432589368d53 0x2d9c1d483db07ca 0xa3c02f836902f2) (w 0x159c46581b9037a 0x192e55e82e50c42 0xea2354c4c11579 0x1aa432583e7095a))) (q (q (w 0x2af402f83690972 0x1d5e3f786f88c97 0xe240cd816316b5 0x58c42a48c18cc6) (w 0x29f604280ac92db 0x2d9c32588c112d9 0x2d6e34a85fe9183 0x124a4fac27713e9)) (q (w 0x1c9c3c987791536 0x117c47a838913ea 0x6d425c89391292 0x232c55e85310336) (w 0x8d45b848cb8c96 0x24a446581c31186 0x5e40cd86891642 0x1084212864b0712)))) (q (q (q (w 0x17c1b483a90852 0x25e43b3881a9197 0x4ac4618b5b015a 0x29ac17681e31252) (w 0x10a446088cb0c42 0x2d9c1d484250842 0x17c1b483890336 0x13043258abd0ad2)) (q (w 0x58c431464b957a 0x55a325c64b1037 0x37435c48c1884a 0x37438b46b98646) (w 0x2af425688550646 0x1454465c64b09da 0x2bc24fac64b0c4a 0x8c430785bd02ea))) (q (q (w 0x176418882910826 0x19a44c4857f0422 0x1f4c32086450a6e 0x1e4c3ef878d0fe6) (w 0x1dd43bc87ef0fb2 0x117c5af8ae90ee2 0xea2188c4ed0c4a 0xc4446544138982)) (q (w 0x18941c4855513ea 0x12e452643118c96 0xc461888775957a 0x1872465c4ad1255) (w 0x104a183c307060a 0xc843214413884a 0x1ae443249f58b26 0x2a6e47a82771272))))) (q (q (q (q (w 0x2a02578c9cf0a6d 0x2ac406e876d0f26 0x117c27688650646 0x4b23b6c9391292) (w 0x12b43b64a8180c6 0x192c55e83110972 0xf644e587888623 0x70c1a286868edb)) (q (w 0xd160bc81ff0c6e 0x18c0428ad7108d 0x8d410b8b689397 0x66c4e580ad014e) (w 0x2c0a10bc16302f2 0x85c3fe49cb8c6e 0xf9c21284210852 0xda41c483ad0752))) (q (q (w 0x85e0b4816300be 0x2b42278b5507d9 0x80411a823f047a 0x1aa44284087810e) (w 0x2af41888569042e 0x1a3c0b1885f02c6 0x2a9424942178622 0x2aea160c2c10623)) (q (w 0x14dc3c687ef0ee2 0x1dc603180ac889f 0x85e55e84ad042d 0x1d9c56b87711009) (w 0xe241d488c90842 0x21c402476786d2 0x235c3b3839b02d2 0x8fc4f488dd0d1e)))) (q (q (q (w 0x27b40f188cd0386 0xb9452282eb05da 0xda41c481790336 0x2af408c856900be) (w 0x2db2043cb67042e 0x86c1974217842e 0x2a960cb82aa8ecf 0x2c0e0fb81ff065d)) (q (w 0x2392585c1791615 0x11dc22f89491482 0x1f941b787d90ed2 0x17f42c786490a9e) (w 0x185414f86870d3e 0xa7e185863d04ea 0x14264d985090555 0xe1c53a868f15dd))) (q (q (w 0x6f414f8509001e 0x66c0ff8235047a 0x10a41f284b90ace 0x1084585877509da) (w 0xea41f383db084a 0x5e44d98b670982 0x18f40438217157a 0xda402f85690a62)) (q (w 0x9b453e429f8c96 0x2be406084708a13 0x81417e82f70c3a 0x5e41408b130436) (w 0xa7c5a2856706d2 0xea41f383e51616 0x12e410b89b30982 0xda40bc8b67010e)))))))) (q (q (q (q (q (q (q (w 0x18f455e856700be 0x7ec19840878c96 0xbb43104217865a 0x17c0bc81c3053f) (w 0x1882196c087157a 0xcc60438abd05ca 0x16ac53a8b230a99 0x27a23b4c3a907b6)) (q (w 0x12e447183890336 0x1a123bac4b91196 0x104e1b48ac30826 0x1dd625c87751271) (w 0x4ac05686bd0955 0x10842ff8621095a 0xe2425684c10752 0x1dd411f819b06d2))) (q (q (w 0x6d402f823d0826 0x21c198832d046a 0x12ae3258569157a 0x18841758a9b11b9) (w 0x104c3ba84ed0956 0xcc4196823d0972 0x17c55e864b010e 0x12fc4ab40878ad2)) (q (w 0xb9417681c2865b 0xcb4209823d0c42 0x2042196c05f02f2 0x5fc05481d500da) (w 0x9642a5854f0812 0x254438f87ef0df2 0x239c49d85ff01f6 0xf241e78833116a)))) (q (q (q (w 0xfb41d484bb079a 0x1a043428635084a 0x80411f823d1586 0xe240bc819b0386) (w 0xcc602f81e306d2 0x1c7c3f787df1589 0x24ec46780fb0632 0x2d421e6c83311ce)) (q (w 0x2bac402441388be 0x150c05684e1101a 0x295c54c44ab82ca 0x192e25588250632) (w 0x209a3bac4e10a85 0x15342c7864b0956 0x108421486850666 0x12c425d83a9084a))) (q (q (w 0x12ae1b48389079a 0x12c45a8845f126d 0x255446d88f3128e 0x188c31784ab107e) (w 0x12ae02f83890336 0xea2325c9d7052d 0x12ac33f84250976 0xcc451481e503c2)) (q (w 0x15a42b3808703c6 0x233a402c05f06d2 0x20cc473893b159e 0x12ac33f850f100a) (w 0x17c0f183890336 0xcc40f081e51452 0x7962b38569010e 0x14ac33f858d0935))))) (q (q (q (q (w 0x15a42b381e50742 0xf242d4854a83cb 0x2b2421283ed0752 0x1a04342858d0c6a) (w 0x7940de82c71586 0x159c02f836902f2 0x24e20f2c6210ad2 0x129425889490826)) (q (w 0x15ec0ed43318712 0x1fbc4bc86f904b2 0x3ec210871f0bfe 0x1c425289490752) (w 0x28a40e188c3046a 0xe240bc833111ba 0x23d425d892906d2 0x66c02f884112ae))) (q (q (w 0x15a4043832d03ca 0x104e16f86208663 0xe1c01a803b014d 0xa6c52581d48937) (w 0xc6424d854f02fe 0x924137859912fe 0x3642ff8ac10bf2 0x230c49480711272)) (q (w 0x1f8c3ba8ab28937 0x9642bd81db0df6 0x10a4038849b12f2 0x24a41ed84250842) (w 0x12c425d83a91272 0x230c20988dd094a 0x255c19881b9037a 0x66c19681e51082)))) (q (q (q (w 0x15a42b3805f06d2 0x57443241e5810e 0xcc6200854c865b 0x12fc420449b8a9e) (w 0x1dd64ab832d0957 0x1c041e04805810e 0x2102471c1db1197 0x163c2f248e5865a)) (q (w 0x295e56e84769367 0x1bc2f68a7b03b5 0x86405488110886 0x814020854d0b1e) (w 0xd141c380350076 0x1094210842914ea 0x27041d4857b07b6 0x6f425c84ad0982))) (q (q (w 0x17c1b481790336 0x1a244a785690ace 0x1a3c4a882590396 0x7944028691010e) (w 0x12e42608768868b 0x253c02f8369095a 0x5e41a281c303ee 0x72c344856700be)) (q (w 0x201434880870d1e 0x57442b434583ca 0xd1453ec8330ed3 0x21c0f288050d22) (w 0x1a440438768868b 0x271454dc1e5100a 0x1ae2559c087075a 0x9dc42b86b989ee)))))) (q (q (q (q (q (w 0x2b0c58888ce9587 0x253c2b384b9125a 0x6e4473868912aa 0x1a445598345116a) (w 0xda404381e5100a 0x18140bf83cc958b 0xc6413b8b51052a 0x1c7c3f78713119e)) (q (w 0x239c49d883301f6 0xf3424384c4879b 0xe240cd8ab3158a 0x6e434489550ace) (w 0x20143488345116a 0x20ca1a2c08703ca 0xd1454d83cd895a 0x7944028691010e))) (q (q (w 0xb9408482d283cb 0x121e56e8644868b 0xc8c06e84f71362 0x17fc1fe85fa8acf) (w 0x201603881da8e3f 0x180c3384a9b8af6 0x18242af4ab38abe 0x13dc4d84ac58926)) (q (w 0x11ea575c0d5159f 0x1894243c4f7090e 0x2c2e04b80ac95df 0x11ea588c5af0cd1) (w 0x1fb42f54b2189ee 0x2d163ec87f29647 0x15ba5a8c69b0c41 0x2a4c1e24b5b8a92)))) (q (q (q (w 0xa045948b3496cb 0x262c4e3847a9653 0x1c4036880a96d3 0x2dae3c987a680db) (w 0x124a5b7c5270d05 0x2dce2b28b7193aa 0x1d3e2b18b6b0e9d 0xb525b5c0d515dd)) (q (w 0x17525bac05d00be 0x16ec5034b77884e 0x18242b14b798b72 0x2df64cb83c096f7) (w 0x1f0a5bfc5490ad9 0x1e8c2f28b818fb2 0x2e163df85ea9707 0x124a5c1cb830ac1))) (q (q (w 0x117c1c789b1138e 0x1e4c3d38562970f 0x157a3bcc7790c16 0x1de41604b898c06) (w 0x2b7432342c18926 0x2d165a287a28ef3 0x1e7a3d2c7c70f49 0xbdc3b347578eae)) (q (w 0x1d2a3b3c2ab0552 0xf142f6874b9702 0x15ba3cfc06f0886 0x124a3e3c19b0712) (w 0x163c2a84b8196f6 0x2e362cc865a9717 0x2e3e0648b2110c1 0x55a5c8c0550add))))) (q (q (q (q (w 0x18443404b938a1e 0x2e5e30c82a6972b 0x110c1e24b998a9a 0x2e7630c82aa9737) (w 0x11da358c6b10015 0xf123a6c74d143a 0x70416a4a1d80de 0x2e861c782c0973f)) (q (w 0x2b25d1c38f0ac9 0xd2c5104ba5812a 0x2e9e12082d09443 0x2ea6317834b0d02) (w 0xa044c3823d05a9 0x2eb631982051757 0xf02595cb2b0555 0xccc16b4baf9662))) (q (q (w 0x1b3c2f24bb18336 0xbf430e46cf8fc2 0x2ece0748aa48fc3 0x55a39bc7390e6d) (w 0x1ce61a482d7047e 0x9c25dac6230cbd 0x2eac5274bb78426 0x1fec12d883a949f)) (q (w 0x2eee1c783c09773 0x2ef62d7838f16e5 0x3545dfc45f15dd 0x5400680ee9783) (w 0x2f165a2866e9787 0x2f1e1c785af0aca 0x1fea3d1c7d90f45 0xdec2a54bc98886)))) (q (q (q (w 0x3745904bcb8b36 0x2f3e2a4856a979b 0x19aa5b4c45f16d1 0xc7c4284bd18c4a) (w 0xccc3414bd3924e 0x2f5630386230576 0x27725ebc5911551 0x15425ecc2810212)) (q (w 0xd1c3414bdb8c22 0x7125eecac9040a 0x5ec14641c582f2 0x18ee2c6863a851b) (w 0x174a1d5c3690755 0xda41d345d38b12 0xea61b483a8874f 0xe1a238c36b08e1))) (q (q (w 0x5e40e1438786ce 0x7260bc81c88387 0x17520e3c179038d 0x161c2d545d58b12) (w 0x6660bb81988b57 0x2f62061c3050185 0x16245bb430585ba 0x165e2bf859696ef)) (q (w 0x6aa2cac57f0b29 0x5c40d741ab82e2 0x6b60b881ac835f 0xdda1bcc35f06f1) (w 0xd841cc437786be 0x16fe2c085be8733 0x151a2dec5810b79 0x5bc0c245478b06))))))) (q (q (q (q (q (q (w 0x61e0b78186830b 0x28e24ffc07d13fd 0xb7c5944a39914a 0x2afe0fe8abe9653) (w 0x106253bc58714ed 0x96c3cf44198a32 0x2f5e2bf8bd68f3f 0x2ef25e3c575178d)) (q (w 0x16045bc4bbd8aea 0x26760b7899c96f3 0x2a356c6ad0015 0x1b1405c400b8d4e) (w 0x2e636380b88d4f 0x7d2362c70503e9 0x1c3c11941f58e0e 0xbd639582f48467))) (q (q (w 0xf62363c75307b1 0x1d641ec47058eaa 0x1c3e3ad83d88e0f 0x107a1ecc75d07b1) (w 0x1df4269441f8ebe 0x1d4e3c084d28e57 0x151a269c77f09a5 0x1e742a347558f32)) (q (w 0x1d6e3cb85468eb3 0x183a2a3c79b0a8d 0x1f44307475d8f9e 0x1df63ea860e8ebf) (w 0x1a9a307c7d30c1d 0x1fbc11946a78fde 0x107e3f7841e8467 0xbd205cc7e30171)))) (q (q (q (w 0x1f8c39542f58fc6 0x1d763f1875c8e57 0x1b623afc7d90ebd 0x1e4c3a946d98f26) (w 0x1b163ed86c48ea7 0x1bb2363c7db0d8d 0x1f7400546ed8fba 0x7d63ee81f48017)) (q (w 0x1d6a382c7dd0e09 0x1f5c361475b8fba 0x1b2e3eb86ca8d87 0x1bd2377c7d70ddd) (w 0x1f5c3a146f58fae 0x1dfe3eb87ac8e87 0x1cf23aac7d70ea9 0x1eec383473d8f76))) (q (q (w 0x1b863c586e08e0f 0x1e1a39fc78b0e7d 0x1e2c35647818f16 0x1c3e3c5870e8d5b) (w 0x1ba2371c72d0dc5 0xf8c00f46e98e5a 0xdae1b5801e87c7 0x7a1b3c367003d)) (q (w 0x241400f472d90ea 0xd761ae801e8f0f 0x7a1b4c369003d 0xf7400f436d86da) (w 0xfa61f4801e87bb 0x7a3c5c8ad003d 0x23ec00f479391f2 0x1e66488801e8f2f))))) (q (q (q (q (w 0x7a3cdc915003d 0x23f400f479d9212 0x1eee46f801e8f5b 0x7a3e7c903003d) (w 0x240400f47d19056 0x1f56463801e8fa7 0x7a3ebc809003d 0x741f6401f909e)) (q (w 0x1f6643c83ec803b 0xfb2009c01307d9 0x22543ec40198032 0x30e0bd80c287db) (w 0x1e1a396c16d0e59 0x21dc1ae47879126 0xdb60be836c86bb 0x151a3acc1750eb1))) (q (q (w 0x5d43ad454782ea 0x1d560ba87548eb7 0x1e4a3c5c8690f15 0x22043cb479390fa) (w 0x1e6645087988f2f 0x1e723cdc8a50f35 0x22143d6479d9132 0x1eee43887ba8f5b)) (q (w 0x1f423e7c88d0f9d 0x22243e947d19042 0x1f5643687d48fa7 0x7a3ebc8010fad) (w 0x2be416b401f908a 0x1e7e2bd879e8fb3 0x29ca3edc35f17ad 0x60c3eec27b04f2)))) (q (q (q (w 0x24323f1c29b052e 0x25ac0098019003a 0x434082890c8fdf 0x20260dc856e9003) (w 0x1fe4415c7290575 0x18cc134832a909f 0x166433086590c02 0xa0c2ce832e90eb)) (q (w 0x2e7415782ab0a9a 0x11442fc4877831e 0x148c00c48798b36 0xcbc15448958a3e) (w 0x22b630a86371656 0x231e0c782850555 0x234246fca2105a5 0x234247cc8c9071e))) (q (q (w 0xaaa47dc8d70b5e 0xc6456348fd831a 0x240e4d5898a9203 0x1704482c1b90ad9) (w 0xf415349098a92 0x118c2308a709223 0x29c622083c4922b 0x283c4ef8a31052d)) (q (w 0x1c5e5768716958f 0x67e0cf81a514e5 0x75a576c62f0d05 0x10fc1ec4af98336) (w 0x2dc0994bd7886e 0x15fc2c085e4816f 0x5c40b781d697b3 0x2f8627183d897bf)))))) (q (q (q (q (q (w 0x165e38787b30b2d 0xaea5f1c27f0575 0x8ec5db4be58c1a 0x2fa6319865c97cf) (w 0x2425f5c09502ad 0x68c2b14bed8806 0x1016202865c97df 0x178a5f8c1a10579)) (q (w 0x16143204bf38b1e 0x2fde314864497eb 0x8b43354bf98626 0x1b1c3b0422b8456) (w 0x2fee1a68aec8ec3 0x29e2368c6d107b1 0x2ff60bc85890482 0x2fd25ffc60b0ac5))) (q (q (w 0x5bc0ec4bf58afe 0xc3c5fb4c0182e2 0x300e20d855e97ef 0x762602c5c10bfd) (w 0x185432e4c0780e2 0x16043344c09855a 0xe742b54c0b8b0a 0x303e0208366981b)) (q (w 0x19b2608c02903b1 0x5dc6074c138666 0x3056316866a981f 0x27ba60bc5c714d5) (w 0x16f260cc3290b42 0x9443854c1b8f7a 0x6f42b64c1d8496 0x1a2c60c4c1f8b8a)))) (q (q (q (w 0x4c00c87ac9833 0x1a1a610c941003a 0x66c0ec4c238c22 0x11da612c70305b2) (w 0xd0c1024c2788c2 0x1d5e3ab81da9853 0x1fba615c1a303b1 0xd043854c2d8c62)) (q (w 0x30c63d08562985f 0xf02619c6330cb5 0x646074c3586de 0x19fc308856c986f) (w 0x15aa61cc68f0b82 0x1704043867f0c22 0x1ea261cc68f1872 0x277c23e4c3b8e52))) (q (q (w 0x30fe3e68764987b 0x27ba620c5ad0cdd 0x1a245764c438d12 0x7400c879c988b) (w 0x266415d4c4792ce 0x9040e14c498e5e 0xaa2625c56f0ad6 0x9142e949119222)) (q (w 0x10162028c42989b 0x1a02627c6250cd1 0x1872628c5c9069e 0x108c2ea4c5389ae) (w 0x315e06a8b2098ab 0x1eca601c38d1805 0x1cfe2ca83770e7e 0x316619c81a70571))))) (q (q (q (q (w 0x158262dc1a90579 0x180c3438c5d8b5a 0x15b262fc6450c46 0x198c630c56b03ca) (w 0x319618c864298c7 0x141e28683df0a0d 0x2ac056802f0121 0xb5a286c0970157)) (q (w 0x90c0504c6781e6 0xf94290815302a2 0x90e3ae87f08143 0x154a634c7f70cdd) (w 0x14c5c84c6b8b1e 0x31b62cd86009723 0x31be3128a870fe1 0x17c1208569038d))) (q (q (w 0x16c41c6855e98e3 0x31ce2d7866e871b 0x281a63acb9d0a9d 0x19b420b85b70c5a) (w 0x26544da848f0cde 0x31e6500856498ef 0x15325bdcb7b1301 0x2f3a63dc59d0326)) (q (w 0x21c2b64c7d8b5a 0x2a8c6344c7f8ad6 0xd12634c9810b5e 0x15242a64c818692) (w 0x321634786209907 0x163c643c5490a95 0x2c7c324836f1913 0x9145d34c8b9336)))) (q (q (q (w 0x32360e08b5a974f 0x71a647c6950c41 0x66c16b4c9180b6 0x32562a48c7e9927) (w 0x16d41c58419083d 0x157a20cc9b5132a 0x325e24a841f93aa 0x178a64cc9d50ac5)) (q (w 0x2e9c5644c9b8fda 0x327651086850d06 0x2b164ca8a2d1589 0xf0a64fc23b0d09) (w 0x15c0ab4ca18e8e 0x117c5de4ca385ae 0x132c267847a994b 0x5c40b982b8899f))) (q (q (w 0x32a607d8492994f 0xa5a655c5490c39 0x5744144cad84ee 0x32be312875c9053) (w 0x32c628a833b1355 0x2132659c2eb0655 0x2b643354cb582c6 0x16b464a4ad986b6)) (q (w 0x2ad265cc66f196f 0x295e27b831f14ae 0x1a1265dca15052d 0x91c0ab45c98b92) (w 0x3744264cbd8d0a 0x330622c8542997f 0xe6c2b54cc38d32 0xb9c0c782ae8737))))))))) (q (q (q (q (q (q (q (q (w 0x331e2e0867e998b 0x171c664c5230d09 0x333606e82969997 0x11f2667c21f0331) (w 0x32fe1af8363197e 0x1a12668c5270d09 0x1dea342c5c70a5a 0xd3c5b7482b9056)) (q (w 0x20a2669c6970c5e 0x32d447f884d097e 0x1c4c14b48299216 0x2140964cb58f9a) (w 0x335e563877299ab 0x27c266cc4711955 0xbec1974cdb8c4a 0x337e13b875c99bb))) (q (q (w 0x153a670c5990a99 0x339654b8ce3870e 0x32e2673c5a90331 0x265c6544cb98676) (w 0xcec15d4ce98782 0x1882676c27719d7 0x18446314cef85d6 0x33ce150854c99e3)) (q (w 0x313633f8c4d0d05 0x33d63d487291491 0x336a67bc1a313d1 0x10c429b4cf98a2a) (w 0x33f6083812c99f7 0x30ca67fc5270a85 0x8942d54c338b32 0x340e2a4854e9a03)))) (q (q (q (w 0x137a65dccbb08f9 0xa5a26fc51f0c6a 0xc745684d05969a 0x341e07d8cec95a3) (w 0x342612e84430bd5 0x17aa685c2230b55 0xc6414a4d0d84b2 0x195401f82ae9a1f)) (q (w 0x153c2a68a97070e 0x3446174818f0946 0x152a689c19b03b5 0x185c68ac54f199e) (w 0x34660dc81ec9a2f 0x196268dc34d05b1 0x1a2e31785990d16 0xaaa68ec1b905a9))) (q (q (w 0x305a68fc18f01ca 0x8740cc4c178a46 0x348616d82a8843b 0x2a3e16d818f151d) (w 0x1e5a691c9ad0579 0x24c400c8013003a 0xcd40598a729a4b 0x29ce15c8c59057a)) (q (w 0x1894520853314d9 0x8ec2ea4d278676 0x63c14182a69a53 0xcfc1a08a069a57) (w 0x34be02081989a5b 0x1534698c54b0436 0x166450286590c22 0x15244044d338d2a))))) (q (q (q (q (w 0xe362ba838c9a6b 0x34de06880df0d61 0x1f4269cc4ed163d 0x20e40098019003a) (w 0x34f6180813c9a77 0x196411182f70409 0x4c6234d3f8cba 0x42416b4c4792ce)) (q (w 0xe401781e69a83 0xf401881e6805f 0x1f763ee8296807b 0x2caa69ecd3d02a1) (w 0x2fc40c24d4381d2 0x1c2435686ef01fe 0x83c32446ef8e16 0x91c21785d297e3))) (q (q (w 0xc845f882949a8b 0xe625f8c99b141e 0x14544c74d47881e 0xe3c4f44d498676) (w 0x1ca43fc8cb893d3 0x117c28a89811116 0x38265cc7271546 0x58c36386c91a1e)) (q (w 0x14dc31383710a26 0x11043be847b08ee 0x1a3c44f889709da 0x1e4465c88a30d12) (w 0x1c9c3948a0f13be 0x2400181730e42 0x223c439817502de 0x5cc687400388be)))) (q (q (q (w 0x2a8c4c54cb982de 0x5cc22f85150c1e 0x1d7c5564d0f82ea 0x1454276845f0f9a) (w 0x12b425c888310fe 0x2ab60ba81730c4a 0x138c08085b50da1 0x14dc4f8866909d6)) (q (w 0x1d7c687878d0fe6 0x2400381730f9a 0x1454447887302ea 0x300443346d188be) (w 0x11dc1d983b11a6a 0x1c143664d4b8712 0x21bc4458d4b09d6 0x29245af89811316))) (q (q (w 0x1c0c4ef89950832 0x1e543c7878d0e52 0x24003817302e2 0x117c28a888f10e6) (w 0x1e22086d10c56 0x15ec60087010789 0x1ffc0318cd510ce 0x14dc23a8169025a)) (q (w 0x21fc2208515000e 0x12b425c887b1106 0x225c08c861f0982 0x324556889f0d2a) (w 0x1ffc0428866800f 0x32e2004c25d04b2 0x21ac43381d51496 0x5bc0b882eb05da)))))) (q (q (q (q (q (w 0x5a404287fe8da3 0x1c6437f81d510ce 0x1c06031816f02e2 0x1ec04088c70e59) (w 0x222c65b85ea8f2b 0x15ec381838f0f96 0x1e5443381d515ae 0x11043808cb910d6)) (q (w 0x1304256887b1106 0x5c403180090da2 0x1a3c44b80c902de 0x1c4518689113e) (w 0x1c30f812c800f 0x12fc44340078192 0x21fa003c0070013 0x130425c887b0006))) (q (q (w 0x5c415e80038232 0x21bc441800902e6 0x1c07981090216 0x4145d9872c800f) (w 0x30a2085c281021a 0xd2453c82a70326 0xb7c140889102da 0x1c060ae88428da3)) (q (w 0x2cdc085872d903e 0xf2085c2df0da2 0x2dc42b1403d842a 0x21ce0b388868da3) (w 0x158a447c03103e1 0x5d40b88aad871e 0x1c04182881e95af 0x1c0425f881e96e3)))) (q (q (q (w 0x1d9406489b09767 0x117c07987cd149e 0x21fc44184ed1a1e 0x5b40b984b9095a) (w 0x207c16f81751122 0x2dc445186250e02 0x2ecc443810b113e 0x5c4603410b9136)) (q (w 0x3b447e416d82de 0x63401881ec8e03 0x300622f8cae96e3 0x2b25bfc1bd16fd) (w 0x9645ef4c0788b2 0x32be2cc8c829853 0x226a65cc61b0555 0xaf2396c72d097e))) (q (q (w 0x2b342484d0f81f6 0x352e0c98b38959b 0xbac6a6c167103d 0x353e39688870c42) (w 0x226a6a8c5c116b9 0x63c5cc4d4f9a9e 0x354e344889a9733 0x1a5444b4d559a9e)) (q (w 0x1e942b085af1136 0x5cc0b88a490e4a 0x12b46a64d5782ea 0x19bc28a88831ab3) (w 0x5c452487290ff2 0xcec396888702e6 0x221c65b810b10de 0x355c445889b0e5a))))) (q (q (q (q (w 0x42c4378d551146 0x12a44414d559a9e 0x16bc43d866f0a2a 0x225c39688870aea) (w 0x34426abcd4f0d2a 0x34466a784a90a92 0xc6a480fb103d 0x1cb44438d111106)) (q (w 0x222c3938aa31a9e 0x292439487f91aae 0x21bc19d817102e6 0x207a001cd550216) (w 0x344643d81670982 0x225c00188670af6 0x1cb4443889b0d2a 0x354c4518d551a9e))) (q (q (w 0x2f142b040039a9e 0x2f7c53d85ea8e5b 0x29ee2bd844104b2 0x2f1619d87230cd5) (w 0xd46a4c401070d 0x356425288869a9f 0x35560648ade9aa7 0x1d726abc6910c41)) (q (w 0x35660ba817308be 0x11dc064836f18e9 0x5c46874d5b88f6 0x2143594d0f82e6) (w 0x222c0b485490ffe 0x207c260887b15ae 0x1ca451686211a1e 0x117c6ad876f0eca)))) (q (q (q (w 0x42c437889109da 0xc44f8d531106 0x63c1748bb3110e 0x21ce5d988728fff) (w 0x356e43f84b9103e 0x145433447ff8ffe 0x130443d4d5d8c4a 0x17ac40f84411abf)) (q (w 0x1c0c4cc87cb1a1e 0x21bc12c8c290df2 0x221c3ff88670216 0x35866a988831766) (w 0x343c56b8d5f103d 0x30a437c8999145a 0x1ffc433810b10de 0x222a3ffcd531106))) (q (q (w 0x35842d687ff192a 0x1e523ffcbb3110e 0x1524359881f0252 0x222c1748a2910e6) (w 0x22442bd857510ce 0x221c68887ff0006 0x1fc44f847959766 0x228c31285151ab2)) (q (w 0x42c43786210d1e 0x1e5444b8d531106 0xc44f8bb3110e 0xc25c887e8007) (w 0x2ecc4438d4d05d6 0x42e27689b08007 0x226a3cac5950c85 0x100453b40038006))))))) (q (q (q (q (q (q (w 0xea23ffc54d0a9e 0x22462b68873884e 0x226a5d9cd351115 0x17046314d119ab6) (w 0x5cc35c88429ab3 0x3446688800310d6 0x5bc4fe89d71a1d 0x2692687c00310d6)) (q (w 0x2ac44214d5b8d32 0xd4c14a4843910e 0x1c0c38e8ca717be 0x15e456b87a90e52) (w 0xc435816f02e6 0x225c2d68a7a86a7 0xccc4518d510d02 0x21ac0b88ca7155e))) (q (q (w 0x15ec6144a7b8006 0xa541858b8d112e 0x1c843928a0f0dfe 0x21ac0b7817314f6) (w 0x1c845574a7b8006 0x188c317875d1146 0x21ac0ba817302e2 0x29ec0044ad78006)) (q (w 0x207c44d83531116 0x227c22f8ad71a1e 0x207c44d8d5f1a22 0x226c17688671a1e) (w 0x226c3108d0f103e 0xd4e17186208013 0x288c22f84bb1085 0xc4358b530e36)))) (q (q (q (w 0x15ec2cc88969087 0x1964421887b02da 0x288c311847b09c2 0x1c6438d87cd0dfe) (w 0x207c06c8b530e26 0x5d40b9862105ca 0x21bc1a9886708be 0x226c688889f0012)) (q (w 0x207a004c00310d6 0x5cc5a98299000e 0x1e001886b02de 0x315406c8b3b07a9) (w 0x2d6c26081bd103e 0x18c445887b192a 0x21bc1c485770af6 0x2abc5af8bdf03aa))) (q (q (w 0x26644ca86ff1446 0x1c38987190e36 0x117c0b7817104b2 0x225c451800310d6) (w 0x1a5c6a6888682db 0x226c0048d11113e 0x21ec4c08bb282df 0x2d7c43783890982)) (q (w 0x1c4c4cc8995155e 0x21ac22f8171000e 0x219c0b785150006 0x1a5444388a302da) (w 0x226c00486970d12 0x21fa001cd11113e 0x3532003c0030962 0x221c001887f0972))))) (q (q (q (q (w 0x1c743d44003800e 0x26315875c800f 0x11ea001c0031135 0x354c441416d942a) (w 0x1041c340038006 0x167c228860082df 0xe001889a82e3 0x1d520b9c3650a8d)) (q (w 0xd943ac417586ca 0x1d561b2875a8a8f 0x347a3acc4091a01 0x18bc456475b85ce) (w 0x10163178404903f 0x10622cbc57f0b2d 0xa143ad44198a32 0x101634484048eb7))) (q (q (w 0x1062421c51518d1 0x2f8423b4419886a 0x10cc03389151a6e 0x37c1de83c10872) (w 0x13ac1ec48678006 0x7461b486b89c6 0x1b4537882c90df 0x1c245bc817480db)) (q (w 0x19a4108823105e6 0x1fdc5fa86411312 0x2a8c4cd875d0e56 0x3f405a898b0ee6) (w 0xc22f882904fe 0x8c41798708816b 0x19044c486690422 0x2a8c4cd87f717ea)))) (q (q (q (w 0xe4407f84930ee6 0x20a436486cb0d4a 0xbcc617472b8006 0x2fd432089890422) (w 0x1dcc551899b0fee 0x844384487b8006 0x1fc43ef8c0b0c82 0xbcc1a0875d0f9a)) (q (w 0x1d4a43fc0030566 0xa441ec80e1027e 0x1fdc4cd875d17ea 0x151c43f866d0fe2) (w 0x21ec247838b071e 0x3ec35586ad0d62 0xc395882901fe 0x134c09f81308523))) (q (q (w 0x1ebc2ca85b50e1e 0x84417983410d8a 0x2fd432089890cd2 0x21ec4cd87f70dc2) (w 0x262c3b98aa314c6 0x117c41480b50522 0x2d6001837106ea 0xacc35885470f99)) (q (w 0x26241c8838f01fa 0x26544da848f0922 0x11ea098c0031052 0x1f7c3b28645016a) (w 0x2d622f83750262 0x844307870d0a8d 0xe3c15982f30682 0x262460586410c8a)))))) (q (q (q (q (q (w 0x26d43f4848f0922 0x11dc3b28a23132a 0x2d6001845f016a 0x1a8a098cb6508ed) (w 0x1a34535413f8006 0xace3498cc08523 0x11ec1a0ca150535 0x196432d84e10616)) (q (w 0x183e200866089a7 0x1a8e4cc89951a45 0xe3c08f89a91951 0x5ba370c0fb00e2) (w 0x1d4e2a6872b87fe 0x18343228add1641 0x2c642b0487b8c0e 0x220e1c7855e90ff))) (q (q (w 0x1872443c0fb023d 0x1342b2488b8c5e 0x5cc1c885af0926 0x10641ec870f0d62) (w 0xc51689950c12 0x23cc182897e912f 0x7b244dc8db107e 0x147244fc07b036e)) (q (w 0x124a28ec7050f12 0x139423b4705871e 0xc358813f07b2 0x3f413f82bc8f13) (w 0x13cc57984769147 0x382456c99b13be 0x29be00186a50d92 0x187253dc209030d)))) (q (q (q (w 0x6cc0f34ad78ce6 0x41c08187d295e7 0x9dc18c8d269633 0x2d963448a6a96a7) (w 0x13b429b89cf1315 0x3f407f8a6e939f 0x8bc2f54bb381f6 0x8342cb4bdf8452)) (q (w 0x34825f0c5e30bd6 0x31241ad4c298502 0x19ba617c33b04ee 0x145c3344b239646) (w 0x1d141cc4c378c56 0x145c28c8a069893 0x9e44c84ca78006 0x34063468bfa9323))) (q (q (w 0x2de2687c5a70cb1 0xc3f14b798006 0x67e001819e8fc7 0x2a352c0030d49) (w 0xc48a400b8006 0x1ac600186b0922b 0x1ab2355c0030d55 0xc38546ad8006)) (q (w 0x1c36001870c8e17 0x1b12384c0030e11 0xc0fa46c58006 0x281e0018a0683eb) (w 0x31da60ec0031839 0xc5394c778006 0x34460018d2c94e7 0x34da3eec0030fb9))))) (q (q (q (q (w 0xc3774d1f8006 0x1ec0db81ee8007 0x20d404288128ddf 0x348e34a83529a43) (w 0x1bde35686f70359 0x2412693c99f05a9 0x347c1ec49058a92 0xb540d882049a5b)) (q (w 0x1bc269bc6150c66 0x23ca6a6c1850d5a 0x1bd40d54d5186a6 0x2d9447941ab8e12) (w 0x14643374d5391ea 0x35862208b229abf 0x1f4a6b1c4410bd5 0x253c00e80130032))) (q (q (w 0x359e35883d89acb 0x10ce219838b0779 0x28b415e860b0ac1 0x35ae2cc86009ad3) (w 0x1f42307c3ff0c1d 0x27fe4ff81ef0106 0x35b60f7803303d1 0x20b26b7c6150cb1)) (q (w 0x214a5e4c83b1792 0x1ae2069c0d901a6 0x2c126b8c5670c0e 0xb745d54b0582f2) (w 0xa5c0148d4c9ae7 0x6542a94d4d852a 0xe4468f85469aeb 0x2c3664d77871e)))) (q (q (q (w 0x7dc0ff832a8d9b 0x35ee16d8afe9af3 0x35f628985111639 0xb4c555c1b11555) (w 0x237a6bfc2e305ae 0x2a9246fc2d71556 0x1a1a555c0e905ba 0xc5c6664d819442)) (q (w 0x360e1b88d66999b 0x1fca380c2db0e01 0x68c33581d70dfa 0x361631285af0aee) (w 0x361e13b80fb0575 0x36262c3858d0cb5 0x152c6c5c16f0a99 0x36362c5858707c2))) (q (q (w 0xea26c7c19b0ad9 0x17c2b5405580aa 0x162c2c48d918ada 0x2c743a183989b27) (w 0x1d0e0ba8b1c8733 0x365631285150169 0x26826cbc1a31531 0x36408f4d998c4a)) (q (w 0x367636d811e9b37 0x281a6cfc4a31b19 0x182c4414da18b26 0x369634089729b47) (w 0x32461688c9105a5 0xa5a6d3c9d51301 0xe3c1de4b6196c2 0x36ae2548d9e9b53)))))))) (q (q (q (q (q (q (q (w 0x1a8a525ca4b03b9 0x1ac462446a381f6 0xaf43068ca89893 0x161c2c686589b5b) (w 0x1534697854a9b5f 0x162c2c381fd1a5f 0x17402c8a889b63 0x15c5444db3802a)) (q (w 0x17e26dac01500b6 0x36de4a7869b08b2 0x2ece23b802b1765 0x25aa6dcc16310b9) (w 0x162c2c4894f18fe 0x129425d83a89b77 0x25ac6c9856b1b7b 0x36ec2c583e70b12))) (q (q (w 0x35061708d409b77 0x20e442ec15d10b9 0x17de2fb83d49b7f 0x19fa6e0c1671071) (w 0x253c3488dc38a4e 0x36e62c4858d1b72 0x12ec6c64dc592d6 0x11726e3c96b0962)) (q (w 0x259c4b7826d0d2a 0x117c1c788430d7a 0x12b426089411242 0x161c1f383e10b12) (w 0xf864a78dbb12b6 0x24c44a7833b1b82 0x11760b3894e87cf 0xf84421c3331a81)))) (q (q (q (w 0xf9c476885d1072 0x37144b9896b1262 0x12e46e043e19b8e 0x25ac6e3894f07c2) (w 0xf9e4f2835a87c3 0x36c242ecdaf12dd 0x27a44a049e585be 0x68c0b38839095a)) (q (w 0x253c49089e511da 0x187c2fc845908ae 0x36ec4ad85870b12 0x7f4138826f1176) (w 0x138467d49e58402 0x1e3434a8daf0bf2 0x260435e899512de 0x248428a845f071e))) (q (q (w 0x12b426089311282 0x256c2c385890972 0x367c4a049e99b76 0x9c44f48dc099f7) (w 0x36dc10081fd07c2 0x9c413785870b12 0x25ac10081fd07c2 0x116434985f89b3f)) (q (w 0x2dea6d7c5870b12 0x14ac4a04b7b871e 0x3fc5c0452b96f6 0x13b442e4941872e) (w 0x68c295485d89c2 0x256c2bc850f11da 0xd3451689951b76 0x143c34085370f1a))))) (q (q (q (q (w 0x21742c4858d0cfe 0x17e421884b91262 0x24842c485870d1e 0x1a3c2fc84571b82) (w 0x25cc6d7894f12d6 0x22ec13782711b3e 0x8042c481fd07c2 0x139432043e18b0e)) (q (w 0xd345b7452b8c4e 0x21765ff82b88cff 0x7725c0c729145a 0x3443664bff80e2) (w 0x319e1998c669b3f 0x2dee4ca8a2d16f5 0xf842c5858703bd 0x17e422c845c83bf))) (q (q (w 0x9c413785870b12 0x36be0fe81df0402 0x1a544a78b1712dd 0x9c44b58daf0d36) (w 0x36be10081fd03be 0x1a6c4b989e9129d 0x77c0fe82710d1e 0xb94310896b0402)) (q (w 0x77c0e28daf1072 0x25ac6dd83e10402 0x18746d5847093d3 0x11cc4f488d50502) (w 0x542c583eb0b1a 0x8040ef81c5038e 0xfae4b58dbb07c2 0x14540ed8b7b0df1)))) (q (q (q (w 0x248467d857900e2 0x253c0cd8249096a 0x256c34789730d36 0x7f413884b91072) (w 0xf8410083eb1262 0x77c45d896b1b76 0xb1c4f28da487d7 0x7142c4858d0c42)) (q (w 0x36ec1f0820103be 0x15320efc3eb12d6 0x36c21f0c58b0b0e 0x70a1f5c41305c6) (w 0x32ca46ac56d1b26 0x36246df820303fa 0x162446a41fd92de 0x3692100c58b0402))) (q (q (w 0x16242c683330676 0x23561768dbe8407 0x16362c4858d1b85 0x25cc6c2817f07c1) (w 0x20e40b3894f0b1a 0x9644ad8db105d6 0x80c46a88bb0402 0x77c2fd896703fa)) (q (w 0xfac47685870b12 0x13046c641fd8c42 0x253c6e082018972 0x3532101c1fd0d2e) (w 0x365c14b82bb0166 0x2abc56881a904ee 0x1c7439486250632 0x36643f8899b0ff2)))))) (q (q (q (q (q (w 0x66c55743e18676 0x20e4258845c87d7 0xf4451e42018402 0x152c1008d8d0976) (w 0x77c2c585870b12 0x77e6dc820303fa 0x14da0fec17f0535 0x2b1a100c4410a2a)) (q (w 0x2804441420381b2 0x26ac4d6884e88bb 0xcec07d858799b6 0x162e5338b108b13) (w 0x18242c6c7a31105 0x16bc588858b0fe6 0x27cc1ad458b871e 0x1542427cd991073))) (q (q (w 0x9f415c48bb82fe 0x23b62728c2691ab 0x158a362c6c50f5d 0x1d842234921833e) (w 0x1d8619b8c14888f 0x1aaa498c0710789 0xd6a4a7c7090342 0x3e4358495b84b2)) (q (w 0x9541ad496781ea 0x1246d6496f863a 0x2a3a4b9c0fb0096 0xfc42f649ab8192) (w 0x104420a83bc935b 0x2f5c2c885e293cb 0xcf419b870a93d3 0x28f62d785649403)))) (q (q (q (w 0x2dee2d78b891341 0x2ab25c4c45f1159 0xf2c2a94aad8336 0x30560cd85648797) (w 0x1582613c3390005 0x16bc5888cb38c06 0x361607f86aa99f7 0xe1a4a0c1a91281)) (q (w 0x37c3554d89806a 0x77e0ef896a9b1b 0x25ae03280f9023d 0x104620d84110bd5) (w 0xd6a680c5271a01 0xe5c24941418282 0x357a6c9c9670d62 0x105c6274da59402))) (q (q (w 0x13ea6d5c519091e 0x123a383c7070f0a 0x149c1594d479a8e 0x77411481ae9b5b) (w 0x19408f41af83b2 0x36be02881d88453 0x1e563d786290f29 0x19aa6d8c25903b5)) (q (w 0x13cc1ec4db78676 0x76453d81da9b73 0x9c1d98aa894f7 0x133c249811f082a) (w 0x11ec23e83f51316 0x9742f6402788be 0x36fe06a88469b77 0xf626e0c55d0cdd))))) (q (q (q (q (w 0x145c28c86251712 0x37161aa8b3e9b87 0x371e2e7834f16b9 0x37264708d011251) (w 0x372e0e080e50fa5 0x359a6e6c27d0e15 0x31ca6e7c3750716 0x2eb25d8ccfb1762)) (q (w 0x7042b74bad83be 0x188c60982d29ba3 0x139c27a8d669827 0x8c6084dd381b6) (w 0x8c01481dc9823 0x16142c187cc9bab 0x103c20b85e29baf 0x37661b883d8881f))) (q (q (w 0x376e0c083150535 0x367e41480df1b3d 0x19b420b862b07b1 0x8340ee44178cde) (w 0x377e41486cc9bbb 0x373c6bb862b0f99 0x3786068845f06e2 0x26726f1c0dd1039)) (q (w 0x215a6f2c2770302 0x1ac42a34de781ba 0x37ae04a80609bd3 0xbce31682f30cd9) (w 0xdda6f6c5c1179d 0x1e14363873d0716 0xdde1fa84fb0f06 0x1cf61c5838f0e85)))) (q (q (q (w 0x936129824d0e11 0x94e27984e51639 0xc4e31483130c8d 0x178a059c0b31bbd) (w 0xfd409f455d8aba 0x154209fc47b08fa 0x376423b47438cae 0xdc41c88dce8f0b)) (q (w 0x37665fd88e69b9f 0x7626d7c04b1b5d 0x36bc249804d008e 0x1c1c1fc89ac808f) (w 0x36be6ec8956935b 0x26b210ec0390439 0x15924d6c4110996 0x37660d18d970cce))) (q (q (w 0x37be2a485c10ad9 0x37c61c880670781 0x152a6f9c1a30ac9 0x33c6e94df58c22) (w 0x37de0b1884a9ba7 0x2f8a6fcc5cf0521 0x169c0cc4be381fa 0x37f612c85ec9bf7)) (q (w 0x2a2a102c1df0409 0x77c3ec4a8b83be 0x293e0ef8a4e8fb3 0x29d2359c1df0d65) (w 0x77c53f4a7583be 0x28860ef8a2094ff 0x2f7253cc1df14f1 0x77c0094bdd83be))))))) (q (q (q (q (q (q (w 0x660ef80188027 0x225200ec1df0039 0x77c64e489583be 0x34fe0ef8d3e993b) (w 0x35fa437c1df10dd 0x77c6c04d7f83be 0x2c160ef8b049b03 0x34da46fc1df11bd)) (q (w 0x9f43e641df83be 0x182c11882b89a6f 0x68c6f985630b7e 0x37fe10781868463) (w 0x229444c8def1119 0x18a469b4e0182f2 0x380e00987d49a6f 0x1c2a702c11305ad))) (q (q (w 0x344428e4e078672 0x4c00e87ba9a23 0x382e27a851c9c13 0x383641980d510ad) (w 0x383e42080d510c9 0x2b6e56d8de31049 0x380e00e80191c05 0x38460c5859d0a99)) (q (w 0x217a709c0dd108d 0x2fc46a64e1581ba 0x62c2ce85529c2f 0x386e06e88649c33) (w 0xd3446f4e1d91ba 0x277430a868291bf 0x147270fc109069a 0x134630184d11806)))) (q (q (q (w 0x1e2a601c7c50bc9 0x7c2710c013003a 0x31445ee4e238316 0x17261a785c898a3) (w 0x30663178c1918a1 0x812712c19103d9 0x34f40ab4e27869e 0x27ba04ec107013a)) (q (w 0x28243434d3d8b4e 0x209a504c6150506 0x1922714c8c501b2 0x12c2494e2b8632) (w 0x31d60c78c748097 0x1912716c6070529 0x38be41f88250632 0xd6a405c0851015))) (q (q (w 0x353614a8d4d0412 0xaf419c855b0359 0x1c2a2adc48d0576 0x233a718c30d062a) (w 0x1912719c83301b2 0x140469d4e2d9c5a 0x2bb42e785cd1a7e 0x1a3431788210522)) (q (w 0x38de0b287fc9c6b 0xaaa71cc3910925 0x2bb271dc17b02ee 0x38ec6628a79069e) (w 0x32f61a78cbc9c7b 0x38fe41d80d911ad 0x2314720c0dd1095 0x391612e80729c87))))) (q (q (q (q (w 0x38e2723ccbd17b9 0x63c6bd4e3981fe 0x392e65e8a789c93 0x340a726c26d03dd) (w 0x13cc28e4e4f831e 0x252a265c4cb09da 0x9a41024e519a6a 0x16b45f04e5384c6)) (q (w 0x395e07d80269cab 0x35142e983e51511 0xd241a182049513 0x3966016813e8687) (w 0x1860d9809b00c1 0x4c00e8019003d 0x397610d86609cb7 0x197257dcafb104d))) (q (q (w 0x149c60c4e5f94f2 0x398627b881c9833 0x214040875b0fad 0x14b46b247d780f6) (w 0x1a3460c4e638a52 0x396414c4c199c76 0x16946b74e6588fa 0x378e06c8de29adf)) (q (w 0x5aa733c2891a39 0x396414d4e699a12 0x388600c8e209cb3 0x3472704c0191c11) (w 0x18644044e6b8502 0xc2c5414e6d9a3a 0x6dc7024a838a9a 0x39be18482049c0b)))) (q (q (q (w 0xca453c8343143d 0x39ce72981ee9ce3 0x1e166e986b10f09 0x1e1267ec07b19f9) (w 0x6b23c2c0db019e 0xdd46c141ad845e 0x43c08987d2845f 0x33406b86b09b07)) (q (w 0xabc5ce8a829ba7 0x39d62db866a9507 0x392273bc3431a81 0x180c4d04e7994f2) (w 0x8dc0f34e7b9106 0x6ec0f64e7d94f2 0x262a380089cff 0x1c1a740c15d1095))) (q (q (w 0x3a0e1c98b110c56 0x3a1669a8b771209 0x39ca743c0c90259 0x39b468e83cf050e) (w 0x83c14a4e738372 0x19ac2ed835a841f 0xc6432189f51402 0x11242a14e898c4a)) (q (w 0x8ac1ad4e8b8d32 0x3a362db85e48457 0x34406f86ab04a5 0x123a747c47d08ee) (w 0x34744464e9196fa 0xe3c7484e9382f6 0x26942cc8df49d23 0x3a5e03d87929d2b)))))) (q (q (q (q (q (w 0x6b654c81ad0cdd 0xdd411786b10011 0x13dc19187788013 0x2a3c46c4779979a) (w 0x4245274e99897e 0x44c087890c9d37 0x2246448856e9d3b 0x20f274fc7490781)) (q (w 0xd4a750c86101aa 0x3a9646d8ea38d2e 0x174a4eac9d50e09 0x1874343847107ca) (w 0x79c10a8a209d4f 0x43c00f4ea985a2 0xb5c1228b769d57 0x6e47368d1d133e))) (q (q (w 0x2b6c0648e989d5b 0x3abe0b188ce9d33 0x26ae4d588491d32 0x39f274cc3f50e0d) (w 0x282c4864e7d854a 0xa0408480e901ca 0x189418f84869417 0x29e40d88b70890f)) (q (w 0x22741408e9d1222 0x2dc622f848712f6 0xd0c5d68a1f1cdd 0x35ec0778189017a) (w 0x11cc5b88e711222 0x25ec505889d0502 0x2a3c22f8861090e 0x1fa462f4a0b9356)))) (q (q (q (w 0x1d94511850f145a 0x25ec27b8b2116d2 0x227422f830b14f2 0x6c40dc895f1c92) (w 0x3cc1a682d10336 0x25f44ee88610502 0x282e14089ab1416 0xf6167803d0685)) (q (w 0x151442f85af1705 0x153c2c782490bea 0x21642a9841303e2 0x354250fc45f090e) (w 0x249c65289770d36 0x25840b189550976 0x6e453c8a1f10c6 0xf4168819b0362))) (q (q (w 0x2ca40c68031007e 0x2a3c05d812301de 0xa044d582b108e6 0x3ba0c6c0f31416) (w 0x6c0088e3b0212 0x35920c6c473031a 0xf8c0b18a1f897e 0x39400f83e907ba)) (q (w 0x1a6c1a94b7181d2 0x36645a2856498bf 0x317c42f8b458b5e 0x215c25d8851071e) (w 0x121c40e885902ce 0x8bc23e4d5188be 0x1e844ef80f51af7 0x3e428b85190aca))))) (q (q (q (q (w 0xe3c5de8bc70b5e 0x12ec62f892712ee 0x243c4b0816312aa 0x354422f8863107e) (w 0x6dc5278b711cf2 0xb54199819b02f2 0x6347358b371756 0x63650582811356)) (q (w 0x3a40908ea90f35 0x48615280bb0502 0x2ec090803d01dd 0x1e6c0c48a20807b) (w 0xb4401e8b29166a 0x1e4a01ec0bb0502 0x1e6426084f7170e 0x11cc077801f0f9e))) (q (q (w 0x1a7c1c485f68243 0x12ec249862103e2 0x2e1c3b28929132a 0x25fc4b184f71642) (w 0x21620c4c45f10ca 0x2dc641a85f782ba 0x11cc2448d570989 0x28b42a28c5c978f)) (q (w 0x143c3b28ea71396 0x20740b388569397 0x2c844e58b6898bb 0x2b245b88c5d09ee) (w 0x7c43478215040a 0x11cc5e384bb0c42 0x218a4e5c45f0912 0x272c44d8bc782ba)))) (q (q (q (w 0x3a4018803f0312 0xac41528a790242 0x66c05d80f30502 0xf416781b90362) (w 0x282c0c689ab151e 0x222c090418988e6 0x2ca43cd836d06d6 0x11cc01e81b90312)) (q (w 0x2a3c05d80f30502 0xf64d58a0b031a 0x2ec006810d01dd 0x4409180ee8243) (w 0x2a3c05d8121007a 0x29e43b3403d88e6 0xf4c26241218552 0x23946ab855303e2))) (q (q (w 0x626244847301ca 0x5e41b683670aa1 0x62444782d5036e 0xbdc10282150446) (w 0xb540bc8121054a 0x39241408b371756 0xf6505818d007a 0x39cc0c4c05503dd)) (q (w 0x2ddc213820504d2 0xb5c4cf8809048a 0x63616a82870c32 0xb3e301854515bd) (w 0x3a9446747678ac6 0x223e22f8163090e 0x3aba44dc15d1049 0x212444788dd1aae)))))))))) (q (q (q (q (q (w 0xf601e88d91356 0x23421d5c3ab07a9 0x223e5888669196e 0x2362472c18b1671) (w 0xf601e82e305b6 0x26ae08181071219 0x7c24e5c5c50ad9 0x32646544a0b84c6)) (q (w 0x21840ae883c951f 0x1fbc53c8a1295bf 0x14242928521012e 0x2274661869908b2) (w 0xbc22980908a13 0x9840da80ad014a 0xbe53c8329012e 0x3a2a048c5250fdd))) (q (q (w 0x2bcc48640ad8a4a 0x4b407280e9054a 0x28609c80a0854b 0x243405081710fdd) (w 0x98c152808100f6 0x25ec34c889d14f2 0x18c42cf87ee8143 0x2b4050865d0cc2)) (q (w 0x25ec284897b0d32 0x3a404e890c8143 0x574430409d81ca 0x1454658898a82e3) (w 0x1f5c13081e6854b 0x9a130c18f1032 0x1c9c4ef86d91546 0x13dc43043298e42)))) (q (q (q (w 0x167e28b87848a13 0xcbc040821503e1 0xaac67e8283121a 0x39fa3ebc75b031e) (w 0x2e1c486895f00f6 0x26fc3eb80c901d2 0x15323ebc75b031e 0x2e74141832f0446)) (q (w 0x18f43eb432f8556 0x19242c78b988faf 0x2184511831f0fd2 0x117c3eb8cc5171e) (w 0x1f5e4a9850915be 0x33f409680811219 0x8bc1f983bc9427 0x189c441841b09a2))) (q (q (w 0xe3c32286490c06 0x257c1c7848f063e 0x28b459787e91cfe 0x13dc243807b132a) (w 0x24343b2876b1446 0x3240748b8f10c2 0x20f44df875b1426 0x3cc07d80fd01fe)) (q (w 0x20a422f89530fae 0x2182268c18f11e2 0xf426887d782c6 0x10641c58ca089a3) (w 0x66c652895e95e7 0x29e440c8261005e 0x2040b089bf113a 0x1d6c4308a131356))))) (w 0x356c017c975055e 0x13840c782ab0c2a 0x4c3 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3456759799952514301659015063176339587286056964),(3,2941237),(4,38091802664553436955885051710210602767118512570374),(5,1769950938648330244),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(19,56831393532348856878730946588411346964),(23,189339732045070177937483734871677681052766192748109846),(30,55314591724304939516338228),(35,846840451219166216171825692679),(37,12617964804666367746055),(42,963883583378350217),(48,7305698876042572267655),(54,900803498021822473),(67,1121523314164293729),(72,1117016417613070540),(78,74961592152374266240901269),(80,41210956487186387500307182042135838844),(85,7674764365755724210318),(86,1139543211977179343),(89,1992356458997481521156),(90,2576175541549289389421073097367607),(91,1270064574820999191),(92,126033542186047456325828627),(97,100067639189659),(99,7748447747163028619411),(105,116551789518869),(133,12544348973408069525524),(144,57732997103667068974416020),(152,257519336601526065335468851208),(159,6896229739833882389283882276012036),(160,1441185968840482837),(182,1391662868097286164),(183,954875284611965093),(184,2031641),(185,27112816739),(186,26643054691),(194,1315075283132653572),(195,1315079681447600132),(196,529900603873446858035872211110),(198,5152304032309994708823042866561174),(204,810742502202318980),(207,2150190453584585897409895756611588),(213,262460819745340580137078677510),(214,520002970203373528736757681221962320642054),(215,6004321182859828938078344638955526),(225,819750800968704134),(226,1035927981531660455),(227,1035923583082487942),(228,1035927981531652230),(239,626473526762809309505936179350),(241,833265998501306502),(242,1121523314164293758),(250,1769972931565568044),(254,1387199398966370324),(256,106390158108042179981795401),(257,15384967400829514850329),(258,102266259734690),(263,11363685274753373192237),(267,16912982196),(270,98967322140813),(276,10330361342607443001351),(277,115464222261428487344062511),(279,2150158272886700121074969509773318),(280,498232874412924257371370953789574434185257),(281,124825649438156246720233486),(289,1724945734069534770),(294,14610330271413866733609),(297,119688268305299409180672066),(304,23112760238984226335647595269610181677152165601302),(326,837769598330101906),(328,1148557009174143198),(335,140754199847065),(338,4685909891720541560854),(345,9408924968812025708689),(352,2109625640725028670359478737354774),(359,6051095060562154528788),(377,1720444882952626235),(378,126035017979635242799349786),(386,140200014946457),(387,124258908332187),(392,1400667318371532822),(393,14020088505352482938909),(404,770030744179842629739735072788),(406,17046683673),(407,9298010294646404841620),(408,124258572869796),(416,1535760461839237140),(417,105015642783906),(418,1121500773102272665),(424,9371945888628964769934),(425,140754199961769),(430,80273342496835),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(443,168797668211071234015058216751266124759044),(444,1459212463857246212),(451,954875284611965060),(454,13208377720165357969481),(460,2150187984958800258232302042628102),(461,1071983720075485385),(467,1035945575865450695),(468,963883583378350214),(469,569517103277397695814928760966),(485,1062960026334036105),(486,1121519466946756632),(492,15053020595190753755202),(494,923326993851793540),(496,38388006967746290856157237),(497,932334193106534532),(499,169878707732528),(500,986377388634980484),(501,1396207702229049397),(502,119860593524899),(514,1148557009912176828),(519,13577312604388730724423),(520,13577312602189103489072),(521,140754199961781),(523,8276168942867201469388755357417534),(524,15237582624165011775561),(526,1153060609605738557),(527,12654961887705280823366),(537,99135754568063921825587268),(547,2271892347914856037619194541916176),(551,29319919527919615061131334),(558,111527465611576750140743753),(568,981902380739747986),(572,28413151353713249686683668),(579,4686035991410394767380),(589,15168282788),(597,1144051209650290712),(603,5637734424),(613,311998672742916423160309596226),(615,1531276106215890964),(616,41209800280884839916725859927374602292),(617,5192923331761277002917761473871892),(621,76775054650753708889129102),(623,9408852908469007302810),(632,954831846989602900),(643,138553499295956),(644,136347831214165),(646,7674764365755925758097),(654,311992929976338370547801489474),(661,1711436585126027349),(675,27381252195),(685,51513548110229806642901560589598130182),(686,911158025053409146512668680231),(691,4612235505416387600413),(707,38388006882169101574660118),(708,4686035996358532849689),(709,314473646385417427664969064521),(710,127243501266566929411924041),(714,1639371844329504812),(715,37480722203628425615786028),(719,31058326034897303628105754708024058103153859665926),(725,1135039063399170220),(734,13503521126143398363182),(735,13503584177088541343790),(740,1153061708514443439),(745,1080995317645164718),(746,1144046262788145326),(763,15435874329),(775,1153060606586691772),(797,1144052860663316666),(805,1400652473018236948),(831,1153061709118447799),(834,1153061708514320574),(837,140204713058524),(849,15237433991081509568537),(850,1751936540138848260),(851,124824616366432827151122451),(852,16711753825),(853,1787965337157812228),(854,1823994134176776196),(855,3318039),(856,1842008532686258180),(857,77682782190773638266167432),(858,15385147558008749203476),(859,1896066026362781716),(860,562996686222671901),(861,11843318661460032880688),(862,4686035998007800537158),(865,3252489),(866,1643872141999194156),(867,14352044320389790793794),(869,3252501),(870,19949268380100378662846468),(871,14056927951404959334448),(872,257522661627167870579594543126),(876,3514649),(877,3547417),(878,3186971),(879,3219739),(880,255041945254959775914255392788),(881,3350811),(884,3350817),(886,3219749),(887,6789226074625289691271),(890,3252519),(891,252559716987521837668862312452),(894,3449129),(895,3481897),(896,7859137233649826865285),(897,3547433),(898,12618036865013211799574),(899,2515281263158786803703400460992540),(900,1783483730447679532),(901,1819512527466643500),(902,1842030525603495980),(903,14942340130748496445506),(906,13023973326523772584006),(907,4612100396326377136148),(910,3547445),(911,1153054011731583152),(913,3137847),(916,3547447),(917,995412079304810661),(918,314470019275912684102266372134),(923,3547457),(924,999900284628361366),(925,1265559329550417942),(926,262473212563341868572330221634),(927,33853944681730844303654916),(929,9335070436322008604836),(933,3023177),(934,1481734860644696132),(935,12138426031493557567526),(937,8707881137816957681861),(938,26374619235),(939,13245230645675735433224),(940,138554573168781),(941,99517144965267),(942,1878068121400131634),(943,1896082519909613618),(944,210015244632123),(947,59486279436066429879493599463907573780),(948,15033171993),(950,12950091770787864870978),(952,936845489248256009),(954,139654687866976),(956,37783433354946641343717405),(958,1945622115810689074),(959,3252585),(960,3318109),(962,462801633109047799366691617327194348625926),(963,80273342496875),(964,3791296842547661555304992802129661419673665540),(965,756685010740740136),(968,3514721),(969,900800198816596040),(970,960756323050508946464439754796),(971,954843394345042004),(972,1134987379439861884),(973,1143994578694602878),(974,1080944183911415920),(975,4169450589554852831249),(977,3449191),(978,3481959),(982,963850593599782998),(989,819735405523927094),(994,3481969),(995,127008760193063),(998,1860053722890649650),(999,1035908187637710950),(1000,684627416702812184),(1001,1008886589873487968),(1002,810728206269186100),(1003,2031713),(1004,8523251547150365327510),(1005,309519165997544756919897989124),(1006,51177427936563469212387987540404125700),(1008,1017928977191755954),(1009,51177427936563469212387987541813526534),(1014,3137905),(1015,136354073264332),(1023,76171182090791700789493896),(1024,1116993323170717828),(1026,89464347903039054343880729),(1028,1040455772025577641),(1029,7379458821942680289296),(1037,16912449633),(1039,1148555906038276244),(1044,67),(1045,1544768760739938326),(1052,210560637960240),(1057,824251651682672703),(1063,38388006967746290587762736),(1070,886458763716739087169086742566),(1075,31060567259791251540050830394205915729809016954901),(1077,123314344747336099095494722),(1079,981897982156251301),(1081,1076477972109123718),(1082,77380587593326034649776297),(1083,9298244481827028148372),(1084,1153054011731747021),(1085,37782326446705681365180436),(1087,886458763938104537795170590758),(1089,108202919607636519910301769),(1091,10330568524683177787400),(1093,1148557008368713906),(1095,7748497017140850126479068299509812),(1096,8523413693230765883526),(1098,1148541615004549255),(1099,37726427264749282499526175994953913115166671781892),(1101,98966247473181),(1103,6789226070776663449735),(1105,1396163716931960851),(1110,15385147574503101579341),(1117,129757540286501),(1120,932354537024569486),(1123,828761848581095571),(1125,10957834394281592782856),(1130,1396149973305188390),(1135,77075810226505036154028182),(1137,257513593650417505646485487624),(1138,139103388934313),(1142,1531292598890307652),(1148,8486403092793753395252),(1149,8855473082259450224692),(1150,6789217068525546537093),(1152,12080619581),(1153,38386863152510234679238678),(1154,130857387352233),(1156,1148550411634270377),(1158,136349240836228),(1160,846777897163571333),(1162,262468981064678267941168398340),(1168,3991977687542609296293890848450006720660520964),(1176,99135754491495030840434713),(1184,108211478896886720403791879),(1191,17613609726801645310645872814238875652),(1197,1441214007326769193),(1203,15089828501747556081668),(1205,10330568516986596392967),(1206,14362091606),(1207,1441220607819104301),(1209,103374594950219900188172295),(1216,12618036868861838114889),(1217,12618036870511105556559),(1218,16643498037),(1219,855785096552554646),(1220,1720444885033271358),(1221,1540282755446382614),(1222,114860497212369227316109380),(1223,115465033918152339079282710),(1224,11363577188362718978073),(1225,11363577188362450542617),(1226,3383639),(1227,2810185),(1228,3383607),(1229,3416445),(1230,3456788386828252150479121184780894575161032708),(1231,130857387319462),(1232,14093884496544566927422),(1233,1153061708313116883),(1234,1153060609606951132),(1235,1153060609002799323),(1236,2810137),(1237,136349710737540),(1238,500916249433730844350698202408922258997276),(1239,1148557009912430812),(1240,1531274456680013844),(1241,13577871053491706593328),(1242,3383679),(1243,3137917),(1244,954847243776589908),(1245,309521886228302930912586989648),(1246,136899466100808),(1247,136354542592072),(1248,10268442696),(1249,1121506818335178776),(1250,6443040792),(1251,2810197),(1252,3121473),(1253,1085494518957334694),(1254,1148557008301686972),(1255,37782510954693660796125206),(1256,101716973527080),(1257,3449141),(1258,13245226163519336554518),(1259,2548021),(1260,1148519072331514006),(1261,1148518520629411982),(1262,1148519072331612310),(1263,3416405),(1264,2892117),(1265,139104396001476),(1266,12101532538946816909380),(1267,3449173),(1268,555401969838358686657089450962574560043074),(1269,1927609368179343420),(1270,101715093651496),(1271,1153061709319864508),(1272,1720444884831944759),(1273,3137857),(1274,14020088513050473570349),(1275,689132662241525788),(1276,110512999440436),(1277,98966314745908),(1278,11363577185613537116185),(1279,4685734325956410308188818986123288),(1280,1819524075560099884),(1281,1116976830227316788),(1282,1153060609002799292),(1283,262470492037476332793191841836),(1284,631422266007385873780386922658),(1285,8892159402078050222216),(1286,124259109470341),(1287,3416373),(1288,101716168220726),(1289,74960189979118593679458450),(1290,2793781),(1291,1535756613347213332),(1292,25692699239112873404039188),(1293,25692699239113973116993556),(1294,99135754491495030840434705),(1295,9187460446689512595552),(1296,1148522920622260386),(1297,3514709),(1298,1391659019605147668),(1299,140204713124024),(1300,140754199945385),(1301,101166412488840),(1302,3383655),(1303,9335052421375286984858),(1304,1531270607113969684),(1305,9445818463005818855593),(1306,9445872508950126370985),(1307,101166009729078),(1308,9371635123209427206198),(1309,3121461),(1310,108203546837467972772610086),(1311,15167946861),(1312,38388006873147058443141158),(1313,8855455092055700259016),(1314,1121498015665127448),(1315,10201341976),(1316,1396185707164614694),(1317,11400556238304780255240),(1318,14227873876),(1319,6789226077373598974100),(1320,124259109773476),(1321,83566977785880),(1322,1017933926738911410),(1323,4686035991410395086877),(1324,83572548182040),(1325,1387154318989631508),(1326,67102209108169743096004750),(1327,2271904730338006202848682145497134),(1328,15839543333),(1329,3449175),(1330,3137879),(1331,1724930340168548422),(1332,3449161),(1333,1153061709319880926),(1334,38387896201690914952200230),(1335,163423802254450952530827460612),(1336,99136086640987943144554504),(1337,421967749342159458715783104809592705564676),(1338,1135039062660972740),(1339,76171182140342292813521032),(1340,1139514621721690274),(1341,732948758678933967724783665156),(1342,15033630816),(1343,626453277144609765429198618758),(1344,828746454143238153),(1345,114854742080450599152754810),(1346,1148548761762906291),(1347,1878069772278267964),(1348,4868370109736605151514842136494226),(1349,9298240001319292731525),(1350,1387141674270367780),(1351,2109625644049759195788039638269977),(1352,12618144956902162448454),(1353,2793801),(1354,1126024165952250003),(1355,139103389196452),(1356,1396149973036736550),(1357,89464679944432381115809817),(1358,83571272818712),(1359,1126024165750956215),(1360,3121495),(1361,3514711),(1362,828761849185075333),(1363,1400671166997872710),(1364,262470492037476336092465086468),(1365,824258249557745797),(1366,108205022536460922799185993),(1367,1396185707164639270),(1368,12544222866021097578525),(1369,7748766872050519959116362566647870),(1370,1711437685778513980),(1371,11363757346091440709657),(1372,37783433354950489835978772),(1373,1540282755446382662),(1374,1245281),(1375,77380144857956366622785709),(1376,1153054011731607725),(1377,8264704347757563273269),(1378,124825649627337670324174870),(1379,15384967400829514850324),(1380,1148555905367113890),(1381,76775054650753708889063447),(1382,28412966863738020437475350),(1383,12544348967910376710164),(1384,1711436586065731629),(1385,3514697),(1386,257515709381291302889053274120),(1387,9482775003198496850098),(1388,7748821399743546596138860742688828),(1389,98966247743509),(1390,3121493),(1391,2031768),(1392,114860497212360430753120276),(1393,15839297573),(1394,13154230309),(1395,12581251468754743345222),(1396,38386973855493776128655380),(1397,12544348967910376710169),(1398,1153061709319749822),(1399,38388006841633956014825492),(1400,1544788004811014224),(1401,314470925970205327583498280968),(1402,1062957276078612647),(1403,277331515939624790701357154348),(1404,10921224649951651635236),(1405,819738700769837077),(1406,1531305793096949828),(1407,846777897297813668),(1408,1950092727203282982),(1409,16912982191),(1410,1040433780048076967),(1411,99136086609449551411879944),(1412,99136086609449551411879961),(1413,936845491261546632),(1414,1711498158918287452),(1415,846777897297813677),(1416,14093884496544566927454),(1417,1121496924677243028),(1418,563000536660877337),(1419,563003285439946777),(1420,1008890439305035872),(1421,99135754459968184181399577),(1422,14610298737421724516418),(1423,15385147558010427047996),(1424,12544348966810663755796),(1425,314470926191642825358326612016),(1426,15827774833589406449732),(1427,900766659550322709),(1428,1121499673590669445),(1429,828761849185280148),(1430,11363577184513824161817),(1431,3481929),(1432,1481731012152557588),(1433,1878051627853185044),(1434,1121499673590669476),(1436,139103388934308),(1437,1531332180906229780),(1438,12544803873803939233812),(1439,1720444882952634419),(1440,2793753),(1441,12544222866021097775172),(1442,314474553079782138635239276582),(1443,1134975282328608853),(1444,1878051627853299732),(1445,138548666663009),(1446,2810165),(1447,26297162157928486757777430),(1448,136905372737720),(1449,4686035998005652791334),(1450,140203706245310),(1451,117268461013918425913802756),(1452,1157564209166270492),(1453,15503769766),(1454,1153061709319880894),(1455,12618144956902162473030),(1456,945879281988109298831693619220),(1457,1121513419029667974),(1458,1148557009912447198),(1459,16711868513),(1460,3468402264857574031380),(1461,38388006841633956014825497),(1462,12080390196),(1463,1153061709118447806),(1464,15436284006),(1465,272378244514514778272773226518),(1466,896317493198864519),(1467,1144046262788087982),(1468,314470321470415540720478142508),(1469,945894393560867997995703517246),(1470,12654934849062871531528),(1471,130857387352239),(1472,1072180899449401205105204060198),(1473,279807698323500495343442067494),(1474,15200626083974682902576),(1475,31133234447846165530722324),(1476,15385147574503235821645),(1477,124257968619629),(1478,1153060609606951100),(1479,12544902944752088555602),(1480,127008760733831),(1481,104463672131679),(1482,1153061708313157822),(1483,1022420481855627428),(1485,99136086640974748669059080),(1486,1022418282630906004),(1487,8523224525002509566087),(1488,2109625640725028683870277619466262),(1489,108202919607636519171989542),(1490,936845489248206983),(1491,1076461478293684399),(1492,77380661434325732129390767),(1493,828762948898250902),(1494,626473526762809314453939830934),(1495,257517220870620737397615394824),(1496,63477898356985088577031112086896042078),(1497,462799306899207946952516221462738133770261),(1498,1139540462862303355),(1499,1080961229026295973),(1500,8855121781692070961176),(1501,99135754595085519187116040),(1502,314470925933311840535187865622),(1503,38388006850642804537008148),(1504,38388006850642804537008153),(1505,116558434312327),(1506,1400689311288770615),(1507,16912449561),(1508,8855337958878606925848),(1509,132506319429833),(1510,12544348966810663952413),(1511,15973802182),(1512,1720444885033402430),(1513,138551887462461),(1514,93701196901639459355156502),(1515,123314603042287727034376258),(1516,1657386792460812336),(1517,138004548583588),(1518,9445881505701738938530),(1519,13577312602188096593959),(1520,61147003104704681136571173945312116802),(1521,1396163717401862163),(1522,1396161518378606614),(1523,1080995314088083621),(1524,1153060607593251003),(1525,999903580948406407),(1526,108313439215748),(1527,108202698242201285109932073),(1528,15385147558008279416877),(1529,13577871053491706593360),(1530,208915598762076),(1531,208915598639163),(1532,1711436584052023325),(1533,1153061709319749815),(1534,1139542110049312935),(1535,89464347903039054343864345),(1536,126035202730823649019469874),(1537,15680241429891399876656),(1538,9445881516150924902576),(1539,8892344050210917433480),(1540,77380587498732848476881044),(1541,210015244607582),(1542,1071983720075550921),(1543,108312969494662),(1544,10920940888539839766533),(1545,945862056898437423727169757278),(1546,13208620918393929523270),(1547,9445881522748665897167),(1548,77078356138425124524564628),(1549,15053047628335000698926),(1550,1819512527466668073),(1551,1085494518957400239),(1552,981902380337037398),(1553,1148548762098712766),(1554,8782753830911025701930268279209992),(1555,3456759799952514314039322334880308443763326980),(1556,846777347407683732),(1557,89464348038150891455676424),(1558,1139548711078707404),(1559,4685743240939995267094),(1560,15348159500319019548710),(1561,1153060609002537147),(1562,12101951378659562012680),(1563,1720444884026613847),(1564,9408961006405741690977),(1565,2941239),(1566,1878047779361161236),(1567,1535794549719973938),(1568,1720506457818644542),(1569,1148557009912430780),(1570,1148557009912316094),(1571,1080983771162443888),(1572,252563344724350999821138575364),(1573,8523413684433464918150),(1574,77380661420845722727334094),(1575,1720444885033402462),(1576,77380661420846271945867426),(1577,1126024166489415858),(1578,1144046262788169902),(1579,12544348966810663755801),(1580,1396172513025081391),(1581,11437445226701466550279),(1583,1121528813467394217),(1584,1121527164602957950),(1585,1148554810150936802),(1586,1711436586065690677),(1587,828762947890700311),(1588,314470925933343368481962795070),(1589,13154680941),(1590,1153054009718317232),(1591,1724948484660625468),(1592,131404995559591),(1593,14093884491596093440062),(1594,882806694182461588),(1595,4605276765716465124106420426129301742576713772),(1596,13614192579538177277990),(1597,132506319233197),(1598,15503769711),(1599,1121527164602957921),(1600,1121496924476006553),(1601,15839584420),(1602,140204444623032),(1603,15839584452),(1604,15503753325),(1605,15385624957713340080188),(1606,127006882062471),(1607,139104932995256),(1608,69520245219352135872135336),(1609,855785096552300583),(1610,136905171460193),(1611,272378244514564324466885181462),(1613,14130714927699797540944),(1614,633902377326298265033976938658),(1615,9445881505702812721327),(1617,8191210153823593218183),(1618,314470925933311842184455307286),(1619,2576128491667288936085707345477676),(1620,12617964804669589348377),(1621,137454457340082),(1622,1387141674270367764),(1623,139104396042404),(1625,13208422760010325221414),(1626,36875853429412795251048468),(1627,136904700715105),(1628,950360688592978068),(1629,25692699239116721896177684),(1630,1153061707238989974),(1631,186922681524277),(1632,9445818456959444811921),(1634,846776247090618516),(1635,9445881521099398504670),(1636,9445881514501254799550),(1637,9445881516150522241214),(1638,1387155418031472669),(1639,1067452079008948356),(1640,1153061708313141438),(1641,1148557009912340655),(1642,6789163011584847675537),(1643,12654849277920501211156),(1644,75566387103578757971460242),(1645,1720444885033271351),(1646,138551150084251),(1647,15385134050509878386741),(1648,139104396001444),(1649,8338883196601329025156),(1650,9335070431374474510468),(1651,8744680027829260558468),(1652,2109586025132282222282367259844616),(1653,1396185707164614678),(1654,1396185707164639254),(1655,140754199945369),(1656,1148555910400819431),(1657,1062973769558466741),(1658,1616862088905768998),(1659,38387195238940657773371433),(1660,14093884498192760496183),(1661,945894393560867997995703713830),(1663,1153061707440685264),(1664,140204712927415),(1665,15503753380),(1666,1544767661094092820),(1667,11437553330685045284889),(1668,13577312605488242302993),(1669,1135039063399170237),(1670,13577312605488242360361),(1671,1153060609606779053),(1672,17614218290707897049534109230584750124),(1673,10921224649951651635208),(1674,1017921280006226052),(1675,950367285595668612),(1676,8523224525001905701000),(1677,1148518522240155798),(1678,8523224525002509721750),(1679,15089819494550180372486),(1680,8486263457566811160592),(1681,1139547611097129129),(1682,981901280825409620),(1683,8781690611767021191318),(1684,1144046262788145329),(1685,846779546632364201),(1686,2150158272886700134584118252052486),(1687,1062973768954380456),(1688,8707881120222623891621),(1689,9335174030110164943016),(1690,127006882062505),(1691,15237573608719084118071),(1692,15385147560759206117436),(1693,981897982155882520),(1694,1153061709319471277),(1695,77380587633858430155210914),(1696,855784545857093785),(1697,6789217068525815013509),(1698,131957436235919),(1699,6937391252185562132846348513902598),(1700,1067469673342738564),(1701,139103388999853),(1702,53175366976981385380365088319374245894),(1703,1067469673342738569),(1705,75264413921088933163139126),(1706,68310360011387797246804053),(1707,140204444491960),(1708,1148554810352263394),(1709,1139548160853287132),(1710,14093884498193632993367),(1711,14093884489945752133694),(1712,2576145827361938038853907807453232),(1713,111225344864159682557190192),(1714,1008926177124515936),(1715,262470492037476332790507159556),(1716,1022632168259496368033604354070),(1717,1153060609002700976),(1718,828759099802173573),(1719,1153060607593390259),(1720,562997787881807901),(1721,824258249356419222),(1722,129755526832261),(1723,245138425051357206955090681877),(1724,12685050031),(1725,462801633109047799366691617327193744621574),(1726,119687567288493311217205314),(1727,75262642858011976906588310),(1728,77078245444448234050519202),(1729,1008906931979452512),(1730,119989097627488584571437060),(1731,11437373172956055117849),(1732,954875284611965065),(1733,8707881132868618485957),(1734,119989023840511190087385094),(1735,130857387704359),(1736,130857387704455),(1737,8296352310013454361379438493581316),(1738,314474552489432276285918879799),(1739,11437445230550093045801),(1740,14093884498193834369086),(1741,10330559516384411435016),(1742,1950072384023330824),(1743,25691666153874806527926278),(1744,20771479616327491572077834781940203566),(1745,108202919607636519171989555),(1746,1000371008844328908165869068332),(1747,13245226167367962869833),(1748,99135754595085519656919108),(1749,115465033918169381509677135),(1750,1148550411231920273),(1751,77380587516765934992490550),(1752,10920981455571303841800),(1753,8191336262859966857351),(1754,8191336257911895941255),(1755,1720444884832075831),(1756,1010196854899861889354893475906),(1757,13577312604388730732561),(1758,1121520016099434630),(1759,756651469326983189),(1760,115457101710114251841454119),(1761,8458775002182810373307018299220034),(1762,1720444882952626227),(1763,1153061709319823535),(1764,9335065921172810563638),(1765,4685791270896170439204197865914464),(1766,14905446623357811671084),(1767,2150158273491421285300415744196626),(1768,1040455772025577607),(1769,15089819494548301324294),(1770,10920940892388331790341),(1771,227056332455986),(1772,59489240672820323180530519413730222121),(1773,1387137825308483604),(1774,89464532510089730620424200),(1775,1992356458997280194564),(1776,37726427255218218923819748748294928732881879736326),(1777,83568588398613),(1778,3456788386828252150479121295447848218536230916),(1779,1008859098793811989),(1780,3763581683684949934084),(1781,7305658333200229924999),(1782,140203907670214),(1783,140203907670182),(1784,99135754523020228232028167),(1785,108202919607636518030991401),(1786,16846258372),(1787,12214607926),(1788,9408979015306290380975),(1789,9335119953376042066052),(1790,13577312604388730732585),(1791,1315111018065862660),(1792,89618654298214),(1793,981897982156111924),(1794,855785096552456327),(1795,14905446627756328017964),(1796,981897982156128310),(1797,20937491106743615037808528242502025245),(1798,1008889885857849365),(1799,1143997876692230165),(1800,132506319167657),(1801,756651470199521301),(1802,1080925488924762133),(1803,567642165837492077691192826380495274262534),(1804,132504305901737),(1805,1143983580289343509),(1806,1144013269855019029),(1807,9445881505702410117273),(1808,981897982156013608),(1809,828759100070633608),(1810,828755251309904005),(1811,1148522920823586978),(1812,6715425574331791884309),(1813,1711436585126035509),(1814,114859316620739711664037924),(1815,114857250833134425209536536),(1816,1819512527668027438),(1817,8264952076524132671509),(1818,631425893117043759524246388760),(1819,9663905817),(1820,12617964804669790674951),(1821,101167217795220),(1822,5192928284427612446226565804794004),(1823,8855247886883912065045),(1824,819701865049923605),(1825,819754093932625941),(1826,653666494705045974824297480196),(1827,9445881505701604638870),(1829,633902378470167537688545345686),(1830,8892159398779313856648),(1831,127006747828393),(1832,8265033158364754657376),(1833,1085469776657326242),(1834,61149335609044688637313004898871771202),(1835,56831393532348856878730946590424637460),(1836,3791545925750963321334511633167865868978372614),(1837,119860593524764),(1838,9445872506202152607909),(1839,77380587633858429484122274),(1840,684615869078872088),(1841,1148541065248735328),(1842,462835196014521889811231013078949565710342),(1843,8523224525001905586323),(1844,7464639821762656251287563359453208),(1846,8523287575947384266902),(1847,619027450555899340452879679642),(1850,14093884496544566591535),(1851,6752283043033477562521),(1853,63477898215838766420811390550945636414),(1854,42040709774929214065692443350488227976),(1855,8523224517304988532871),(1856,12214255641),(1857,285857938287773657948969905083253330908931347651772444),(1858,9372026980360896495785),(1859,828746454143139861),(1860,8195039380925048233427537897537589),(1862,111225861386506744799559727),(1863,56494725384528362084999568864028565510),(1864,257522661479593917990119702536),(1865,6789226070776596316262),(1866,1153060609002799300),(1867,60452526669359389095264328),(1868,2515281263158786803703399991230492),(1869,6789226077373598998676),(1871,15348159483824466067464),(1872,136349643087893),(1873,1139547610023387305),(1877,824241753930367004),(1878,76775645023117014453264534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599273,get4 s2599273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d43d287f716f5 0xe3c05087771546 0x257c4df89ab0e0a 0x3a4486807b1cfe) (w 0x63c22f84e104c2 0x28619d875b12f6 0x63c5ce8ce1005d 0x26fc382895e805f)) (q (w 0x1d9403d89951cfe 0x324074847b121a 0x63c22f80a1005e 0x35ba017c75b12f6) (w 0x148c28f87ef0a02 0x1a340c782ab1c7a 0x79c73e8c9e8143 0x29e42d281b3112a))) (q (q (w 0x18bc0c789cd0cb2 0x2e1c4e042618d1a 0x39fc4af826109c2 0x324074890d00f6) (w 0x23c4017897d0142 0x14c44bd818f113a 0x1532017cadf0eb6 0x1f5c4a940a18caa)) (q (w 0xe9a017c02f04c3 0x26c0308e7d1182 0x55a030ca790366 0x6cc04d81e7046e) (w 0x19742d3853b040a 0x2743f746558cbe 0x195427e85010a72 0x18469582a70c2a)))) (q (q (q (w 0x3a4486807b1cfe 0x1d6c44e84bd1426 0x2ce41024061831e 0x1840b18952813b) (w 0x186430848901e6 0x20f232ac3ff070d 0x25ec01780fb00c2 0xbe01e88f109a2)) (q (w 0x29e46958b970139 0x1860f681f1046a 0x8ba04ec18f0116 0x40c3dd44d181fa) (w 0x23062768d94912b 0x260c1ec89410d61 0x20403d8798937f 0x63c1978cc4966f))) (q (q (w 0x66c1c78766865f 0x28b473f81ed11d2 0x2c843dd876500f6 0x13dc19780c901d2) (w 0x2384425818f0eb6 0x35242a6476788be 0x317624388569733 0x3174460848710a1)) (q (w 0x15142b14c5d88be 0x252c0cd86b3071e 0x39fc0f68621145a 0x1f4c590807b0eca) (w 0x326622f891b10ae 0x39fc0f68aad12c5 0x29a556c79b00f6 0x154c1c38bed07f6))))) (q (q (q (q (w 0x85432482730b1e 0xdb40d980570616 0x1acc0f881ed172e 0x39464286210252) (w 0x2ab4494427381d2 0x28b43f482cf04e6 0x13b423d87651446 0x3a425f8c5d1932)) (q (w 0x11cc19780c901ca 0xf4017876708be 0x15143594273831e 0x1d9451686210ac6) (w 0x12fc4aa84ef08f6 0x1e6473f8961071e 0x218c19780c901d2 0x1d6c59b81ed0336))) (q (q (w 0x117c1398927031e 0x9ce01784c1005e 0x1c141de851109a1 0x38e41c789811306) (w 0x1cdc3e5432f88be 0x19ac2d6856c89a3 0x27864f082008ecf 0x802556c3970d61)) (q (w 0x2e7405047158e2a 0x28ac03040a1855e 0x2a5c1c34061831e 0x1ec1b68ce4966f) (w 0x63c3ad80610102 0x18262ec27308e6 0x9ce1398c5d0116 0x1f9262ec0811d2d)))) (q (q (q (w 0x144624475f8ebe 0x1c1453289a080a3 0x327e6ce877a9933 0x18843598d4f0a99) (w 0x32860c785491c9e 0x88c2008b510b55 0x2e74157854f0a9a 0xfc6a44cb1831e)) (q (w 0x3662661c54f0a9a 0x220c19d87a50fea 0x210441a883b0b5e 0x2162662c827107e) (w 0x117c4b0896315de 0x2bbc4254ce58192 0x32422f88f311ea 0x7b4031811e95df))) (q (q (w 0x1e942b1819b19fb 0x32a43bd87770db6 0x33941c78aef01f6 0x3240c7845f198a) (w 0x66c12481e895df 0x3ec19482bf109e 0x20b449389290676 0x2bbc48e892311c2)) (q (w 0x15145cb8b510616 0x355c65880c91986 0x11cc650818f1052 0x11cc51484c50d2e) (w 0x9cc017803d0912 0xe5c0d482c095df 0x27fe11d89fe9943 0x2a0a658c6891451)))))) (q (q (q (q (q (w 0x277c4cd847b0192 0x189428a89890fe2 0x2a0e276845f0676 0x2e741e9c3d30d65) (w 0x1ace514818f18ea 0x33162a483d31c9d 0x33962d981a70ac1 0x20fa695c5911b41)) (q (w 0x189c6954d49953a 0x35244c186490c8a 0x1fa4662883519ca 0x288c4ca8a2d1a6e) (w 0x324167847b0eca 0x3214514883b0d66 0x20cc2768a831082 0x20a422f8827107e))) (q (q (w 0x1da2167c4bb031e 0x12ec16786b382ce 0xbc5778273007a 0x1fec0b0881c859f) (w 0x22425d86b31507 0xbc57782cf00c2 0x2e44448402f84e6 0x178c1278d2a84e7)) (q (w 0x144464a85ad1ac6 0xcbc29b8bf711a2 0x1f143c787e90866 0x277c5118995165e) (w 0x117c23b87650ed6 0xb3e22084ed11b2 0x5a4070800500e5 0x1b0c36583c302c6)))) (q (q (q (w 0x2e1c3bb8d7d165e 0x13b422f8705139e 0x1aac6be844e800b 0x23e400280fd01fe) (w 0x1627688c911a2 0x1f044cd89010c91 0x321c2d6858f0bc6 0xdc41ba8005192a)) (q (w 0x235c22082cf06de 0x13b446088dd190a 0x72c41284bf119e 0x236c01e88c51052) (w 0x1601788d91192 0xbc070c15d1091 0x6d42ea856a859f 0x12227c8910752))) (q (q (w 0xbc4fc4005859e 0x12ec46c42cf800a 0x233a002c02f000a 0x209400286c382ce) (w 0x1882002c02f059e 0x236400282cf8d2e 0x1d1c21946cb805e 0x323c46b48db8832)) (q (w 0x138c72a8c949203 0xef410088f909d6 0x265459787c50f1a 0x236c22088d90eee) (w 0x10bc1a848db9192 0x6d42ea83518856 0x23e40798b5b192a 0x175c5af898b0712))))) (q (q (q (q (w 0x237428a88d91202 0x234447d888293f3 0x321c2d68bf291f7 0x223c30188fb192a) (w 0x1e943e287f706de 0x27e43bb8aa311b6 0x18f441488dd0a2a 0x236448084410bae)) (q (w 0x209451384c11192 0x233c002803d11b2 0xa92447c02f0d96 0x23ee46288db81f6) (w 0x233c4478a2711ba 0xbc46c80050d96 0xba456f4005807a 0x12241d684c6805f))) (q (q (w 0x27b4017403d88e6 0x2df2017c1cb000a 0x33a2365ce390722 0x1b2c6e983d90716) (w 0xe1c53a46cb88be 0xe245ad88f8911f 0x265415f8ca90336 0x3ec3b787650e52)) (q (w 0x27b407088249203 0x1601780050396 0x2a8c3d287f71565 0x14642dc848f0eee) (w 0x1ec1b6402f8726 0x1d6c0308ce10102 0xdec2a949f9831e 0xa0c1024ab38b36)))) (q (q (q (w 0x27e617389f895df 0xaea5becd5712c5 0x1ddc39487a51b46 0x380a5f9c7050ef6) (w 0x2432662c4fd0a02 0x9a414486ef1ada 0x22740848e771a3a 0x38e474746ef8372)) (q (w 0x1c9c28c89df1546 0xcec15d89030e42 0x394c0c44ce584ee 0x39b4143899f084e) (w 0x2aea674c1b91a3a 0x14641c58cdb14ca 0x339622f8ce494cb 0x38aa115c33d0455))) (q (q (w 0x13dc6a7ca230fd2 0x103c2654d51979a 0x26543e284931316 0x35b614b87130e32) (w 0x124c4c5840f0a39 0x1f7c3f389950f8a 0x181c6b6440f88be 0xc6422f840f18ca)) (q (w 0x2c5427284f301b2 0x93c746440f800a 0x281c1ca848e9adb 0x9e46b687dd194e) (w 0x275c6c34395852e 0x23bc3eec33b1326 0x6324ebc9791076 0xe4c64b4d6d8372))))))) (q (q (q (q (q (q (w 0x259c1ec4d6f8a32 0x266c6958c6492cf 0x1dcc19e83370a32 0x18943828c990b16) (w 0x281c38e89909b2b 0xbc103824f0ff2 0xccc1a1884f1b32 0x1394279831908be)) (q (w 0xca46c34d9d962a 0x21826d0c33b01f6 0x31aa6d1c6250ace 0x266c1018c6506de) (w 0x1c740fe8c6b8632 0x36418c877b0ee6 0x7c42fa855283fb 0x17d6041819106fe))) (q (q (w 0x368e4bd8da30009 0xb4c0dc8d451509 0x149c0848d4102ae 0x1245b94a85869a) (w 0xf0421a85d91d1e 0x31943228475077a 0x266c4ef838f0632 0x1c143bb8b2f0ee6)) (q (w 0x1a4c542404988be 0x2a161c6822e8bb3 0x35060c8837f0aa5 0x20f4284c5091629) (w 0x368c4be85d91ba7 0x374a2ecc00512f6 0x144bd85d905c2 0x2c7438281748bb3)))) (q (q (q (w 0x146428b875d1546 0x240c390872706e2 0x9dc22f82bb19ca 0x8ba672c33b0c4a) (w 0xe347474dd38a32 0x180c0d489df0f4a 0x1245a787730eee 0x9dc22f838f0e0a)) (q (w 0x6a43d28a849c07 0x2d3c3bb86030c4e 0xe3c38280491c06 0x2a16068827708be) (w 0x1c84701ca0f1c2d 0x262c1c5851c9c7b 0x139438989950926 0x117c38b829709e6))) (q (q (w 0xa545fb8c269c93 0x1c744cd8bf10576 0xc643bd87730e52 0x1c746a64c2784ee) (w 0x13941174d4d8e6e 0x1dbc3f58e8f156a 0x3fc07e8a651a9a 0xc6422f833b19ca)) (q (w 0x274c3e14ce584ee 0x1dcc38e8e1693a7 0x250468f4e178ef6 0x2a8c387829702e6) (w 0x370c3ae8b890f4a 0x1c9c28c8517141e 0xaec48187210e4a 0xc6422f86250676))))) (q (q (q (q (w 0x288c0134dc384ee 0x1c4c38d89950db2 0x218272ac993004f 0x23c413b8e6b8d72) (w 0x144bd85d91cdb 0x39c60dc88908bb3 0x145c6ca4e738a92 0x39cc73cc8350b16)) (q (w 0x20a441d89c50226 0x39f607986250912 0x84358827b1969 0x44c69a83d90f9e) (w 0xe2c1c8873d021e 0x7f438284930712 0x117c07986250632 0x2c5427284f301b2))) (q (q (w 0xf645568b728e7b 0x9ec1688d6f0336 0x9c14b82750c16 0x8448e85af1b3a) (w 0x44c3c98e730022 0x122439e8923021e 0xb8c22f80f30632 0x2c5427284f301b2)) (q (w 0x7f4249473d800a 0x12fc73e873d06c2 0x3cc298800508be 0x159c425473d8c4a) (w 0x189439e88291b86 0x2df239ec0f3000a 0x5fc382854d0a92 0x163c31f829b03fa)))) (q (q (q (w 0x14c422f840f004e 0x1458a80d90632 0x3cc17184bf1082 0x12aa31fc9291226) (w 0x23d413b8e4901b2 0x244c4bc89290c7e 0x1418c85310e7a 0x2b74632463f81e6)) (q (w 0x15341b7858f08fa 0x1b5408f473d8a9e 0x244e0168025158e 0x244c6c98aa919ad) (w 0x23a42d78d6f07b2 0x9ec0bf873d0a92 0x139414b829b0c16 0x38a458a802709e6))) (q (q (w 0x1ae44324aa9904e 0x18fa556c8f504ee 0x35b473c463f8976 0xb8c244883b1042) (w 0x244c6b34add8c4a 0xa6c1c5839104f6 0x13cc2728493052e 0x36458a81fd004e)) (q (w 0x1418c845f15ba 0x36720fec8290c4a 0x9d416a82d302f2 0x9c7428297123a) (w 0x248c4e280d90e72 0x1418c81fd11ee 0x1c3c74441fd85c6 0x1cdc4cd8b890fea)))))) (q (q (q (q (q (w 0x15943d487a10f4a 0x146428b8d9f009a 0x20d42d7838f0b16 0x36471f88211ada) (w 0xac4002828f0912 0x1fca47bc62505c6 0x159c40e458d8b1a 0x217a56ec0050c4a)) (q (w 0x2df600286250ace 0x177408e822f0789 0x2624335835b0a32 0x1fc430c82d30666) (w 0x31ac39e87310e92 0x1c5c272862508be 0x47607c80f50632 0x62c2eec3431afd))) (q (q (w 0xb8c5be811d02ee 0x20a447b8add000a 0x27145b58850823b 0xc6422f81fd023a) (w 0x35c4432411d800a 0x12ec29d84bf023a 0x1434d86910a62 0x5fc2a4873c823b)) (q (w 0x9c6ca829b11d2 0x1894414831908be 0x3a7a0fecb1509ca 0x8bc355820300d2) (w 0xe3c2c5851904a6 0x2c5427286250632 0x10645118d7a91ef 0x5fc14d87130e36)))) (q (q (q (w 0x23dc47485490e7a 0x13940fe80f501f2 0x33944138e29162a 0xc6414781cb08be) (w 0x7f63128829000a 0xa3c22f8dc31551 0x23de31288290632 0x353468f85470ef9)) (q (w 0x9dc19d83e101fe 0xa3c22f80d11c52 0xf8631288290632 0x1fac3fc873115b1) (w 0x3f414b8d4d141e 0xc6413b833b01fe 0xf84243884b0c4a 0x12fc4eb81fd11ee))) (q (q (w 0x1418c81cb08be 0x3ec72a41fd9052 0x7f455643e181b2 0x1a44002863f023a) (w 0x33f208ec5d90d36 0x3294562819b0da6 0x6444b085af071e 0x43c08987991ce6)) (q (w 0x12fc493883f01b2 0x25fc24482e30976 0x333443141fd81e6 0xcec15d8721141e) (w 0x3cc0fe88f304ee 0x32620fec97f000a 0xb5c44183330c06 0x32943bb819b0f4a))))) (q (q (q (q (w 0x18fe2d7845f0e0a 0x220c034843b112d 0x1e843b283c1077a 0x8bc101847d0e92) (w 0x36422f85190a2e 0x341244bc38f0b5e 0x225c2c5848f0c0e 0x225e1c780d908be)) (q (w 0x15944d0833d0355 0x11f43b28a2d136a 0x162c28c8517045e 0xe3c2d781cb08be) (w 0x11f46e9848e8357 0x1e843d389df1546 0x6ac301862b1106 0x3e444b8315061a))) (q (q (w 0x16bc1c7863f01ea 0x35b425d8961124e 0x117c24482b105c6 0x20fc06c890f1142) (w 0x144bf81fd097e 0x6ac6d088f28357 0x25dc25f883f01b2 0x1a6c08e890f12fe)) (q (w 0x47600285d90d22 0x22520d5c0dd10c1 0x5a422241fd820e 0x144468f85370ec6) (w 0x117c4df89411306 0x142222c0df01a2 0x124c4c582bd082a 0x49c2fa405188be)))) (q (q (q (w 0x37b44af838f124a 0x26ac61384930712 0x23c438b80d101be 0x242c22f80f30212) (w 0x2c5c41e84ed0632 0x1d245dd89248bb3 0x7c469c80630116 0x9a470c818b06de)) (q (w 0xb8448488df12be 0x353c23b4763913a 0x39b244ac3ef07e6 0xc6441e85d90ec6) (w 0x1a844a9869d162e 0x176608e800512f6 0x145455a8aa11315 0x9dc028469d89da))) (q (q (w 0x1f946cf86b680a3 0x117c35e8ab5009e 0x267a350c4ed0632 0x6e468e82d70cee) (w 0x132e20a84ca8d6f 0x1a8618c86a10d39 0x2ac43b1ca151999 0x17d4262489784ee)) (q (w 0x11cc34f81091b06 0x12439e45f58912 0x1e942b186030a8a 0x1c140f687770336) (w 0x1f4c4a58191071e 0x270408681051ce6 0x117c24484c1024a 0x3cc47f82e3000a)))))))) (q (q (q (q (q (q (q (w 0x163c6a08d828093 0x1242628833081e 0x17d43318c8512a2 0xb8c244847301e6) (w 0x12608e88ff0bb2 0x255c312856710ad 0x17d64cb83bc881f 0x215c30c8a3f1aa1)) (q (w 0x222446f818b13ba 0x124207800508be 0x4742ec82e3000a 0x103e08488408093) (w 0x29dc1ed83fd0755 0x20c1bf8d411a32 0x43c08987d10322 0x103c6428109098a))) (q (q (w 0xb8c24484730d3a 0x20e18c80f3162e 0x34e42a2819b1861 0x62c1b7854d03d2) (w 0x17741348e190b3a 0x24a46748963071e 0xb8c244869f114a 0x10040408a768757)) (q (w 0xa242a7854d06ce 0x62c4ee889f0c32 0x321451b840f91be 0xb8c18c84c10756) (w 0x1a8408e85d90106 0x140248b170562 0x153c1bf87d08757 0x277470286190512)))) (q (q (q (w 0x208446f818b069a 0x1a841d584c51082 0xb8c158848908e6 0x17640248083162e) (w 0xa5a024c005023a 0x2b0c0024083804e 0xeae024811d11ce 0x282c2f98c950391)) (q (w 0x2040c881f103da 0x1a7c08381030f36 0x8d40e446a185da 0x23de0f881ed0e7b) (w 0x1e4c3e78a85170d 0x23dc0c881fd0f3a 0x20a400281070206 0xf7453a41fd81e6))) (q (q (w 0x6440838103181e 0x28ac0fe85490ffe 0x1a8434784c1024a 0x1242ec811d05da) (w 0xeac18c869d09da 0x15720fec00501e6 0x2f5c1ec82bd0b22 0x380c68f87210f82)) (q (w 0x9dc27681cb072e 0x38aa2aec00501a2 0x1c844cd8d390fb6 0x1c5c06f80d100a2) (w 0x144428984ed0632 0x38f415e40519316 0x2d6c028819b1c72 0x144c288855d106a))))) (q (q (q (q (w 0x309c249898b0712 0x1c5c41d80d101be 0x209c42082770d1e 0x72c22f869d03fa) (w 0x12441483190bb2 0x141d58b1709da 0x35343fc41fd81e6 0xa9419d8cf9009a)) (q (w 0x1c5c068827716a6 0x1ff234ec4ed0632 0x1a861768cd502d2 0x1a823edc19b0579) (w 0x37dc44b87170192 0x13b4002831908be 0x262c288855c8d43 0x34422f8c270926))) (q (q (w 0x13b418c871701be 0x189c4f5455d800a 0x347c3c48bd71446 0x10fc21b855d01fe) (w 0x1c5c06f80d108be 0x10fe00284ed0632 0x15764e785130ab9 0x17b43f583571a99)) (q (w 0x14dc6be85911c56 0x380c355878f0f82 0x9dc0e5855d01fe 0xc6438b80df01a2) (w 0x10fa2aec00509da 0x207221fc55d0882 0x1a84413855d912e 0x1241d58b1703fa)))) (q (q (q (w 0x1262ec800508be 0xdbc0f880631d21 0x7f61348e190316 0x1a7c4bf85150bba) (w 0xeae17188a112aa 0x22841d5868f081d 0xeae260892705c6 0xeac4b086b71ad9)) (q (w 0x47422f84890212 0x176417180491142 0x47402489551696 0x2654597832e8757) (w 0x218a197c7650ed6 0x25541d588f3112e 0x12422f8005023a 0x333451d8e2a8093))) (q (q (w 0x1394503411d89ee 0x34d44af43ab89e6 0x17663628594881f 0x1a862208af11301) (w 0x1b1609684c11015 0xe3c4c08603083d 0x16bc28a841f8b16 0x1e943fb8bb08fff)) (q (w 0x387a405c7771546 0x11441c348a18a4e 0x12417088a091ef 0x20f46d1897d12a6) (w 0x25063b18bcc9213 0x23c4430897f84ee 0x144bd845f1212 0x26ae44b88609213)))))) (q (q (q (q (q (w 0x26de55a89b719f1 0x37c0688c2700a1 0x14618c84ed0e2e 0x24224dfcd470a6d) (w 0xd2416c49098fae 0x2424284897a939f 0x11343004509800a 0x275e28f87ee9213)) (q (w 0x39c24f5c10911e1 0xd4c2844a0b8226 0x25fc40e4a158092 0x370a51bc8271457) (w 0x12ec4704a3f81f6 0x141a98a36950b 0x12428484bf08be 0x2a863d08882946f))) (q (q (w 0x32a44c584cb08f5 0x1c4c38d89951446 0x1c842708b488997 0x28dc25f883e9553) (w 0x35c44254a378a12 0x1418c882907c2 0x3ec22f84ca955b 0x28dc50a8aac8997)) (q (w 0xca41aa8d86955b 0xd4c47980fb07c2 0x28dc06c8aad121e 0xf862848049000a) (w 0x20ca479c34d0689 0xa7c413490f853e 0x1424024829e946f 0x2ab62448473098a)))) (q (q (q (w 0x156c5ea875f1c5d 0x2c70186f30e42 0x124c4c583970a1e 0x9dc147845f184e) (w 0xc6438b80df01a2 0x9b42ce86008ab7 0x32f43fd8bdd08ae 0x225429b81690a1e)) (q (w 0x380c3c787a1088a 0x156c07980ff1c2e 0x20d4420843f1c7e 0x2ab41d684c11042) (w 0x9dc34e871701a2 0x117c48784ed146e 0x1424024828f0396 0x9b600283191052))) (q (q (w 0xeb421fc29f0989 0x124284848908e6 0x14444f48d7c888b 0x1d143c787c1137e) (w 0x385c35886ab1c06 0x16b441d805101fe 0x210464a85491ab2 0x34406f8445053e)) (q (w 0x28dc13b869d0e2e 0x9b42aa890f09da 0x142402481cb08be 0x14600283191052) (w 0x239c51f84cb1325 0xc6402880d9162e 0x285441483e1000a 0x12414f883e80a3))))) (q (q (q (q (w 0x25540b380510a12 0x23d2024c3e100a2 0x5e40f44051990a 0xf3c0f7426d82ee) (w 0x239a0f7c1b91012 0x2cc453843e1950a 0x66c42189a0888b 0x26d444185650c06)) (q (w 0x115e2d7838f145a 0x39dc0c5826703cd 0x8845da44cb810a 0xccc1a1866b0b4e) (w 0xdc07880bd02a6 0x9244d98af4806f 0x1e943fa8037015e 0x3354265819b0aca))) (q (q (w 0x34241b78819010a 0x115c3b287bf08fa 0x3a144af838f0b5e 0x150429f853b0e72) (w 0x25f444e845f08e6 0x42434c89750d1a 0x123a01bc28f0356 0x257a05ec38f1016)) (q (w 0x25d44be80bd1d5a 0x20f401b826081e3 0x941e04037924a 0xc343948b2f133a) (w 0x32ec3b7876b062a 0x132e13b8a1b08fa 0x8bc28b862b0b15 0x2fcc07f80fd0996)))) (q (q (q (w 0x117c1c785af005e 0x38e435845098676 0x26644ca83d917c6 0x32ec389837506e2) (w 0x145c4308317199a 0x9dc485845f0a32 0x150649281ab0676 0x26644da86f30359)) (q (w 0xa641ba87130016 0x156e19d82771436 0x330c1c3800f1425 0x156c0bf854f152e) (w 0x150448180ff01fa 0x6ac284895f0a92 0x242c0e5845f08e6 0x12419d869912ea))) (q (q (w 0x21822a0c925000a 0x1c84507869d999a 0xcec2a080f30576 0x23c4130800504ee) (w 0x20f40028049006e 0x1d164d589528a83 0x23c42a0897d0d1a 0x124002845f006e)) (q (w 0x283c4ef8e64806f 0x1d7e25e82608a83 0x138c09a86dd0dd5 0x2e418a830d030a) (w 0xa6423d800101fa 0x283c4ef8541052e 0x4d622f889704ee 0xde41e875f006d))))))) (q (q (q (q (q (q (w 0x39a235dc6bb06b5 0x1fd437b87c50b6e 0x1b9c19d89f114da 0x1fc40d646dd8d56) (w 0x1f145ef475f8e42 0x2abc0d686f70fea 0x6b600586f30676 0x1f141e28e450bd9)) (q (w 0xfc40d68725165e 0x241ec847707f2 0x1afc68f89df04ee 0x6b21e2c0df0d4a) (w 0xf1421a838b154e 0x3f407f81cb08be 0x1406f833b1206 0x1b74379862b0ebe))) (q (q (w 0x9dc0e580df0016 0x240c07e80ff000a 0xf1622f833b18d2 0x38e411784e708f5) (w 0x265420c8a2317c6 0x32ec389871b1332 0x218406e8317199a 0x1a644be89750676)) (q (w 0x12422f89530d1a 0xdc50882771216 0x1b764928005107a 0x1c7415d8355052d) (w 0x9dc4c5877b0e52 0xa6418a81848de7 0x138c6e746f7852e 0x117c4d586dc8ebf)))) (q (q (q (w 0x1441e80371422 0x124c01683768dbb 0x333414c847d08f6 0x1c9c50789df1546) (w 0x9dc22f82bb0e42 0x22564c28cba9087 0x26ac36e83ad1389 0x1401b883d1422)) (q (w 0x13ac20b403788be 0x2a8c3fc847716be 0x1c84393872913be 0x20ac4c5441788be) (w 0x1dcc025811e8dbb 0x103a025c0f90daa 0x103e24987050712 0x1dc0c286ed0d81))) (q (q (w 0x1de08f8165004a 0x11ec00083770925 0x277c2a0899508fa 0xc5403b86d50da6) (w 0x9c22f8297165a 0x3a6423d400181b2 0x5c401b407788fa 0x6160ae8e98806f)) (q (w 0xf0421d806912cd 0x11f43b58b2f077a 0x1a607a845f045e 0x13ec2da87811b49) (w 0xc545b043779d32 0xfd474c83770b6a 0x5744ef87f708fa 0x2da401387731546))))) (q (q (q (q (w 0xdde06c845f1316 0x2d3a376c15f10c1 0x15ca3c0c1a9072e 0x3741e2482b8752) (w 0x1c8c0d643c5800a 0x21ac5eb85b51abe 0xcec00281cb09c6 0xcd470347238d62)) (q (w 0x26ae0d5800492cf 0x210e28b833b1085 0x133c23d84151c15 0x1c6c4ca8a230926) (w 0x26ce4308ccd0e26 0x27ac13b890b08be 0x242c31e89eb1086 0x3a1431f895e937f))) (q (q (w 0xdbc2708e9512ea 0x277c39c847d08f6 0x117c4be840f0ee6 0x17344af440f8a1e) (w 0x13f42808b870fde 0x2bb40fb8d3f09c2 0x103c31788df0522 0x143c44e84bd124a)) (q (w 0x20f401b8a1111e2 0x210c4d942918092 0x26ac4df829104ee 0x242c31e800508be) (w 0xa464a98049107a 0x2b46ad84511859 0xef41b88be0815b 0x115c2d787470f7e)))) (q (q (q (w 0x103c742895e881f 0x150c21880ad12ea 0x103e4be890b0c7a 0x17e41a1842f02ad) (w 0x26ce2cc8449146a 0x25d4742845712bd 0x11ec3f787651366 0x103c27084fd0a02)) (q (w 0x25f428c85170e72 0x2494287889d08be 0x28440d588a1097a 0x103e24680f311e2) (w 0x25f4723862f1a1d 0x11ec11784e10a32 0x1bdc38d8a23099e 0x27141ba86ad0de2))) (q (q (w 0x3fc07e89ab112a 0xa44079840f04ee 0x140e5845f0a1e 0x20f401b889d1216) (w 0x3382148c9530092 0x20f2207cd5b0c22 0x3a54078489593d6 0x2da423e84e106de)) (q (w 0x262c3b989df0356 0x117c68084bd124a 0x225450888f112a6 0x6ac23d4895907a) (w 0x1dcc32c89df09c2 0xe3c0fe848f03be 0x3c42cc86ef12be 0x117c68084bd124a)))))) (q (q (q (q (q (w 0x284444a80f3113a 0x3c64a9883d11e2 0x262c3bd871d0d39 0x1a7613b80f303fb) (w 0x394a0fec27703f9 0x2b46ad86010c66 0x32ea056c89d0b32 0xc5c2a786ef86de)) (q (w 0x156c430854902fe 0x25d44d5850912be 0x242c0e5845f015a 0x271407e80ff04ee) (w 0xa44078895303fa 0x7f60248037000a 0x218406e816d1999 0x88c723416d89c2))) (q (q (w 0x18bc29389cd0cb2 0x1a740b681fd12fa 0x117c14880f104ee 0x12401b889d000a) (w 0x21ba01bc7d712a6 0x3a54318844908a2 0x3c66ad840f10ea 0x283c4ef8e59158d)) (q (w 0xdec6fa865883fb 0x5c401b42918b4a 0x103e20a8e98806f 0xd543bd871d1325) (w 0x3ec13b898b0dba 0x2141338e228d3b 0x16bc3df8d091022 0x177448d894b08ae)))) (q (q (q (w 0x122408484c11ada 0x115e17189571112 0x178c1c485af1ca1 0x1dac4ca87c50926) (w 0x11f41f883f90eca 0x23fc22f8e990e0e 0xa3c71985170a32 0x1a544a8895708ae)) (q (w 0x18f401b86970d12 0x2d5a1f8c0050092 0x244c72886a5170e 0x72c14b829b04f6) (w 0x277c025871d11fe 0x20cc3b786db023e 0x1d944ca84930712 0x254422b8e3308f6))) (q (q (w 0x1a24002828f0d2a 0x117c01b80490d2e 0x21d61d684c490df 0x181c4d048958912) (w 0xd5444a8e510002 0x12c249838910de 0x1d944ef8995136a 0x117c23983f108f6)) (q (w 0x38cc28b88ff0396 0x115c4198165051e 0x18f434a895112ae 0x12434b80050d12) (w 0x2240f84001806e 0x1a4133891b0316 0x3cc07c848d0bba 0x22240b288110002))))) (q (q (q (q (w 0xb8c28b851911fe 0x115c419828f1c66 0x1a2434a895112ae 0x1402480370d2e) (w 0x254422b883302ba 0x12434b86890d2a 0x379c0024001806e 0xfc601b80490d2e)) (q (w 0x32ec11784c11235 0x3fc07e8857062e 0x117c41983f11086 0x9dc28b851911fe) (w 0x18f400088e7000a 0x12434b868912ae 0x3ec42143f1806e 0x239c1f880d910df))) (q (q (w 0x23fc31e80050002 0x12434b868912ae 0x4347394001806e 0x16b4482894a821b) (w 0x2a8c3fb8c371622 0x23fc1bb898b0c56 0xccc0cd872c87e3 0x18642a282d305aa)) (q (w 0x252c0c585af1672 0xfc40798d6d0bba 0x122417184571066 0x2544444863d000a) (w 0x1a5c34489570d2a 0xfc600080370092 0xf14743808b1235 0x1a7441982ed11fe)))) (q (q (q (w 0x8ba1e2c037000a 0x27c448d838b0c56 0x26544da84c11576 0xc5c6668cbb0e26) (w 0x3fc07e83c510ae 0xcec481883301e6 0xfc447382770d3a 0x23fc4a889570002)) (q (w 0x1a2434b800508be 0x602480370d2a 0x1a241e2c16310c9 0x402480370a2a) (w 0x115e44b886487e3 0x33547498d6d1025 0x1ddc3d281091762 0x27fa2eecaa30fee))) (q (q (w 0x6e44828e85021e 0x1f42409c8211ada 0x44c087819b1c4a 0x204c41a880b19f6) (w 0x17743fd84c50112 0x1a2434b848908e6 0x32402480370d2a 0x2a8c3fb87770f4a)) (q (w 0x217a409c3f11316 0x12401b88a18d2a 0x26ae00280dd1227 0x44d581691025) (w 0x374425803705da 0xb8c40949bf800a 0x26ac0b489bf1c52 0x401b8005051e))))))))) (q (q (q (q (q (q (q (q (w 0x123c0b485dc9027 0x117c2448d9f009e 0x201a2eec2ed0192 0x32417685dd19aa) (w 0x35b22eec16901e6 0x2084714880785c6 0x1fdc67d85dd106a 0x123c3bb8aa30f4a)) (q (w 0x217c6cf804f009a 0x1a24147845f0912 0x402480370d2a 0x3cc00280dd07e2) (w 0x13bc48945dd9026 0x17741f8800116d2 0x3a4c40388589027 0x1224084880b1227))) (q (q (w 0x204c425881d05c6 0x13bc02480370d12 0xfc44c5800116d2 0x58c42f45dd8bba) (w 0x1a2424489129017 0x204e01b804905c6 0x117c40980bd10a1 0xb8c000816307e2)) (q (w 0x58c40e80370982 0x58c405884b0002 0x402480370d2a 0x1a241e285dd01e6) (w 0x2f600080370092 0x262c3bd872919d9 0x177600280bd07e2 0x40b188a10091)))) (q (q (q (w 0x2420b4813806e 0x1ffc57981ad0e42 0x347c13b845f0882 0x3f435286bf00e6) (w 0x5a42ee80ff1052 0x2f419d800107e2 0x1b1400280df0396 0xdc17680f30192)) (q (w 0x1774000881302d2 0x94394899c8d7f 0x11143b78315061a 0x156c13b847d1976) (w 0x3f440980010ffe 0x177407f86bf07e2 0x72c0028829017a 0x2d24390431588be))) (q (q (w 0x6b61ba81ad0e46 0x117c22087ff062a 0x20a41f880010396 0x2f42ee80fd01fe) (w 0xc5635f8813000a 0x117c63985410fe1 0x21421f8c33b04ee 0x58c01b84c1062a)) (q (w 0x291c00043158002 0xfac0f64315862a 0x286c3b7817f0e52 0x1fc462043eb88fa) (w 0x17764148541192a 0x1ac4219886b0a6d 0x277c0128b2f0f1e 0x11f450d84450ed6))))) (q (q (q (q (w 0x1bcc07e80ff08be 0xc5422b40258882 0x1a24002845f017a 0x59c00080370092) (w 0x12fc41340018002 0x207218ac8e7017b 0x36406e8445853e 0x1b1625f88568d7f)) (q (w 0xdc00280010d7d 0x1c8e25f894a8de7 0x11dc383c43b0e0d 0x204e3b28747077a) (w 0x212a20fc5af083d 0xa7c01b48a19a46 0x14c444a49138002 0x20a411784ca933b))) (q (q (w 0x3fc07e848d1357 0x117c28c85171086 0x1bcc024863d000a 0x156455749bf9052) (w 0x1ca43fb875d0ce2 0x1dec3b98aa30c56 0xe3c0178abb1356 0xd4c4df83148ab3)) (q (w 0x3a02338c001006e 0x401b875d86a6 0x61423e49ab8ce2 0x2e1c3b989df197e) (w 0x26aa0c2c45f0e0a 0x18f4002867110de 0x19c602488290de6 0x9dc1178a531975)))) (q (q (q (w 0x32d41ba8de8937f 0x18ac52989e99976 0xb4352878293d7 0xa6423e847b09f6) (w 0x1dcc38e89df199a 0xf5c1c58abb0ef6 0x18f422f89eb137e 0x3f407f86f30092)) (q (w 0x1419d82770dba 0x1b7407f80fd0ab2 0xd4c18a82770676 0x1bcc000800508be) (w 0x19c448980371052 0xc5434e875c862b 0x401b80050ce2 0x248a1ebc9c5062b))) (q (q (w 0xf8469189510976 0x13ec437869c89f7 0x18f4002831507ae 0x12401b88290de6) (w 0x1224239843e87af 0xf5c29880370002 0x1304413443f875a 0x58c45044fb91c2)) (q (w 0x15661eb8049006e 0xdc2ac835311dd 0x130448e45598002 0x1d762ee88350ce3) (w 0x145434e827708be 0xa9407e80ff0676 0x2abc6e08aba90df 0x4d439087730fe2)))))) (q (q (q (q (q (w 0x145441486f30396 0xa9407f833b087e 0x21bc2ac800507ae 0x141eb843f0ab2) (w 0x209a1ebc6f3006e 0x12fc473443f86a6 0xda2acc43f06a6 0x1972437c00106a6)) (q (w 0x640ff86310656 0x15b444883a316ee 0x169c2d281e116b6 0xdbc2708c870a9e) (w 0x117c244847d08f6 0x55a450c5490c42 0x19bc292842f0666 0x15ac0dd85ad089e))) (q (q (w 0x123c079838916b6 0x1d944ca89b51316 0x239c47485491142 0x12244d5841f10de) (w 0x124002828f08be 0x1bcc3318001006e 0x113e1d683d70bae 0xdc239829f1339)) (q (w 0xf82227c44f0002 0x21be227803710de 0x401b835309f5 0x21bc0b3844f09f7) (w 0x3fc07e81ac889f 0x11043ff82a5004a 0x72c22f83150a2a 0x20a400283d70de6)))) (q (q (q (w 0x3ec4e24025889e 0x1bcc024863d1086 0x942278829000a 0x6b434e89c4835b) (w 0x6b6012844f000a 0x3fc07e83f10eb9 0x6b428a82a50d3a 0x9dc19d8829004a)) (q (w 0x117c37983d7089e 0x3822012c037000a 0x34fc0d6c4fd0a02 0x18bc57685cd1bf2) (w 0x21c44738d5311d2 0xd4c18ac63d11ea 0x2b1c55043d78a1e 0x153418b836f0a8a))) (q (q (w 0x169c0c5884b0aa6 0x354c2d68cd317ba 0x36bc1a988f510e2 0x36431e850f07ae) (w 0xdc00080250ab2 0xc521ebc0050092 0xd4c47a88e70a4e 0x334c69f8b6e862b)) (q (w 0x23d443888e70c5e 0x277c23d84e106a6 0xc541c7848f0ee6 0x117c2ac80d907ae) (w 0x40248037000a 0xd4c51b43d7804a 0xfc408c84c487e3 0x11cc1d683d70a62))))) (q (q (q (q (w 0xf5e00080370912 0xd4c1f043f189f6 0x14a42968e08889f 0xfc40b3844e89f7) (w 0xf5e000803707ae 0x34fa1f8c4ab12ad 0x2bb471a8df909fa 0x149c2acc8210c5e)) (q (w 0xfc414f88351066 0x154c18b86ee8de7 0x2f742d3818b103a 0x20844198cd30a4e) (w 0x117c1f886bf053e 0x107414b46bf84ee 0x1afc44b8444883b 0x401b804908be))) (q (q (w 0x111600283d7004a 0x11ec267840f1951 0x1c9c4ef8aa308fa 0x2bb41998d870e42) (w 0x5742878167065a 0x20a422280d90d3a 0x1422f802507ae 0x600080490c7a)) (q (w 0x2cf2012ca2710c9 0x341c3404982fe 0x66c6818a971122 0x27f415e840f82fe) (w 0x361c5548d3e888b 0x1c9e0c18de48d7f 0x2e1a3aec0ff0f01 0x12fc45a441d883a)))) (q (q (q (w 0x376424747819046 0x21be4cc8995145a 0x18ac4ca8dcf1521 0xa5c65d89e90e26) (w 0x1d7c23e491388be 0x26545118a9108f6 0x1d7e22f87130e36 0x2d3a4ceca1708f5)) (q (w 0x2d3a4d5c1a10722 0x15b42b5819b0712 0x27ae2e88d3a937f 0x27fe21284210a85) (w 0x2d6a1a8c5d106a1 0x904122824709b6 0x13044704a118baa 0x28560378b9a9427))) (q (q (w 0x278622f89e108f5 0x18bc340842b15d9 0x143c6d38df2942f 0x18bc3408aed0b5a) (w 0xd445084a37871e 0x21ce4398c4a9423 0x27f436d81cd023d 0x262c0138acd0ef6)) (q (w 0x36422f80fb04ee 0x294e64f898a947f 0x29b61c4819b16b5 0x265437f848f03b2) (w 0x932538c7130e32 0x6be0d781dd0dea 0x163c12685ad0bcd 0xebc33086ab0ad6))))))) (q (q (q (q (q (q (w 0x123c27083750712 0x26543e589b108fa 0x1bec37c870313be 0xa6c13c830b035e) (w 0x155422f8a71165a 0x3d407c8a3f0a92 0x6be06c807114a6 0x3882126cc9f0e09)) (q (w 0xd7c11746f589fa 0x2a1612082d6947f 0x2a8626983ff15c5 0x2a9e1a18a79161d) (w 0xd3c53c8d3d17b9 0x9c2224aa995da 0x152424484730652 0x22ba222c27701b2))) (q (q (w 0x662556c8230982 0x265c55d4ab18436 0x170c2fc4ac38782 0x3fc0d08acc95b3) (w 0x2b760e0890c959b 0x2b8e2a58dfb0a9d 0x2bc61bf81970a9d 0x15b257ac05b0add)) (q (w 0x6446814b0f8b9e 0x18445714b1186fe 0x2cf611d8b7e965b 0x1e4a5a4c4551ad5) (w 0x2d2e00e80130032 0x375c36c8a231cad 0x2d5e389871b132a 0x5625b0c57512bd)))) (q (q (q (w 0x2c145874b6b81e6 0x23940ef4b0f840a 0x14e44e641df8c22 0x168410a85fa96fb) (w 0x9961328b0a8b43 0xbba1cdc5c30735 0x17e22fdc621137a 0x289c42045cb8b96)) (q (w 0xd0c64949bd85de 0x84c3004b0b83ae 0x34bc2a683d11737 0x1d4c2a48c871763) (w 0x2af23a9c549190e 0x152a5dacc8f05ca 0x12ec3b44bb19762 0x2f360ae88509777))) (q (q (w 0x2ed45ebc9c51776 0x228c19a8002976b 0x60c3948d9718b2 0x11ec4ce876f0302) (w 0x2f7e0d1827708be 0x2f86470889710a1 0x2ed42fd82ef0982 0x17ee34a8c8f08be)) (q (w 0x1b0a5dac00d0331 0x27ec46488250976 0x2e6c2a645fb8bf6 0x84c2a646c39a5e) (w 0x27041784b9b9a5e 0x85419582f71922 0x184430c8549171a 0x11542fc823b1736))))) (q (q (q (q (w 0x24942cc89531692 0x271222ac5fb0fae 0x23c4430889702ba 0x17ec46c845f08aa) (w 0x115434c826088ab 0xb9426244558bf6 0x9e449045fb8c42 0xd125a4c60b04f6)) (q (w 0xd1c7134b9b8686 0x30b61c78cf6984f 0x2cbc1ad81cf10cd 0x1dcc3bb873713be) (w 0xe2c5248a910ef6 0xcec23a886b082e 0x3f461689131a3e 0x145413b8acd054a))) (q (q (w 0x66c2b841cf88be 0x19bc1c48a490b5a 0x26544da8a91167e 0x14543b787650e52) (w 0x1c8c41a44178676 0x18cc60f82048ae3 0x8f426d47238c22 0x14f456c8cc490cf)) (q (w 0x183c0b746578cae 0x2e34308854b0a9a 0x21620b7c5990d2a 0x244e22f88e9112e) (w 0x9ec13b8df10d99 0x2cbc2a9829706de 0x1dac0bf81830e3a 0x11ec2698b870ede)))) (q (q (q (w 0xa5256cc57908be 0x15140bf8563000e 0x8c2003c54b0aa6 0x1ca44ca8a2d1306) (w 0xdbc23b876f0eca 0x1d7468f87bd000e 0x117c42582770346 0xc2c27085990bae)) (q (w 0x212a003c0dd1052 0x2b6406e8007185a 0x4644898579071e 0x14c42fd84c51052) (w 0x1a5427085990912 0xeb40b786510616 0x10bc053400788e6 0xe1c01d80350026))) (q (q (w 0x854137817f0aa6 0x35e42fc860109a6 0x140427e853d15b6 0x117c24485fb05ca) (w 0x194434a86210b32 0x8c6699847302de 0x252c4738de717bd 0x20a417784bf129a)) (q (w 0x1d4c27080070462 0x1a5431085991a66 0x55a003c473075a 0x10bc10a80f30686) (w 0x2b6c2fc8601049a 0x331429e853900e2 0xac42fd82e5148a 0xeb422f848908e6)))))) (q (q (q (q (q (w 0x9be43686950c42 0x10c41b78b250f4d 0x16b430085531be6 0xcac2d082150436) (w 0x30b446e8a3705ee 0x231417784bf119e 0x234447c857904de 0x18843a9816f000e)) (q (w 0x117c23985991a66 0x1e34a8455075a 0x12fc45a8897108d 0x8c464788a905de) (w 0xeb422f8007114e 0x8c6130800788aa 0x1dbc38e8a610535 0x218406e831708f6))) (q (q (w 0x2e34502861109c2 0x9be34c859908be 0x24822d0cddb0fc5 0x320c4af8579071e) (w 0x5fc0c08183145a 0x9ec13c84d30eca 0x5b4328847b0c16 0x242c4b4845f09c2)) (q (w 0x134e13786990b32 0x18cc195821b0a99 0x166426989a50c22 0x218406e826f0d32) (w 0x1c45f823111b2 0x14546e2400788aa 0x117c23d8765136a 0x1c7414d899d0463)))) (q (q (q (w 0x9be22f847b0ede 0x347c3818995008d 0x134e2e98b5c88ab 0x9c22e9c50f17f5) (w 0x8e605780a70472 0xd6a138c3430fb1 0x169455046018e62 0x14b462342918522)) (q (w 0xbbc1488bfb0a52 0x25e43178a270982 0x2102328c45f1246 0x130452347538982) (w 0x3f40c18c488f7b 0x2aec5b48acd133a 0x17ec470827717be 0x26543c78537086e))) (q (q (w 0x11cc23d876513be 0x247c298845f0912 0x10dc2778850886f 0x10de32888290d52) (w 0x1d4c2608bfb1379 0x17ec5f046518a1e 0x14c40b384370ca2 0x10de22f848908e6)) (q (w 0x2fea328c4bb12ad 0x289c4ab486d9cc6 0xbbc42888a78976 0x23e608c82b102ba) (w 0xbbc14884bb10d9 0x117c32888a70c5e 0x372448d46518232 0x10dc4e288f90ca2))))) (q (q (q (q (w 0x59c4ab4437800e 0x1d4c34486970ca3 0x10de21b86891252 0x23823a9c4c115b5) (w 0x11cc3a9886d8bf6 0x26f2453c5310912 0x229c15888510982 0x3644e280dd01b2)) (q (w 0x10dc06e8b59086e 0x2ab40b388b4886f 0x10de21b88af0976 0x117c1b08ae7197d) (w 0x16bc64a8834914f 0x184469748f98b5a 0x1c9c36649138cb2 0x60c02787291bae))) (q (q (w 0x2da4118876f0eca 0x138423d826f15d2 0x117c185830d0cba 0x300a027c8a70a2a) (w 0x13a118c5770b5e 0x1fc41ad89f10c46 0x3fc07e85410e62 0x117c13b833b054a)) (q (w 0x59c43688a70a2a 0x1aa4457892304b2 0x13e24484730a62 0x252a137c4bb12a1) (w 0xd54639866f18fa 0x26544da848f0712 0x19722a0c45f0eca 0x13841b78021165a)))) (q (q (q (w 0x150423d847d027e 0x150647f830b08be 0x19607c806514a5 0x150603284bb0a81) (w 0x124426680b90ee5 0x9ec07a8b6906ee 0x150447f894d0173 0xdde31e845f0976)) (q (w 0x3a0c57185491295 0x4fc1b783f50042 0x1c6c511847b08fa 0xd6c247833d0b42) (w 0x7f439887730fe2 0x18f422f88ff129a 0x3d4041413f84b2 0xddc0ae813f04f6))) (q (q (w 0x12ec4a688ff00ca 0x7f618b88568107 0xd6c6ed833d0fc5 0x277c39b871d0096) (w 0x7f40ae80770ede 0x253404185190a2e 0x9bc12c84bb11fe 0x2f34027863d08be)) (q (w 0x1c21b804f138a 0x22bc25d88b48107 0x10dc003804f0106 0x1d4c06e8850809f) (w 0x3252027c04f0107 0x58c428426f9422 0x2e21fac6a906ef 0x4fa05cc63d08be)))))))) (q (q (q (q (q (w 0x19405c81fd02ba 0x253447f84c11066 0x165a032c91b116a 0x34342f280b987e6) (w 0xfce4ef8076827f 0x7f41ad815d0e62 0x253447f863d08be 0x12c2d044cd84b2)) (q (w 0x1dc3b789df0e3a 0x133419e835502ba 0x18f422f84c11066 0x145c48d894d11fe) (w 0x254445a80650a32 0x23a2025c69707ea 0x1962d685af192a 0x312a025c0830095))) (q (q (w 0x252c5a785490712 0x1143ae80ff0342 0x13a041c8e7116a 0x12e00384370096) (w 0x12c4fd81671049 0x13c25d88ce809f 0x9ba025c04b1192 0x225c42f404f81e6)) (q (w 0x11cc2fd835591de 0x14c41d6845f0912 0x13360068872886f 0x277c23e836f15c6) (w 0x17ec2d68d0d0f82 0x12242398549192a 0x15ec29883ad08be 0xc2c65645418882)))) (q (q (q (w 0x18bc2fd865d11d2 0x26c44c084e112c6 0x1efc38e89df132a 0x122423987cb0f82) (w 0x1b3629883ad08be 0x165c393c71d1bb5 0x16c427584e30ef6 0x117c31e86a11302)) (q (w 0x17b42f588591052 0x9640b185410d9a 0x150621b857b0882 0x21ac2c28cdf11d5) (w 0x10cc1de8d1f1aee 0x1e4429b84751be2 0x1f043e187c914d2 0x32542fd85ad1a1a))) (q (q (w 0xeb422f848908e6 0x11042bd88290a62 0x260423a85f48d9b 0x110422f86a1071e) (w 0x10dc2bd86cd10b2 0xd5221bc54101ba 0xd5622f89790ba6 0x1f044ef85331361)) (q (w 0x15065b285ad1a1a 0x8bc44985a717b9 0x11dc62181dd00ce 0xd6c299830b0526) (w 0x1f0439b870313be 0xf12149cd0d0f96 0x11042bd850f0a82 0xccc12282928a67))))) (q (q (q (w 0x21945b28c450b5a 0x58c29980d11052 0xd542bd844104b2 0x10dc28785130a22) (w 0x58c423429388be 0xbba149c29306ab 0x12fc6ab84379a02 0x14ce149897912a2)) (q (w 0x179a2a0c2930ee9 0x321c247858f075e 0x1c641b789950f8a 0x9dc6668cbb0e26) (w 0x17ec42b88e7062e 0xeb422f848908e6 0x10de25f84368ba7 0x188463185ad0ba6))) (w 0x174e12c857b0a92 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,761166618121920597),(1,3456759799952514301659015063176339587286056964),(2,6235476935654773530676),(3,9335137967774550909013),(4,38091802664553436955885051710210602767118512570374),(5,1769950938648330244),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(18,1139547607271456796),(19,765078984022701108640138575892),(23,38387232159450403762200638),(27,9150346227178059522133),(30,1116976276310761545),(35,846840451219166216171825692679),(36,12544803830373028241428),(37,76473745379914300399460424),(39,5152348606011160988623282375499799),(40,9187564017384837595190),(42,963883583378350217),(48,1139511872942579848),(50,75262347457872778935148598),(52,84566322337525302900188082418336298180257892419141638),(54,900803498021822473),(59,462804624196584106184806590227570263031828),(65,554652149923181230947152838663),(67,1121523314164293729),(72,1117016417613070540),(78,76471974510504775121125529),(80,9482765965759652069524),(85,7674764365755724210318),(86,77380587624862778054639785),(89,1992356458997481521156),(90,2576175541549289389421073097367607),(91,1270064574820999191),(92,37480722203630075017445420),(94,1121520014487633944),(97,100067639189659),(99,7748447747163028619411),(105,116551789518869),(112,12080021529),(120,77380587593328784234152105),(133,12544348973408069525524),(134,69823362190028924658065559),(142,4612172453919945277469),(144,57732997103667068974416020),(152,257519336601526065335468851208),(154,567607106678354356249341616395113042444294),(159,500916249433740747870791047946198657105961),(160,1441185968840482837),(182,9150580402812334022706),(183,9335174030109628235964),(184,2031641),(185,27112816739),(186,26643054691),(194,11327819769022307472113416372042509713470411423764),(195,1315079681447600132),(196,529900603873446858035872211110),(198,5152304032309994708823042866561174),(204,810742502202318980),(207,2150190453584585897409895756611588),(213,136345146531861),(214,9335065932723052265526),(215,1569464772024453512164993095278646298165011514775717576729),(225,819750800968704134),(226,1035927981531660455),(227,1035923583082487942),(228,1035927981531652230),(231,1416241615949044975808530348299693754071556137),(239,76473819184913245587914902),(241,833265998501306502),(242,1121523314164293758),(247,69823804916390844010201257),(250,1769972931565568044),(254,123151745261621),(256,106390158108042179981795401),(257,15384967400829514850329),(258,102266259734690),(263,11363685274753373192237),(267,16912982196),(270,98967322140813),(276,10330361342607443001351),(277,14094753694022032130095),(279,2150158272886700121074969509773318),(280,128453054316015210472013865),(281,124825649438156246720233486),(284,72543223797123918272233608),(289,1724945734069534770),(294,255041945254959759420305866760),(297,119688268305299409180672066),(304,2031840),(306,1085481871150817416),(310,101166882300067),(311,5152348606011160988623282375934049),(312,8523224525002107011222),(313,8523413693230765883529),(326,837769598330101906),(328,5192923331760133827204399470387220),(329,2854839792544333344661173495211570275874840629),(335,140754199847065),(338,4685909891720541560854),(345,9408924968812025708689),(352,2109625640725028670359478737354774),(359,139104932864184),(377,1720444882952626235),(378,126035017979635242799349786),(386,140200014946457),(387,124258908332187),(392,1400667318371532822),(393,14020088505352482938909),(394,633901773859445052364112527414),(404,770030744179842629739735072788),(406,17046683673),(407,464162762860729858046886694381160548024375),(408,124258572869796),(416,1535760461839237140),(417,105015642783906),(418,1121500773102272665),(424,9372022476762879803542),(425,140754199961769),(426,11275083816),(430,80273342496835),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(443,13422567496),(444,1459212463857246212),(451,954875284611965060),(454,13208377720165357969481),(458,1240298252796137661965333265049213616161093791102531832712342936911876),(460,2150187984958800258232302042628102),(461,1085494518957596873),(467,1035945575865450695),(468,963883583378350214),(469,2535563671855448907461402672087084),(482,17046683745),(485,1062960026334036105),(486,1121519466946756632),(489,636377351706817655673439297705),(491,6235476935654773530678),(492,15053020595190753755202),(494,923326993851793540),(496,1121496369216421942),(497,932334193106534532),(499,169878707732528),(500,986377388634980484),(501,30575671967034159425801233807928893460),(502,119860593524899),(504,1144051203006267416),(505,567611593208233152931525969316554872160276),(506,16710901832),(514,1148557009912176828),(519,626467483683377372132425392165),(520,13577312602189103489072),(521,140754199961781),(523,103069449089919675785691191),(524,15237582624165011775561),(526,3434663251759349228923909873414982154361946132),(527,314470925970277392874654548041),(537,99135754568063921825587268),(539,77078356174453921610629288),(543,9445854454965439217688),(546,344404140839112404786700605936074603307030),(547,2271892347914856037619194541916176),(551,9445854454961681268790),(554,4828673549910924171013987811697347524089380885),(555,76771438561931426003345461),(558,111527465611576750140743753),(568,981902380739747986),(572,28413151353713249686683668),(579,4686035991410394767380),(589,15168282788),(597,1144051209650290712),(603,5637734424),(613,95042366073906408539522770440609173298956724361904134),(614,591805162583386717836973244549),(615,1531276106215890964),(616,3023169),(617,633902378470248625023504335022),(621,76775054650753708889129102),(623,9408852908469007302810),(632,954831846989602900),(637,1148540514217672758),(643,138553499295956),(644,1416251145350923403463864010975510582476054548),(646,7674764365755925758097),(654,311992929976338370547801489474),(661,1711436585126027349),(665,2854839792544333344661173495279124270285398069),(672,2854841154338597716550351191557302514564538421),(675,27381252195),(684,633902378470208089879152361496),(685,95042000586993349821140093904272599985261002130341894),(686,45942760196557260286500888),(691,4612235505416387600413),(696,1121522757898338328),(707,38388006882169101574660118),(708,4686035996358532849689),(709,314473646385417427664969064521),(710,115758705980227952252215369),(714,1639371844329504812),(715,37480722203628425615786028),(719,31058326034897303628105754708024058103153859665926),(720,6247244621162532862840330308976646),(725,1135039063399170220),(734,13503521126143398363182),(735,13503584177088541343790),(740,1153061708514443439),(741,9445818463005819134127),(745,12857067688863428699479126492344167493906069069173671386750996),(746,1144046262788145326),(748,33853944816841031409844268),(750,186345022586160481432045989597449024403026584883314694),(763,15435874329),(765,77380439942808953041780919),(768,228702579818544),(775,1153060606586691772),(797,1144052860663316666),(799,250478231186890200533357226637399238975510),(805,1400652473018236948),(808,139653010145305),(810,995412079304810628),(811,5192923329041010071924481753251892),(824,1121522761320939592),(831,1153061709118447799),(834,1153061708514320574),(837,140204713058524),(846,3468379745757912539161),(848,279805582297442758076450619465),(849,15237433991081509568537),(850,1751936540138848260),(851,124824616366432827151122451),(852,16711753825),(853,1787965337157812228),(854,1823994134176776196),(855,3318039),(856,1842008532686258180),(857,1835033),(858,15385147558008749203476),(859,77682892790150197620842646),(860,562996686222671901),(861,34156139369251541321482288),(862,4686035998007800537158),(863,191585055390729556655837837943228117593456982473515028),(865,77380144848953566018568360),(866,136899466100764),(867,14352044320389790793794),(869,9683608108583664595687784942796866563357586661384),(871,14056927951404959334448),(872,257522661627167870579594543126),(876,3514649),(877,3547417),(878,28412966877252667945926678),(879,3219739),(880,255041945254959775914255392788),(881,3350811),(884,3350817),(886,16643792921),(887,59542732931841175828447252),(889,633901773859445052364112527384),(890,76472860120867245636517928),(891,93098061247583763556368388),(894,3449129),(895,3481897),(896,7859137233649826865285),(897,3547433),(898,12618036865013211799574),(899,168798831488399070400004514319924462108700),(900,1783483730447679532),(901,1819512527466643500),(902,1842030525603495980),(903,14942340130748496445506),(906,314470925711973432398193434694),(907,4612100396326377136148),(910,3547445),(911,1153054011731583152),(913,76473819441644813566705826),(915,1950087778729795604),(916,3547447),(917,995412079304810661),(918,314470019275912684102266372134),(923,3547457),(924,999900284628361366),(925,1265559329550417942),(926,1035927981732978822),(927,33853944681730844303654916),(929,9335070436322008604836),(930,9150593913611216150581),(933,3023177),(934,1481734860644696132),(935,12138426031493557567526),(938,26374619235),(939,13245230645675735433224),(940,138554573168781),(941,99517144965267),(942,3800421137435417001991),(943,51344007465684647342795976970734829586),(944,210015244632123),(945,1535774205734699037),(947,115460939186863923771949118),(948,15033171993),(950,12950091770787864870978),(952,936845489248256009),(956,37783433354946641343717405),(958,1945622115810689074),(959,3252585),(960,1121488672634765336),(962,462801633109047799366691617327194348625926),(963,80273342496875),(964,3791296842547661555304992802129661419673665540),(965,756685010740740136),(968,3514721),(969,900800198816596040),(970,960756323050508946464439754796),(971,954843394345042004),(972,1134987379439861884),(973,1143994578694602878),(974,1080944183911415920),(975,4169450589554852831249),(977,3449191),(978,3481959),(982,963850593599782998),(989,819735405523927094),(990,136902687334424),(994,3481969),(995,127008760193063),(998,1860053722890649650),(999,1035908187637710950),(1000,684627416702812184),(1001,1008886589873487968),(1002,810728206269186100),(1003,2031713),(1004,8523251547150365327510),(1005,1396207697397170198),(1006,38386604889072259125649433),(1008,1017928977191755954),(1009,51177427936563469212387987541813526534),(1014,3137905),(1015,136354073264332),(1023,314470925970277394523921989705),(1024,1116993323170717828),(1026,89464347903039054343880729),(1027,628948804112603823305607364758),(1028,1040455772025577641),(1029,16107044961),(1033,2525645449485973097657467999813553262532091333665152843804),(1037,16912449633),(1039,1148555906038276244),(1044,67),(1045,589329282504815960586917822598),(1052,210560637960240),(1057,1416266117774905645672386557497230359041064980),(1063,38388006967746290587762736),(1070,886458763716739087169086742566),(1075,628941247698974374974549311630),(1079,68623971405938606922119857149657391145),(1081,591805162583386717836973244550),(1082,1008923978503487561),(1083,9298244481827028148372),(1084,1153054011731747021),(1085,37782326446705681365180436),(1087,886458763938104537795170590758),(1089,108202919607636519910301769),(1091,10330568524683177787400),(1093,1148557008368713906),(1095,76171182090807096301387908),(1096,8523413693230765883526),(1098,1008922874964795465),(1099,3579051201351647666205),(1101,98966247473181),(1103,6789226070776663449735),(1104,31059764634436025609544868461397606416902508945428),(1105,1396163716931960851),(1107,4685909891720541659189),(1110,15385147574503101579341),(1117,129757540286501),(1120,38388006895679902000422967),(1123,828761848581095571),(1125,10957834394281592782856),(1130,1396149973305188390),(1133,4685909891720541560857),(1135,77075810226505036154028182),(1137,257513593650417505646485487624),(1138,139103388934313),(1142,1531292598890307652),(1145,1148554806459515033),(1147,72846082621492610465308804),(1148,75261240653228356362051608),(1149,450664580647670970096684531737),(1150,6789217068525546537093),(1152,6916796905265805752132368658235417),(1153,38386863152510234679238678),(1154,130857387352233),(1156,9445818463005617758384),(1158,136349240836228),(1159,9445854485203150176280),(1160,846777897163571333),(1161,77380587570808034633810088),(1162,262468981064678267941168398340),(1176,99135754491495030840434713),(1184,4612068869479248314397),(1191,17613609726801645310645872814238875652),(1197,1441214007326769193),(1203,1819512527802261548),(1205,10330568516986596392967),(1206,14362091606),(1207,1441220607819104301),(1209,103374594950219900188172295),(1215,4612068869479382556701),(1216,12618036868861838114889),(1217,12618036870511105556559),(1218,16643498037),(1219,855785096552554646),(1220,1720444885033271358),(1221,1540282755446382614),(1222,114860497212369227316109380),(1223,115465033918152339079282710),(1224,11363577188362718978073),(1225,11363577188362450542617),(1226,3383639),(1227,2810185),(1228,3383607),(1229,3416445),(1231,130857387319462),(1232,14093884496544566927422),(1233,1153061708313116883),(1234,1153060609606951132),(1235,1153060609002799323),(1236,2810137),(1237,215426352508430627962171342855),(1238,500916249433730844350698202408922258997276),(1239,1148557009912430812),(1240,1531274456680013844),(1241,42540427911502141009732414442564763798),(1242,3383679),(1243,38388006895682650913603639),(1244,954847243776589908),(1245,309521886228302930912586989648),(1247,589329282504243935254789111830),(1248,10268442696),(1249,1121506818335178776),(1250,6443040792),(1251,2810197),(1252,3121473),(1253,1085494518957334694),(1254,1148557008301686972),(1255,824256600089084054),(1256,101716973527080),(1257,3023157),(1258,13245226163519336554518),(1259,9408956494009484296396),(1260,1148519072331514006),(1261,1148518520629411982),(1262,1148519072331612310),(1263,3416405),(1264,314470925711973432398394761236),(1265,139104396001476),(1266,12101532538946816909380),(1267,3449173),(1268,1360484306440782548088197683586264534563831814),(1269,72241841099633027699638296),(1270,101715093651496),(1271,1153061709319864508),(1272,1720444884831944759),(1273,3137857),(1274,14020088513050473570349),(1275,689132662241525788),(1276,1139543209023971481),(1278,11363577185613537116185),(1279,1153045214430617799),(1280,1819524075560099884),(1281,1116976830227316788),(1282,1153060609002799292),(1283,262470492037476332793191841836),(1284,631422266007385873780386922658),(1285,69823804974946435258982551),(1286,124259109470341),(1287,3416373),(1288,628946084324734179305990832278),(1289,1121496373041627190),(1290,99136086640974748669255697),(1291,1153061709319626942),(1292,25692699239112873404039188),(1293,25692699239113973116993556),(1294,99135754491495030840434705),(1295,9187460446689512595552),(1296,1148522920622260386),(1297,3514709),(1298,1391659019605147668),(1299,140204713124024),(1300,140754199945385),(1301,45943793214225388021391384),(1302,3383655),(1303,9335052421375286984858),(1304,1531270607113969684),(1305,9445818463005818855593),(1306,9445872508950126370985),(1307,348491518001326709154617199741088494444585),(1308,9371635123209427206198),(1309,3121461),(1310,108203546837467972772610086),(1311,262470492295739760873408970758),(1312,38388006873147058443141158),(1313,8855455092055700259016),(1314,1121498015665127448),(1315,10201341976),(1316,1396185707164614694),(1317,11400556238304780255240),(1318,14227873876),(1319,6789226077373598974100),(1320,124259109773476),(1321,28412966877232324765974536),(1322,1017933926738911410),(1323,4686035991410395086877),(1324,83572548182040),(1325,1387154318989631508),(1326,67102209108169743096004750),(1327,2271904730338006202848682145497134),(1329,3449175),(1330,38388006850642805812437047),(1331,1724930340168548422),(1332,3449161),(1333,1153061709319880926),(1334,15502729255),(1335,163423802254450952530827460612),(1336,6267836527262055696411170290565128),(1337,421967749342159458715783104809592705564676),(1338,1135039062660972740),(1339,76171182140342292813521032),(1340,1139514621721690274),(1341,732948758678933967724783665156),(1342,15033630816),(1343,626453277144609765429198618758),(1344,828746454143238153),(1345,10201727000),(1346,8818399452329718177942),(1347,1878069772278267964),(1348,4868370109736605151514842136494226),(1349,9298240001319292731525),(1350,1387141674270367780),(1351,2109625644049759195788039638269977),(1352,12618144956902162448454),(1353,2793801),(1354,1126024165952250003),(1355,139103389196452),(1356,1396149973036736550),(1357,89464679944432381115809817),(1358,83571272818712),(1359,1126024165750956215),(1361,3514711),(1362,828761849185075333),(1363,76471605575624401247125666),(1364,9445881522747390468258),(1365,824258249557745797),(1367,1396185707164639270),(1368,851279296895164548),(1369,132504910110884),(1370,1711437685778513980),(1371,11363757346091440709657),(1372,37783433354950489835978772),(1373,1540282755446382662),(1374,1245281),(1375,77380144857956366622785709),(1376,1153054011731607725),(1377,257519941138236355895284498440),(1378,124825649627337670324174870),(1379,15384967400829514850324),(1380,1148555905367113890),(1381,76775054650753708889063447),(1383,12544348967910376710164),(1384,1711436586065731629),(1385,3514697),(1386,257515709381291302889053274120),(1387,9482775003198496850098),(1389,98966247743509),(1390,9150625492690382504068),(1391,2031768),(1392,114860497212360430753120276),(1393,9335070422577039343748),(1394,13154230309),(1396,38386973855493776128655380),(1397,12544348967910376710169),(1398,1153061709319749822),(1399,815249950523097250),(1400,124258304303237),(1401,314470925970205327583498280968),(1402,1040455772025315463),(1403,277331515939624790701357154348),(1404,10921224649951651635236),(1405,819738700769837077),(1406,1531305793096949828),(1407,846777897297813668),(1408,1950092727203282982),(1409,16912982191),(1410,1040433780048076967),(1411,99136086609449551411879944),(1412,99136086609449551411879961),(1413,49185168260547003370912154196027711524),(1414,1711498158918287452),(1415,77077544414110445611589794),(1416,127007083274373),(1417,1121496924677243028),(1418,563000536660877337),(1419,563003285439946777),(1420,1008890439305035872),(1421,99135754459968184181399577),(1422,14610298737421724516418),(1423,15385147558010427047996),(1424,12544348966810663755796),(1425,314470926191642825358326612016),(1427,900766659550322709),(1428,1121499673590669445),(1429,828761849185280148),(1431,3481929),(1432,1481731012152557588),(1433,1878051627853185044),(1434,1121499673590669476),(1435,76472896973819697404608644),(1436,139103388934308),(1437,1531332180906229780),(1438,127005875380399),(1439,1720444882952634419),(1440,2793753),(1441,12544222866021097775172),(1442,314474553079782138635239276582),(1443,1134975282328608853),(1444,487301963811353665401371977905545115148292),(1445,981897982156275784),(1446,2810165),(1447,26297162157928486757777430),(1448,136905372737720),(1449,4686035998005652791334),(1450,140203706245310),(1451,6267479994787901047274306755829780),(1453,15503769766),(1455,12618144956902162473030),(1456,1117019159009239113),(1457,1121513419029667974),(1458,1148557009912447198),(1459,16711868513),(1460,3468402264857574031380),(1461,999903581216817175),(1462,12080390196),(1463,1153061709118447806),(1464,15436284006),(1465,272378244514514778272773226518),(1466,896317493198864519),(1467,1144046262788087982),(1468,314470321470415540720478142508),(1469,945894393560867997995703517246),(1470,1148557008301711548),(1471,130857387352239),(1472,1072180899449401205105204060198),(1473,279807698323500495343442067494),(1474,15200626083974682902576),(1475,31133234447846165530722324),(1476,15385147574503235821645),(1477,124257968619629),(1478,1153060609606951100),(1479,12544902944752088555602),(1480,127008760733831),(1481,104463672131679),(1482,1153061708313157822),(1483,1022420481855627428),(1484,8338883194402104443012),(1485,9187302805307244429465),(1486,1022418282630906004),(1487,8523224525002509566087),(1488,2109625640725028683870277619466262),(1489,108202919607636519171989542),(1490,936845489248206983),(1491,1076461478293684399),(1492,77380661434325732129390767),(1493,828762948898250902),(1494,626473526762809314453939830934),(1495,257517220870620737397615394824),(1496,77380144848953565548806312),(1497,462799306899207946952516221462738133770261),(1498,810742502202318983),(1499,1080961229026295973),(1500,8855121781692070961176),(1501,136902687326233),(1502,314470925933311840535187865622),(1503,38388006850642804537008148),(1504,38388006850642804537008153),(1505,116558434312327),(1506,1400689311288770615),(1507,16912449561),(1508,8855337958878606925848),(1509,132506319429833),(1510,13422362649),(1511,15973802182),(1512,1720444885033402430),(1513,138551887462461),(1514,93701196901639459355156502),(1515,16710893640),(1516,1657386792460812336),(1517,138004548583588),(1518,9445881505701738938530),(1519,17614360260146575939359459227742838804),(1521,1396163717401862163),(1522,1396161518378606614),(1523,1080995314088083621),(1524,1153060607593251003),(1525,999903580948406407),(1526,108313439215748),(1527,108202698242201285109932073),(1528,15385147558008279416877),(1529,2231322579062905063612209149960214),(1530,208915598762076),(1531,208915598639163),(1532,1711436584052023325),(1534,1139542110049312935),(1535,89464347903039054343864345),(1536,126035202730823649019469874),(1537,15680241429891399876656),(1538,9445881516150924902576),(1539,8892344050210917433480),(1540,77380587498732848476881044),(1541,210015244607582),(1542,1071983720075550921),(1543,108312969494662),(1544,10920940888539839766533),(1545,945862056898437423727169757278),(1546,13208620918393929523270),(1547,9445881522748665897167),(1548,77078356138425124524564628),(1549,15053047628335000698926),(1550,1819512527466668073),(1551,1085494518957400239),(1552,981902380337037398),(1553,1148548762098712766),(1554,8782753830911025701930268279209992),(1555,140200551743650),(1556,846777347407683732),(1557,89464348038150891455676424),(1558,38387195238940657974698025),(1559,4685743240939995267094),(1561,1153060609002537147),(1562,12101951378659562012680),(1563,1720444884026613847),(1564,9408961006405741690977),(1565,2941239),(1566,1878047779361161236),(1567,1535794549719973938),(1570,1148557009912316094),(1571,1080983771162443888),(1573,8523413684433464918150),(1574,77380661420845722727334094),(1575,1720444885033402462),(1576,77380661420846271945867426),(1577,1126024166489415858),(1578,1144046262788169902),(1579,12544348966810663755801),(1580,1396172513025081391),(1581,11437445226701466550279),(1582,7379458821943284801608),(1583,1121528813467394217),(1584,1121527164602957950),(1585,1148554810150936802),(1586,1711436586065690677),(1587,828762947890700311),(1588,314470925933343368481962795070),(1590,1153054009718317232),(1591,1724948484660625468),(1592,131404995559591),(1593,14093884491596093440062),(1594,882806694182461588),(1595,4605276765716465124106420426129301742576713772),(1596,13614192579538177277990),(1597,132506319233197),(1599,1121527164602957921),(1600,1121496924476006553),(1601,15839584420),(1602,140204444623032),(1603,15839584452),(1604,15503753325),(1605,15385624957713340080188),(1606,127006882062471),(1607,139104932995256),(1608,69520245219352135872135336),(1610,136905171460193),(1611,272378244514564324466885181462),(1613,14130714927699797540944),(1614,633902377326298265033976938658),(1616,257522661221316971963724513287),(1617,8191210153823593218183),(1619,2576128491667288936085707345477676),(1620,12617964804669589348377),(1621,137454457340082),(1622,1387141674270367764),(1623,139104396042404),(1624,1148557009911980201),(1625,13208422760010325221414),(1626,36875853429412795251048468),(1627,136904700715105),(1628,950360688592978068),(1629,25692699239116721896177684),(1632,9445818456959444811921),(1633,1017930077441392789),(1635,9445881521099398504670),(1636,9445881514501254799550),(1637,9445881516150522241214),(1638,1387155418031472669),(1639,1067452079008948356),(1640,1153061708313141438),(1641,1148557009912340655),(1642,6789163011584847675537),(1644,75566387103578757971460242),(1645,1720444885033271351),(1646,138551150084251),(1647,15385134050509878386741),(1649,8338883196601329025156),(1651,8744680027829260558468),(1653,1396185707164614678),(1654,1396185707164639254),(1655,140754199945369),(1656,1148555910400819431),(1657,1062973769558466741),(1658,1616862088905768998),(1660,14093884498192760496183),(1663,1153061707440685264),(1664,140204712927415),(1665,15503753380),(1667,11437553330685045284889),(1668,13577312605488242302993),(1669,1135039063399170237),(1670,13577312605488242360361),(1671,1153060609606779053),(1672,17614218290707897049534109230584750124),(1673,10921224649951651635208),(1674,1017921280006226052),(1675,950367285595668612),(1676,8523224525001905701000),(1677,1148518522240155798),(1678,8523224525002509721750),(1679,15089819494550180372486),(1680,8486263457566811160592),(1681,1139547611097129129),(1682,981901280825409620),(1683,8781690611767021191318),(1684,1144046262788145329),(1685,2535581007852476998544656895000622),(1686,2150158272886700134584118252052486),(1687,1062973768954380456),(1688,8707881120222623891621),(1689,9335174030110164943016),(1690,127006882062505),(1691,15237573608719084118071),(1692,15385147560759206117436),(1693,981897982155882520),(1695,77380587633858430155210914),(1697,6789217068525815013509),(1698,131957436235919),(1700,138548666146840),(1701,139103388999853),(1706,68310360011387797246804053),(1707,140204444491960),(1708,1148554810352263394),(1709,1139548160853287132),(1710,14093884498193632993367),(1712,2576145827361938038853907807453232),(1713,111225344864159682557190192),(1714,1008926177124515936),(1715,262470492037476332790507159556),(1716,1022632168259496368033604354070),(1720,562997787881807901),(1721,824258249356419222),(1722,129755526832261),(1724,12685050031),(1726,119687567288493311217205314),(1727,75262642858011976906588310),(1728,77078245444448234050519202),(1730,119989097627488584571437060),(1731,11437373172956055117849),(1732,954875284611965065),(1733,8707881132868618485957),(1734,119989023840511190087385094),(1735,130857387704359),(1736,130857387704455),(1739,11437445230550093045801),(1740,14093884498193834369086),(1741,10330559516384411435016),(1743,25691666153874806527926278),(1748,99135754595085519656919108),(1749,115465033918169381509677135),(1750,1148550411231920273),(1752,10920981455571303841800),(1753,8191336262859966857351),(1754,8191336257911895941255),(1755,1720444884832075831),(1756,1010196854899861889354893475906),(1757,13577312604388730732561),(1758,1121520016099434630),(1759,756651469326983189),(1763,1153061709319823535),(1765,4685791270896170439204197865914464),(1766,14905446623357811671084),(1767,2150158273491421285300415744196626),(1768,1040455772025577607),(1770,10920940892388331790341),(1771,227056332455986),(1773,1387137825308483604),(1774,89464532510089730620424200),(1775,1992356458997280194564),(1776,37726427255218218923819748748294928732881879736326),(1777,83568588398613),(1781,7305658333200229924999),(1782,140203907670214),(1783,140203907670182),(1784,99135754523020228232028167),(1785,108202919607636518030991401),(1787,12214607926),(1790,13577312604388730732585),(1791,1315111018065862660),(1792,89618654298214),(1796,981897982156128310),(1798,1008889885857849365),(1799,1143997876692230165),(1800,132506319167657),(1801,756651470199521301),(1802,1080925488924762133),(1805,1143983580289343509),(1806,1144013269855019029),(1813,1711436585126035509),(1814,114859316620739711664037924),(1816,1819512527668027438),(1817,8264952076524132671509),(1819,9663905817),(1820,12617964804669790674951),(1821,101167217795220),(1823,8855247886883912065045),(1824,819701865049923605),(1825,819754093932625941),(1827,9445881505701604638870),(1829,633902378470167537688545345686),(1830,8892159398779313856648),(1831,127006747828393),(1833,1085469776657326242),(1837,119860593524764),(1838,9445872506202152607909),(1839,77380587633858429484122274),(1840,684615869078872088),(1843,8523224525001905586323),(1845,1116961432769306674),(1847,619027450555899340452879679642),(1849,8523359642337515217030),(1850,14093884496544566591535),(1853,63477898215838766420811390550945636414),(1856,12214255641),(1858,9372026980360896495785),(1859,828746454143139861),(1860,8195039380925048233427537897537589),(1865,6789226070776596316262),(1866,1153060609002799300),(1869,6789226077373598998676),(1872,136349643087893),(1873,1139547610023387305),(1877,824241753930367004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2599273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179e06e86c515b5 0x150429982930ba6 0x9dc3b189b08a67 0x17ec69f88e709c2) (w 0x1224239888910ae 0x31143178437075a 0x179c3108b650b9e 0xa4c2a085330a1e)) (q (w 0x1a746808870886f 0xdd45a445339042 0x2b1c3d28ddb199a 0x1dec3b987770e3a) (w 0x141469f45d3862e 0x313412283db07ca 0x123c2878b65188a 0x252c2bd838f0ba6))) (q (q (w 0x23fc444894d10ae 0x18bc22f847312a2 0x2f7c68088ee8beb 0x31141228d3f09c2) (w 0x174c247850f16ca 0x257442f8579071e 0x18bc44c8965120e 0x340447446c588be)) (q (w 0x134a366c8350d3a 0x271c4d844d3942e 0x34fc1c784e1091e 0x18bc22f85330d9a) (w 0x334c2fa84d3097e 0x3d40cf44d38bea 0xa6440e830d0306 0x160c1b28ccd052e)))) (q (q (q (w 0x376c44185650c16 0x1dbc3b2871d145a 0xc361c789b1170e 0x273468782f70655) (w 0xc345b843658c5e 0x16b41b284e1097e 0x134c2878b65188a 0xd962fa86c50af6)) (q (w 0xd92269c22f1025 0xa4c21b85410bce 0x10de0ae884686cb 0x22d421b84bf1045) (w 0x9ba149c3650526 0xd9631085fb024e 0x198c1d6848908e6 0x14ce244847310ea))) (q (q (w 0x1c7420c8ddb140d 0x179e2bd87fe8a83 0x58c299885f10b2 0x1034004453388be) (w 0x2abc1d484cb0e42 0x66c1c4805f01fa 0x28442b6856b137e 0x49c47382770106)) (q (w 0x152431084c50bf6 0x117c24484730aaa 0x253447f8663075a 0x1f146ed813e8107) (w 0x9643b7876b0e3a 0xd0c17c8344827f 0x196432e85a70656 0xccc41c89a0881b))))) (q (q (q (q (w 0x103430a8623068a 0x138418b815d1066 0x239c09f89b100ee 0x107c28485190a2e) (w 0x964041894b0b5e 0x23fc444894d0af6 0xa4c31e853312a2 0x6f44e7408388be)) (q (w 0x5dc59b8ae2881b 0xe1c57144cb8022 0x20ea2fac00d0a67 0x1752362c85f02ba) (w 0x2ce42138d290a1a 0x5fc5ad856d0ffa 0x2a6c0ee819b02ca 0x1524331807102ba))) (q (q (w 0x37c2286c2590af6 0x5fc2d0854f06de 0xc5c1ad829b067a 0x2f642868829103a) (w 0x1c0c38e8b2f0f8a 0x26c43b7876b0e6e 0x152427085010a7a 0x12fc36282590af6)) (q (w 0x2d6c0cd8a9a8a1b 0x2ebc3b783890e06 0x1686038857b08fa 0x146428b83f30df5) (w 0x153c0bf81af03ba 0x213442d85a106de 0x18f422f807102ba 0x6be12c857b0a92)))) (q (q (q (w 0x15b42b581c10751 0x3c29943f38baa 0x2a7c1f983e508e2 0x169c2d28d790656) (w 0xfce2a486590cba 0x16862d38e5d1671 0x8142d289eb16fd 0x18c431985a11226)) (q (w 0x1b1428681af07e6 0x12fc31084cb05de 0xeb424484730a92 0x20c29882930cc6) (w 0x1a607c8068835f 0x4fc39b866706b5 0x25621f9c2590ede 0x16042c18bd908ba))) (q (q (w 0x3e407a8a3e88bb 0x117c0388185175e 0xb62265c38f0c7a 0x1efc17c8a2d182a) (w 0x163c2d385e5040a 0x143632c865d1a7e 0x1984366c21b0aa1 0x184431982050b4e)) (q (w 0x66c63c450d8a1a 0x18542c782d90bca 0x35e41a4865d0cc2 0x1c141b780f30a1a) (w 0x4fc2e9882708fa 0x20a4410881d0a12 0x146428b84e10996 0xe3c2d7841f061a)))))) (q (q (q (q (q (w 0x15ec12c845d16e2 0x12fc22f863d0d8a 0xa4c0418531035e 0x6be23984c48107) (w 0x367a186c3ad0912 0x11dc4c58de104ee 0x1e341c889df132a 0x117c10087150f1e)) (q (w 0x80628a80d91052 0xea40e1842910cd 0x28442b6856b00be 0x152431085fb024e) (w 0x198c1d6848908e6 0x20d2286c293061a 0x117c71f8e330bce 0x117c3ff88588bf7))) (q (q (w 0x1592362c57b01ba 0x367c02680630eae 0xb94084863f1d0e 0x9642bd80d90562) (w 0x134a026c5af071e 0x239c13b886f0eba 0x107c28c8517009a 0x1174362894b071e)) (q (w 0x17ec70a857b04b2 0xa4c31e845f0a1a 0x36441480d101ba 0x2b6c041404d8106) (w 0x208a026c04d097e 0x134e0268083886e 0x122423983651169 0x134c25f8663075a)))) (q (q (q (w 0x6121b2c293009a 0x145c25f882300d2 0x1ffc20f88b50a32 0xd9445b838f0aea) (w 0x22ac45c863d08be 0x384c149804d117a 0x10cc696404d809a 0x11d427584e31be2)) (q (w 0x373c0338b0680d3 0x14dc2898511045e 0x29a43c8806908ee 0x1f043e187c913be) (w 0x344220857b08be 0xa4e1e28956830b 0x10ce34483658d2e 0x1a5c269c80b12a1))) (q (q (w 0xcf42a0450d809a 0x2c8c3e587bf066e 0x20dc47c85419ac6 0x11040b382590af6) (w 0x15ec2a045fb8a2a 0x1506220851504b2 0x18fe2cb8a010d75 0x15043df89b51815)) (q (w 0x145412c857b1ac6 0x13ac2718cb70a83 0x18fa35dc8a713c2 0x1bfc57c463f8e1e) (w 0x376c1a1871905ae 0x42431f82070302 0x1aec44688e905ca 0x16d43878e31039e))))) (q (q (q (q (w 0x17ec2a085810b6e 0x1ffc4f084eb09c6 0x15ec31e88a70882 0x281a0e7c45f04b2) (w 0x10646ed8371186e 0xcf438e8ac7136a 0x1f2c3e087bf066e 0x9642bd85eb1646)) (q (w 0x5fc538829a8a83 0x15241b783b90a9e 0x4fc3f88c368bf7 0x10d42fd847d158e) (w 0x117c2bd863d0a82 0x17944e9829a8a83 0x321c2a7858f02fe 0x145c09f847d06de))) (q (q (w 0x215c18b85410a32 0x23fc12c857b0c7a 0x117c0e78549129a 0x277c02481d68a83) (w 0x1263bd87730e06 0xdd46ed85970729 0x11f450787c509ea 0xfcc39887351362)) (q (w 0x199c42b831706b6 0x66c024848f0a2e 0x16d42b5856d0712 0x18f42a485410b5a) (w 0x253447f82590af6 0x117c34b8433039e 0x18fc39387ca8093 0xd121cac2590bd6)))) (q (q (q (w 0x15061a18205050e 0x28042f284d106b5 0x1ce42a082070b2e 0x42427a83170e1e) (w 0x20cc4d8807705ca 0x145c47384cb027e 0x107c284850f0a32 0x2534024894b0b5e)) (q (w 0x117c0e788ff1112 0x15ec21986970c7a 0x60422a404984b2 0x165c1ec87510e8e) (w 0x13ac27180690b6a 0x6141008d0d0bda 0x9642bd863d08be 0x2f62034c4411052))) (q (q (w 0x14540348c0b0fda 0x2e12034c2590af6 0x4fe21a84190b6a 0xe241db8d1316b5) (w 0x298c3e2848f1a1a 0x1fe43f987f50e06 0x61612c857b186e 0x215a0e7c43b0779)) (q (w 0x143402480dd00d2 0x12602686970866 0x1a5c034c3551169 0x226a024c049009a) (w 0x2db44678849097e 0x1c0258049009b 0x12e2e78b7e8093 0x2712100c0490fad))))))) (q (q (q (q (q (q (w 0xede024820102e2 0xa6a219c1810529 0x261446c445587ce 0x285c4eb44cb8092) (w 0x35e42d28d3f0d06 0x18bc44e89cd0cb2 0x17344d144d18d1a 0x9d43f7861d0a46)) (q (w 0x13440b684fd0a02 0x152410089530d1a 0x25f4317845f11b2 0x169c72342018092) (w 0x23c413b816d0cb2 0x2604079850f1a02 0x1a3443085d30e0a 0x257c1c787d712a6))) (q (q (w 0x25a44be862f0402 0x25d42bd889d1216 0xedc46c88bf000e 0x11c2100c04908be) (w 0xa5a26ec0c509ba 0x1cc44da8a0f167e 0x2182271c35b0e5e 0x13740a944eb8092)) (q (w 0x9d43f7861d0a4a 0x11cc0b684fd0a02 0xc22284c45f0912 0xc261438a9f09ba) (w 0x1f1424783af1bf9 0x32ec3898719132a 0x8142068275199a 0x197c2c785a70612)))) (q (q (q (w 0x15ec22f848908e6 0x14ec32c450d8a92 0x149429087ef0b4a 0x11cc30e84dd02a6) (w 0x1b322dac1090a92 0x32ec195836f0b4e 0x14342da8275050e 0x152444e84890a12)) (q (w 0x138c084833308be 0x964275815d107a 0x132c3eb895312ea 0x236445f83b70402) (w 0x76a195c049000e 0x404381850980ce 0x4064d88b690ede 0x40427384f50e1d))) (q (q (w 0x1abc0ba8cb504f6 0x66c1038a010e12 0x18cc20682d9040a 0x42419586150c46) (w 0x138c1998337067a 0x117c44e890b12d2 0xac42aa857b027e 0x964275815d107a)) (q (w 0x1c4ba82010996 0x1241db88d9117e 0x11542d388ba8203 0x1802195c3330686) (w 0x333465a8a0f0cca 0x1be42db823289c7 0x81c0ed8a01194e 0x8bc102819b00ce))))) (q (q (q (q (w 0x9ec13c840d05b2 0x1374271830704ea 0xcac0ab81530126 0xdbc1b8870f02e6) (w 0x145c1f9810908fa 0x57441e81010a1e 0x18f4244847309d6 0x4fc44e890b12d2)) (q (w 0x15544ba82590af6 0x804265845f0a92 0x1c46c88bf076e 0xf9c14b40938092) (w 0x300a080c2770676 0xd6c0c087350b2e 0x376a0b9c25908aa 0x5cc50081811496))) (q (q (w 0xdc438783950772 0x107c28b83f308fa 0x23c4049895f0b5e 0x80409f84cb0202) (w 0x242c4b4863d08be 0xedc2bd825911b2 0x1c0248975117e 0x12446c81ab0127)) (q (w 0x80603c890c82e7 0x20aa117c0ff1355 0x26e04f809b048e 0x1c02119c03b17d9) (w 0xa04555432b8502 0xede170889e872b 0x24521f3c68d182d 0x20a4537436386c6)))) (q (q (q (w 0x115617186b687e7 0x285204ec2e70139 0x38ec52744cb8af6 0x13ae27b887a89c7) (w 0x373a1ccc3610731 0x17341a8436186c2 0x14362bf8d2a86a3 0x26a2dac0ff1941)) (q (w 0x189405a409b847e 0x174e30a8c12816b 0x4822c5c5750b15 0x15d420f41219c76) (w 0x17ee21a8af2883f 0x1e22300cbd91359 0xd7c004436386c6 0x18fe0bd8a088013))) (q (q (w 0xd922acc68d0ab1 0x12416f8413144e 0x20846e38a7886cb 0x59c420466582ce) (w 0x12ec260866792ae 0x314c62346af9252 0x814202865d0506 0x18bc2aa8e0114f2)) (q (w 0x382235bcd590d12 0x101432e828318a6 0x18bc4388a79040a 0xbfc10246bb8d12) (w 0x135c5768cab02f6 0x101432e850509aa 0x318c2e786890c5e 0x222453c46c58a92)))))) (q (q (q (q (q (w 0x352c23986c50cca 0x173c51382eb0d12 0x2d2a332c54918c6 0x29e44e6840509fa) (w 0x173c33284bb10fa 0x15243578c630b9a 0x1b1603888868ccb 0x5bc4bc82591535)) (q (w 0x2d6c2b5819b17fa 0x265437f8ca90712 0xeb436286d30dae 0x12fc14946cd8a92) (w 0x23d436682939082 0x1b36332845f08e6 0x1bfc6548a6d1535 0x1b1436986d7132a))) (q (q (w 0x156453c8b7c8daf 0x1aec12c86d71042 0x17342e784c50d6e 0x289c6a58c6305d6) (w 0x122423986cd0a92 0x156633283ad08be 0x29e44e684050de9 0xbac2e685cf098a)) (q (w 0x21a42a48a2718c6 0x19941d685591186 0x124244847306ca 0xd0c05d82d286cb) (w 0x2ca4154819301de 0x156614082df15fe 0x1a245d4834d1921 0x1562332c28105be)))) (q (q (q (w 0x9340798bab14f2 0xb7c452884100e2 0x2bfc0c985408ab3 0xe5451c8bab14f2) (w 0x229446186af0ab2 0xac416f866512c6 0xd94024845f08e6 0x219427789b08ab3)) (q (w 0x25c44ab8441065e 0xbac64789790af2 0x1abc22f86e11082 0x1abc3708841097e) (w 0x117c4b188c311ea 0x143c554432f9052 0x1abe25d8bcc8ccb 0x29e420246b78d66))) (q (q (w 0x14b4294834f1a76 0x270c3de882c8d77 0x289a35bc6b7105a 0xcbc35b86cd85d6) (w 0x1ade02483650ab2 0x122423985310989 0x2aa236bc119075a 0x1b5c47386f58a4e)) (q (w 0x1a8236bc8710d12 0x291451346658cca 0x17da36bc28f0dae 0x1c0636b845f0dc2) (w 0x2aa238ac6cd1069 0x1b3434488210d76 0x15e4344845f146e 0xcbc36b87010e2a))))) (q (q (q (q (w 0x211c27786648d77 0x12fc45a8c85117a 0x21a421b882305d6 0x1a2435b86bb116e) (w 0x117c1b28559065e 0xfd45eb432f8092 0x3ec1528bba86cb 0x1fe43058b0087eb)) (q (w 0x13be2d78c730e5a 0x320a2acc2eb191d 0x323c2cc816f0542 0x239a332c3ad08e6) (w 0x46418646b782ce 0x1aee34b8412861b 0x2562186ce81061a 0x11f41c4836116b6))) (q (q (w 0xafc5f18ca90336 0x145c4ef8999132a 0x1b8452986d50da6 0xc3419d80fb0d8a) (w 0x372a186c45f00e2 0x9c427182d51a86 0x1b3644482810212 0xccc53f812305a5)) (q (w 0x2ddc6b08c8d0ade 0x145464a85ad174e 0x1b342a482810cc6 0x1314269857b04b2) (w 0x48e1d6848908e6 0x20cc41a85e71075 0x1b360b188588bcf 0x1b4e269845f0ffe)))) (q (q (q (w 0x22241a28c81154d 0x179c269857b0da6 0x323c22f82810246 0x48e186828f148a) (w 0x48e0918df711cd 0xc3409180bd0d76 0x11cc2ac88948247 0x1aee0358d668bcf)) (q (w 0x32dc6b046d38876 0x1c0c57c46d58a2a 0x27c42d687f90ada 0x153c315818502fe) (w 0x152422f836f147e 0x3fc12c857b027e 0x61619d890301fa 0x277c1ad814508fd))) (q (q (w 0x19bc3fc87f10e6e 0x13d427386ba8daf 0x15ac1c484791586 0x3f40c286d70b5a) (w 0x152419d890301fe 0x61612c857b027e 0x26545f18047147d 0x1f2c3df87290e06)) (q (w 0x38e451f404788be 0x1be44cc899517c6 0x11c6fe83b903ba 0x152c2a7858f02fe) (w 0x9642bd845f06de 0x179405c85ea808f 0x51423f876b0f8a 0x1cc205cc35b0636)))))))) (q (q (q (q (q (q (q (w 0xafa05cc0b9187a 0x20421dcc7291596 0x1d4426583c10ee2 0x10a411a823d0772) (w 0x17c1d481c30842 0x15ac2b683890336 0x145c02380b90b5a 0x1b544a68857030a)) (q (w 0x134c2bd8259027e 0x117c244863d0a92 0xcec1588829075a 0xee609185e70cc6) (w 0x11e64a88c2d12b9 0x11fa27acc2d0d99 0x277c3df80b90c02 0x3f43d08a2d147e))) (q (q (w 0x16bc5de85650a2e 0x68c1c785b518d2 0x117427a894b0d77 0x11e412c857b027e) (w 0x117c31e85e70772 0xee6091833b1052 0x158c2708b330f41 0x18442a2836f134a)) (q (w 0x154c0d1838f0af2 0xbac15088350a9a 0x1994647859902de 0x48c18683ad08e6) (w 0x207222ec3b90d2e 0x12fc41b8829030a 0x76c055806c830b 0x2ac3fd44798e06)))) (q (q (q (w 0x27c23c87510996 0x78c0e183db0842 0x15ac0cd805f0752 0x207405c85ad0ada) (w 0x4fc0c28517008e 0x20dc41d857b04b2 0x152431084bf1a96 0xeb422f84890c7a)) (q (w 0xcec158830d1052 0x11741dc86970246 0x96409f86ba813f 0x20dc41d88350af6) (w 0x12fc19d882908be 0xee4298845d013e 0x27e186863d0246 0x22a416f82cf00d1))) (q (q (w 0x323c45e4069813e 0x2ae22f8515083e 0x208c1758c8f04dd 0x22d4152816701e6) (w 0xac404f86630912 0x27c21b406980d2 0x1a429880b98f02 0xbac4114069813e)) (q (w 0x1a445b80ab02ce 0xd9404f80b9013e 0x209a034c049065e 0x27e17682e30d6e) (w 0x1524742823b03dd 0x323c49488f5120a 0x313204fc09f144e 0xf442828a3507ca))))) (q (q (q (q (w 0x2f740c585a70aa6 0x13ec576834f1a7e 0x238431786890522 0xb8c46288f510e2) (w 0x27e04f845f08e6 0x27c31086890ccd 0x289c26089288157 0x113a04fc09f0156)) (q (w 0x27c055c6970a62 0x1a24328409f80d2 0x20942ae88328173 0x27c22f86b30247) (w 0x1afa0c2c06905da 0x143c5768333069e 0x255c444869d0c5e 0x2e422f8167119e))) (q (q (w 0x14c435789c48173 0x225c0124185830a 0x237449484bb12ae 0x117c04f8185144e) (w 0x6167408826813f 0x2142055c0ab0d65 0x27140b180ab0f7a 0x1df2055c0690156)) (q (w 0x210c39485850b06 0x117c13b869d1b0e 0x3ec15288290676 0x233c25d88c88523) (w 0x18f407d82a50522 0x2a442ab8834861b 0x1c843b985dd1532 0x117c41b8001026a)))) (q (q (q (w 0x9dc414833b0396 0xa9407e80ff0a2a 0x4d42608850826b 0x2ac18689c502c6) (w 0x232209ac069013e 0xc3409a88250982 0x9204fc09f0156 0x24a425d895702be)) (q (w 0x1a404f8cb105d2 0x9404e8840804b 0x27c65888a51252 0x1a5c514402580d2) (w 0xa941fa891b026b 0x22c541430d81f6 0x22617480610112 0x20b4030875b18b9))) (q (q (w 0x9418682e90112 0x96034809f0156 0x2261f381ad0d15 0x22447785750629) (w 0x1a2400084c50a62 0x122423988f511d6 0x1312044c119075a 0x122423980891d46)) (q (w 0x2162044c119075a 0x5742228027083a 0x20a407d83ad04ee 0x1a5c196862f01c2) (w 0x216a013c0890172 0x209a013c02702ba 0x201a044c2ed05c6 0x15d44b1808b821a)))))) (q (q (q (q (q (w 0x23d44bc88410002 0xeb424488a512e2 0x27e0448c8f144e 0x149c628853d1465) (w 0x15d441d868b0b32 0x1a2426285310de6 0xbb442088210c5e 0x2ae1d6848908e6)) (q (w 0x289c46e845707e1 0x27c22f80010156 0x27e0348025004e 0x20dc4b882ed144d) (w 0x1a40128027013e 0x27e34b84c4804f 0x1312055c2e31d01 0x122423980ab059e))) (q (q (w 0x3c2055c119075a 0x11f205cc6970cae 0x3ec22f824d0776 0x235c05c816e81c3) (w 0x2e42eb88a08173 0x240434b80e111a2 0x23ec4698005119e 0x2ac15882910676)) (q (w 0xeb422f84730c7a 0x323c26940ab8cc6 0x39cc00b808a8173 0xeb433186cd0117) (w 0x22c2b885750912 0x122426280b90aea 0x11cc1d680ab0112 0x13c4c540e18cc6)))) (q (q (q (w 0x12243b28995009f 0x3c647385150cc6 0x1fdc2f483570cdd 0x163c3bb8aa30f8a) (w 0xdbc1d88c8716be 0x110447480f108fa 0x239c2ba80650a2a 0x117c64780e111de)) (q (w 0x10fa032c0ab0112 0x2ac0328697097e 0x22c3ff895880cb 0x348c25f8965129a) (w 0x194000883711d6 0x198c1d6845f0912 0xbb409140658156 0x9c03280ab08be))) (q (q (w 0x20ea044c069004a 0x2cec68140e18aea 0x1bda078c45f082e 0xfac1ba86a50dd6) (w 0x3c44ac8d210ebe 0x3fc07e855b02fe 0x117c13b86dd02d2 0x145419d88290396)) (q (w 0x1fcc531804e81e3 0x234464a85ad0cde 0x122428a80f1009f 0x175c19d82b10cc6) (w 0xe1c01a83ea81e3 0x11cc6818a9706de 0x145c51f410d8a92 0x10645f18e391576))))) (q (q (q (q (w 0xec43898999132a 0x4340bf8a1b0532 0x2534467894b04ee 0x22405c857501e2) (w 0xcec05583ad08be 0x1a4012802700ca 0x14543f88c0a8113 0x160c469894d19be)) (q (w 0x117c04480010b0a 0x1a4012802700ca 0x321c18586ee8113 0x2e6239859902de) (w 0x1c74557840f0531 0x2e4450876f0e52 0x209441a82770a92 0x117c2448473053e))) (q (q (w 0x26c205cc6970cc6 0xdbc5118e9509c2 0xc2c14b8cbb0e36 0x209441d827702de) (w 0x15d41d6845f08e6 0x12fc41b80010172 0x2ac03280890d2e 0x1a401283ad004e)) (q (w 0x284094809e804f 0xba4030818f1452 0x941d6802700cb 0x96244847300d2) (w 0x2b7a013c3ff0cb1 0x14840484069804a 0x24601282608113 0x27e2a488e504e1)))) (q (q (q (w 0x140404489b30fdd 0x25d46ad869909fa 0x77c04f895f0aea 0x42404884bd124a) (w 0xdc034889d05c2 0x22601289690126 0x23c446c845f0e89 0x2b204fc0250112)) (q (w 0x210c48140ab8d32 0x12f403440ad8676 0x106450340b9813e 0x954127862b0c5a) (w 0x4044f4871306e2 0x218418b8ccd1976 0x2e407f89250aea 0x18f44be80ad01fa))) (q (q (w 0x14c44b480371216 0x9dc0b680ab12ea 0x117c46c808911e2 0x13440128093013e) (w 0x23c413b809f02da 0x9446c845f0112 0x24e01287d68113 0xb5448880e515b9)) (q (w 0x257c6b98a7909c6 0x2274248898101e6 0x2eb204fc2dd0502 0xa045c682a70326) (w 0x2ac6b98a788157 0x1a416e83951002 0x23c4044889d0d32 0x329a055c091004a))))))) (q (q (q (q (q (q (w 0x12f404840ad8876 0x7041b540b980d2 0x138c16a861d01ca 0xe542a488010ba6) (w 0x107c551895f0fee 0xa0444e845f013e 0xb744be80ab12ea 0x249404488f100d2)) (q (w 0x328a04fc0250172 0x39448681930686 0x29e415382a91222 0x27c28781090e72) (w 0x23c4140806905ba 0x27e0128089113a 0x393c0308a971b11 0x29e2055c549031e))) (q (q (w 0x114430785f90b8a 0x320c2a58197070e 0x3c62cc86990a92 0x4363b78b810ec9) (w 0x11f423d84e7147d 0xbc160810d01fa 0xe3c2bc81a30b6a 0x3c445f886112be)) (q (w 0x25a422f847313f2 0x27c19d8089113a 0x24405c892512fa 0x1a6012897500d2) (w 0x76a091cc3b0ac5 0x298c15a8abb0766 0x1fc43f987030012 0x28fc31589f10ff2)))) (q (q (q (w 0x240c07f80fd08be 0x1ac09840098676 0x6b621d86ab02db 0x51418d8c770e12) (w 0xbcc31585b710c2 0x26d41ad89f10cde 0x11f43b787650e6e 0x240c07e80ff0012)) (q (w 0xcec485896908be 0x24942bd8259027e 0x25f404f80b900d2 0x73c1ec4009804a) (w 0x1ac3b586b1165e 0x123451f8baf08fa 0x15ec22f80fd01fe 0x1dc0a2835a839f))) (q (q (w 0x26644ef872f08f6 0x10ec0b640778e42 0x1c240d68ca682db 0xd6c43081450636) (w 0x28fc23e876f0e6e 0xafc13e81a1033a 0x73c03b8be30576 0x117c31e80090a2e)) (q (w 0x14c419d890b12d2 0x96409f809f0122 0x2e449280690af6 0xb02004c02512fa) (w 0x107c0d18517039e 0x25a422f8009071e 0x4fc04f833b1216 0x2494034857b04b2))))) (q (q (q (q (w 0x26012897d0172 0x15ec1de86d30781 0x1844e8803c80ef 0x393c54b8387006a) (w 0x63c2ba895f0a92 0x1a400488bf006e 0x2494044896908e6 0x75a004c0250172)) (q (w 0x227437a403d8aee 0x24c4a980698d1a 0x2601280890012 0xeb42ba80ab12bd) (w 0x2455e8e0c804b 0x2a3c3058b4e8113 0x180423b409181f6 0x1d2456989df0f92))) (q (q (w 0x11c365843b1262 0x24e2608088808f 0xb94064810909c5 0x27e04480090092) (w 0x24740d1857709dd 0x2ae19d892304de 0x3cc055826f09e9 0x12246fb833b1206)) (q (w 0x9bc45b40ab8a2a 0x22a4152841f01e6 0x156405588af117a 0x117c24483c50a2a) (w 0x91456584928157 0x15b41c48b77048e 0x5fc0eb819b16b6 0x12242a486210142)))) (q (q (q (w 0x2864a8857b05d6 0x2e61c781a31479 0x28b437e80a11296 0x5043978733132a) (w 0x25442bd825910ae 0x255c473833b0ab2 0x27c055891b116a 0x117c04480930092)) (q (w 0x22044c0090192 0x22413040939d42 0x208406a88448113 0x5cc6778abc813f) (w 0x208a050c0890d12 0x2843eb40ab9b7e 0x15242e68c628143 0x5cc6778e0c828b))) (q (q (w 0x2844a986890012 0x2c9c41640898112 0x68651f80768143 0x6b634b841315f5) (w 0x73e0d185791741 0x240c2fd8517008d 0x152442f82590af6 0x1c40e7885901e2)) (q (w 0x3ec42d84bb0142 0x117c239863d01aa 0xcec04f88290a62 0x28625d882c808f) (w 0x140429e85cb1a75 0x153430889a509fa 0x5bc6478a790542 0x5420efc6970b32)))))) (q (q (q (q (q (w 0x14e4102813d0136 0x3024141828509fa 0x2aea126c697055a 0x2ddc12282471726) (w 0x66c5ad856d0712 0x2a2130c54903ae 0xd404d856d03c6 0x16b42188bc9001a)) (q (w 0x37f4119838714f2 0x153c54b824d0bca 0x1224130817f1bfe 0x20ec12c82b1051e) (w 0x15246a5847303be 0x240a119c6970c42 0x936414845f0b3e 0x3cc11980b91069))) (q (q (w 0x38e435686f1049a 0x28b44ef86fd0f8a 0x1cc43998735132a 0x15ec0a0813f0e5e) (w 0xeb40ef883b04b2 0x207406d80cf0142 0x2ac19d8047106e 0x6b4414809f1c1e)) (q (w 0x24064845f08e6 0x22425f80490112 0x1a5c04f86f4808f 0x240248047097e) (w 0x37446440478112 0x37442c404990a2 0x11c049409f91a2 0x27bc0938e4a8143)))) (q (q (q (w 0x1ce2055c5271832 0x2eb453c8d5b0a72 0xe544008b2b0552 0x2e644e82dd0502) (w 0x1ddc39487a510b9 0x167c4c041ad8ef6 0xbc2da810d035a 0x2e4478833b0346)) (q (w 0x15e41c780ab12fa 0x1664078895f10c2 0x32422f8473000e 0x227448589690012) (w 0x14c44e283ad117e 0x28408c80470112 0x11c0348088800f 0x1ce4287841e805f))) (q (q (w 0xaa41388a7912be 0xb7414081091656 0x18ac3c24069913a 0x145c24681a08157) (w 0x38e412680ab0cda 0x26544da89df14d2 0x50439787310e66 0x1a603488f10676)) (q (w 0x25f409f8861019e 0x9642bd8173005e 0x117c4e2800712ea 0x22429880090192) (w 0x11c45f890b12d2 0x2362003c0a10232 0x2682017c0090356 0x4fc03440ab9966))))) (q (q (q (q (w 0x117c25e89250af6 0x25f448589690192 0x25d445f82590d1a 0x5cc04480070d32) (w 0x11c43080cf0142 0xe5c6ef40078012 0x1a656d8008808f 0x289c49440898982)) (q (w 0xa7c3448e1c8143 0x2e600380690012 0x3c6034829f000d 0x5ce00480890091) (w 0x1a4244808b1c85 0x198c0048089000e 0x27e004809f0172 0x37404f857510bd))) (q (q (w 0x5cc07886950012 0x110464d8c0a813f 0x16044a689650a2a 0x5cc04f83d70afe) (w 0x3c434a80b9000e 0x33540b48816813f 0x5ce4a882a501e6 0x3cc096826f1a41)) (q (w 0x46424482a502d2 0x215c158866305da 0x1a540b980dd0aea 0x24064800705da) (w 0x160c121866a82e7 0x20d0c5850b02 0xcec02481a102e6 0x2e4078809f04ee)))) (q (q (q (w 0x1a4003800908be 0x22c46840498112 0x232469188d70aea 0x13a045c2ed144e) (w 0xcec64788d70aea 0x237428a808b118a 0x234c00288c9144e 0x12240448049119e)) (q (w 0x12fc003806905da 0xd24168404980d2 0x30a41408a790362 0x2406482e91c76) (w 0x2457d80070092 0xdfc03e8366809f 0x18663a88c700c2 0x2406482e91c76))) (q (q (w 0x282034c0070092 0x1a4416891b11b6 0x1c02482e9009e 0x13c1d68064809f) (w 0x1c024848908e6 0xba471d809c809f 0x1c239848900ca 0x13c02480090192)) (q (w 0x1260038049026a 0x2744750402f805e 0x1c0e58009009f 0x24a032c02f0092) (w 0x19403040698092 0x1c44e80090192 0x1860178049124a 0x19612a824f0e19))))))))) (q (q (q (q (q (q (q (q (w 0x1f602481ab0011 0x236400389f900d1 0x92034c04900fa 0x1a44ba802f009e) (w 0x72c004847300c2 0x1244b48007006e 0xf1c1fd8386800f 0x15246988c828013)) (q (w 0x394c55f8b0e804b 0xde17088de805f 0x12653c8be90409 0xb4430c8287161d) (w 0x3a12027c1b91442 0x16645d84061848a 0x30d2034c5490d2a 0x12c43b4407d8712))) (q (q (w 0x59c0ae88530113 0x20ca045c171000e 0x20bc2588093948e 0x1c045883d013b) (w 0x5ec0bc82d48117 0x2860ae8852813f 0x55a04fc09f04e1 0x3c629280b98132)) (q (w 0x4d62d283810aa1 0xb8c22a8e930319 0x8120b9c1b90aaa 0x644506417b846e) (w 0xda4404418d8a92 0x18448241a186da 0x288414382d880c3 0x184431187668357)))) (q (q (q (w 0x6400e836683bf 0x8ce1c2838107da 0xd4a001c1810005 0x6040ea417382e6) (w 0x8de2bd893083ab 0xe41482770005 0x90e28b84650921 0x20a435286c901c5)) (q (w 0x96412e880281c7 0xb840828e66849b 0x98604a80a6849f 0x9be4a984b30115) (w 0x9ba138c70d1835 0x5aa137c08b0972 0x9bc49a42918dd2 0x9bc49684bf000e))) (q (q (w 0x92137c08b000e 0x119c30e40258b32 0xb3e242854a856b 0x170c24289a70465) (w 0xbce2cc8c95190e 0x2d3c15e86090245 0xc363ed856e8247 0xc560be8d591119)) (q (w 0x246048860d0245 0x24218bc51f198d 0xc6e0d1809181f6 0x2460d1838f0121) (w 0x33ca197c64b1b0d 0x323c5028d330c22 0x2421a4c599134a 0xf6c1c340918af2))))) (q (q (q (q (w 0x57c41a435795c6 0xbec0a7436590b2 0x162c302841e86ff 0x3ac16e8e9a870b) (w 0x7741b78ae48767 0x96c0378a1d0bda 0x96e16e84e283bb 0xc321dcc0fd1b09)) (q (w 0x157a186c389091a 0x396a1ddc6090916 0x5f452843c782c6 0xe3c58d43d182ee) (w 0xf9e6ea80b287af 0x1c2435683b918b5 0x1f421f5c33512ce 0xadc2b240ed81da))) (q (q (w 0x39ea1f6ca2d158a 0xfc62d78a2d136a 0xaea0f5c23b03d5 0x8ee30683bb1876) (w 0x18821c8c3911bbd 0x18821ddc2e308aa 0xfd64cf82d70cee 0x20dc25281671299)) (q (w 0x103e4b4893f095a 0xbca20bca5b08f5 0x6744a742f38d2a 0x319220ec2b90833) (w 0x13a4071441f8b1e 0x20a43558b1d04a6 0x19ac2ed8c64886f 0x1c4c38e89b50fd6)))) (q (q (q (w 0x189413b82970202 0x1c7400182948203 0x358a21fc2770e52 0x15142a644458af6) (w 0x1e940eb856102fe 0xfdc2ca444f8dfe 0xc04135820488a3 0x3c404c8151180e)) (q (w 0xea2078c44904ca 0xb542e1849d16ea 0x70a0a8c56d0ade 0x9962b6856b00be) (w 0x13dc14b8a3b0c8d 0x2862135c32301ba 0x3082180c18306ea 0x1c69244558b4a))) (q (q (w 0x1c4a244579842 0x11e62ba8da888bb 0x122e18e830f194d 0x132e6f6805f1bdd) (w 0x772219c3210865 0x14541c241dd8886 0x12fc526892c89a3 0x1f641228d2689a7)) (q (w 0x1432273c1f7037a 0xd6a274c6290c4e 0xc6414b44f58632 0x141612c884e89f7) (w 0x26022acc6910825 0x3462232c4650a2e 0xd453b455b85c6 0xcbe13b832e8abb)))))) (q (q (q (q (q (w 0x7b41db80810341 0x68612782e10372 0x93e0bc817d0add 0x1304170c4b9070d) (w 0x153c2a684010022 0x208444e817d02ee 0x5e400b88908ac3 0x1db428d457182fa)) (q (w 0x5f40bb854c8a37 0x167e0688d8c8b17 0x16bc6cc8c671589 0x5dc24d45cb936a) (w 0x15342d5849b82fa 0x176e0bb854e8ba7 0x174a2eec1670ac1 0x175c0be817703f2))) (q (q (w 0xdc42c8898c82fb 0x16465a68ca883f3 0x22222e9c6351899 0x1eb22f3c5dd0962) (w 0x179c4408007094a 0x5c008801b02fa 0x4448685dd1112 0xea20bec0170036)) (q (w 0x57472d45e793fe 0x5f41ee83e307d2 0x17a42538d3a8bd3 0x5f41ee83e307d2) (w 0x17a41e38d648bd3 0x5f41ee83e307d2 0x17a62728644878f 0x17520fcc4f303f1)))) (q (q (q (w 0x17b62b7856b0482 0xd9c1b685d714e9 0x17ee0388d9a8bf3 0x29d2300ce4f0f15) (w 0xf741b685d70c7a 0x2432307c17d06ce 0xf8c1f48b4b096a 0x17e2325c17d07ba)) (q (w 0xfa41e3864b08ae 0x17e60be83e307ba 0x15d42bd86010f9d 0x18062fc817d06ce) (w 0x12c46b2815f003d 0x1e5c325c4b90fa2 0x18041478787000a 0xf741f183c71842))) (q (q (w 0x312a328c17d07d2 0x5f4328836906da 0xf741f1864a8caf 0x1c12325c17d07d2) (w 0x1f440798b09132e 0x1ffc3cd830513ba 0xe3c140845f0c02 0xf8c1e38c210bf2)) (q (w 0x19960be83e907ba 0x199e0ff83031921 0x19b614085271939 0x12fc33680ef1655) (w 0x3594333863b0d22 0x19443c587cf0cca 0xf1c32584570f2e 0xb7c1f183dd07d2))))) (q (q (q (q (w 0x5f41b582810c3a 0x32dc4dd40ef86da 0x17b2332c4ed0882 0x32243328d650ab2) (w 0xa0430e862301de 0xda41b3836d0bae 0x17e43cb860106d6 0xf1c32584570f32)) (q (w 0x5f41f183dd07d2 0x396a1b5c65701df 0x1e5c22b879909ee 0xf8c1ee83c70c96) (w 0x1da2acc17d07d2 0x3fc07e8a3f0e9a 0x32440f465788be 0x2dcc19985ad0d0e))) (q (q (w 0x144432b8b87039e 0x1a843cd850f0a26 0x117c1ae87870ffe 0xc6c69d82eb0346) (w 0x1e2c07787bb071e 0x18041b587cf0ca2 0xf1c610864b0f2e 0xfa41f183dd0bf2)) (q (w 0x34ec50f855902fa 0xdac3e7838f0636 0x19443c580ef0f76 0xf8c1e38c210c02) (w 0x17e40be83e907ba 0x1f546b88e5a81df 0x3084003879901de 0xfa41ee83e3078e)))) (q (q (q (w 0x12e404540ef82fa 0xf1c61080ef0f2e 0x5f41f483dd07c6 0x1f42077c60f0f32) (w 0x16bc441431b82ce 0x3be077890c86bb 0x18d431b802f0ad5 0x1a4c66385c10c22)) (q (w 0xad631a82b4805f 0x117c23b8a9308f1 0x66401983d486d7 0x29d42a5821f07fa) (w 0x333406e8a3087ab 0x264a2acc9df141e 0x38b22c8c45f0b22 0x19122fcca0f1336))) (q (q (w 0xc7c32246018c06 0x18de2f78c868c1f 0xf2325c59b0a95 0xe3c091403d84b2) (w 0x96427a41238346 0x195e0fb85d48ca3 0x312a332c0711855 0x106c2df466795ea)) (q (w 0xe6620a83988cdb 0xc9619285930c91 0x1c1a1bcc3ef06f1 0x18343bc4415886a) (w 0x47608e866f8c0e 0x82610582090535 0x3012105c54918c1 0x168c484468b8d26))))))) (q (q (q (q (q (q (w 0x1a3633a869e8b47 0x265435187c70929 0xcec427449581f6 0x1a8e2d68cd08d3b) (w 0x5aa2e9c3e50ba5 0x13ba352c1f50dca 0x13be2bb833b0346 0x12742738b771a4d)) (q (w 0x1ca43d1887e8d57 0x153c200855c8d5f 0x31fa2aec1910a9a 0x137418346b7972a) (w 0x1afe13e84188d77 0x19ac3fc86af0fe5 0x15b402f85e68d5f 0x1b2625d8549179e))) (q (q (w 0x15ac2b6805f03c5 0x2bac5a086c480bf 0x1b162268c6c83c7 0x1b2e6f684cb0751) (w 0x1b3632f85ef0cb9 0x11f2013c401004d 0xa60c383750052 0x982369c3711685)) (q (w 0xde41e0407980f2 0x91453543798786 0x1b5631786831a7e 0x16bc35786031705) (w 0x9142ea46d78676 0x1b862a488e48dbb 0x1ba601d8403070d 0x1bae50083f90e1d)))) (q (q (q (w 0x19ac32186450a32 0x26d43f58c37189e 0x1bbe31287130e3a 0x5ee17b821502f5) (w 0x1bce04282ed1c99 0x15b237ac39f1ba1 0xaa41638a210dba 0x31a37bc2810612)) (q (w 0x31e14082a90592 0x741d48bcb0ded 0x15bc16c842705ee 0x6c00a82810a92) (w 0x11b4234861303f6 0xb2623780c1017e 0xa0417b82c70551 0x16ac1cd801c8553))) (q (q (w 0x153420083870737 0x261c19382a10a9e 0x7ec00785490612 0x30423684690c26) (w 0xb242b6461388de 0x152405f86130552 0x745e583a88553 0xb642138b770222)) (q (w 0x18e400a856f0ada 0xaa430e8ac90606 0x7fc00d85490502 0x10041cd42c983f6) (w 0xa8c661854f0a9a 0x31c07380bb130e 0xbf431c83030592 0xaa430e83070c66))))) (q (q (q (q (w 0x31e140854903f6 0xab459a80e515bd 0x8140c9854d0446 0x6c1408549037a) (w 0x167436e42a9818e 0x814151867b0a9a 0x103416c82d50c3a 0x6c14080bb017e)) (q (w 0x15b42b78427018e 0xab205dc5490552 0x2fe0c9854d0446 0x2fc102810f0819) (w 0x152400d80c70176 0x330c55240bb8502 0x1f82063c19715e2 0xf94156820508e2))) (q (q (w 0x15341d48cc30b3a 0x88e006819715e2 0x1c8c36686550a95 0x10342ea8a790b32) (w 0x15bc2b6805d0746 0x352c14086f50382 0x1c3d642a38a92 0xa8e05d82a30f2e)) (q (w 0x2dfc2e883a90add 0x330c1568a79037a 0xa8c006819715e2 0x812151c2810a92) (w 0x2fc15685ab064e 0x153c2a68cc30706 0xda40cb8af10446 0x15ac5bf81790382)))) (q (q (q (w 0x2ec14085490ada 0x137453c8e6e8447 0x222c31785cf1442 0xa042a48d4b0546) (w 0x1bd41c342a38446 0x29d42a68197181e 0x187423883df0b56 0x2ec14085491592)) (q (w 0xa8e11185c10546 0xfc66186f506cd 0x15240c980bf0a9e 0x131a154c0bb0502) (w 0x15bc5ba82df05ba 0xa042a486f50382 0x17bc209890c8593 0x17b4309c54b0737))) (q (q (w 0xb241b483e306ce 0xa8c11180bb0a92 0xb7c26342a38552 0xa8c1ca8af1018e) (w 0xea2063c2810a92 0x15bc02e836915e2 0x31c0de85d1081a 0x88c05d82810a92)) (q (w 0x17bc209889c818f 0x5f444c854d0547 0x152411180c702ee 0x88e1e88570818f) (w 0x119c119864b0031 0x17416c83030c3a 0x81414085690752 0x88c2a48c1f18f6)))))) (q (q (q (q (q (w 0x2432164c5c3018e 0xd9a1e8c1c1032e 0xf422b4c54f141a 0x7042b485ef0826) (w 0x152405d82c90ade 0x303c2a580c70446 0xb242b781c10ad2 0x31c11180bb0a92)) (q (w 0xda40cb85688593 0x15242b6856b0382 0xf4606382230176 0x65c32ac0ef0f39) (w 0x120c2a746cd8ad2 0x288430e8193017e 0x103416c8b770cf6 0x1b340e0856f00ba))) (q (q (w 0x88c05d82810a92 0x184a111c3d1018e 0xb2437a8af106fa 0x152406383d10446) (w 0xe6c2b540c78176 0x65c60783690a96 0x152405d85690d9a 0x162c151856c8447)) (q (w 0x88c0bc817d1132 0xe946e841798a92 0xc9c2e185aa8447 0xe0c156854d0026) (w 0x15241b3803f181e 0xf1c1cd879c807f 0xfc2a7854b032e 0x6f4154820514aa)))) (q (q (q (w 0xa042b7856b049e 0x31c11181790176 0x193c2d5403f8a92 0x81430e81bd1396) (w 0xab40098a5508d6 0x153c2a68cc30706 0xa041548369032e 0x152411181790176)) (q (w 0x31c01f83a1073a 0x5dc24d8ce28177 0xfc1ce80bb0022 0x1524063822302f2) (w 0x2ee0be8898807f 0x31e31d83e50ba9 0x250a0bcc5030cbd 0x21520bec8b31b62))) (q (q (w 0xad400c424f82ba 0x1c41842a38b9a 0x1c45942a9905e 0x14fc32f42b59162) (w 0x2ac43a142c98cb6 0x19dc36a865b07fe 0xda62d2862f0cfa 0x11c409a8ab102f1)) (q (w 0x1b841b48573074a 0x152444582d91442 0x169431781c1007e 0xb240bc84c2826b) (w 0xb262d28c8282f3 0x5e6317840502f1 0x5e4558821b161d 0x15241d2839f0592))))) (q (q (q (q (w 0xa1c2b785a5007e 0x640e08549026a 0x4d402e856e826b 0xb6209ac1c10a92) (w 0x25420bcc61d0cf6 0x195210dc8b51a1a 0x37427542c9991a 0x8cc2a540dd8d72)) (q (w 0x62c0d5820486d3 0x27620d5cd030096 0x131c11981ab05e2 0xe941cf805d007e) (w 0x1ae442a41ab8382 0xbc649588cd128e 0x217c4a1845f1281 0x2dba1bec93312ee))) (q (q (w 0x18840bc86150586 0x12c43488c6308e2 0x2ec0e085490356 0x1954164805d074a) (w 0x340c6678c868357 0x132426281730466 0xe7c1d2803f0356 0x6ae32a82c900ba)) (q (w 0x6640fd813d13b5 0xb2402c805d007e 0x1524119854f0caa 0xb941fa8b748587) (w 0x25ea1cdc05d0382 0x9d449a88d91cd6 0x4d40e08d1b007e 0xe6c161805d0176)))) (q (q (q (w 0x4d632a82c90356 0x4d401b818b076d 0x2ec164805d0356 0x117449a40378caa) (w 0xda46738d02826b 0x321a161c5490466 0x1112164c4090806 0x1b45dc8b070e96)) (q (w 0x2a2036c82d1076 0x16b4411806d17ce 0x2ddc0ff863a80db 0x39e07380ec873b) (w 0x3b61ed83df0a5d 0x1664643872b195d 0x63c6618876873f 0x190a173c2e70a92))) (q (q (w 0x83618e835b041a 0x2ad21a0c34108f9 0xcec18f835b1392 0x3ec18882be874b) (w 0xc5405d431188be 0x39e07580e6862b 0xd721dbc57907ad 0xc8c06e435d8aea)) (q (w 0x9c62c0827081bb 0xfc2191c0bb1c8d 0x15e433243c78aea 0x3c629280f087a3) (w 0xc02091c5790245 0x2b942fc430181be 0x266c1b784751c56 0x2c4432a43d78632)))))))) (q (q (q (q (q (q (w 0x8d413243f18512 0xc5a1fac5fd0ada 0x1e5218bc6930c6a 0x16043638b790916) (w 0x8d42b644038b76 0x1952204c6111592 0x63c5cc445d8026 0xfd2241c5491c9e)) (q (w 0x15ac0cb818f0012 0x266438c830a92 0x3ec65483990921 0xa1c70882048733) (w 0x8ec5f943f58c32 0x149c017423b8676 0x130e5e3883e805f 0x131e2b685ad1b6d))) (q (q (w 0x113a264c5cf1591 0x68c12c86d70b1e 0x113e39285770b5e 0x2922261c4bf0985) (w 0x15dc3578607089e 0x113e19d81a30b5e 0x17ea1a8c66706a1 0x13ae22f87051352)) (q (w 0xede22f8b31076d 0x149628b8519147d 0x17b22b4c6910cfd 0xf7c23845738752) (w 0x185c68b8a75001e 0xa0416d88fc8b17 0x17ee144834485b7 0x5460dc81ef02a1)))) (q (q (q (w 0x25520f7c4c312f5 0x136a0f7c1ef1036 0x26c12283a900ba 0x223a122cb77084e) (w 0x312c1ed84db801a 0x312a2fec5490bda 0x31641f546138752 0xe5c07f86d087d7)) (q (w 0x1a3c2e086b68c2f 0x18d429486828c9f 0x11842318a3e8cbf 0x24da231c47f08f6) (w 0x118420a447b968e 0x2d6c03e8d028ccb 0x76c5ff819b02fe 0x1f60388a690dfa))) (q (q (w 0x2fba1d2c4f70749 0x48c305860d13aa 0x1545c88c4a8ccf 0x13b422f847680ab) (w 0x1e3c3028a868cfb 0x1ade0a286ca8c0b 0x1b3626e80c30c39 0x1f43e146d182a6)) (q (w 0x110464a85ad1a1a 0x34d236bc57b04b2 0x6821ddc3bb093a 0xd46ba41a18316) (w 0x99c10c83cb011a 0x62c0d081e91a32 0x6e469a805d009e 0x8145648a9e809f))))) (q (q (q (q (w 0x83428b8402811b 0x6862dc86251312 0x3082026c04d11b1 0x30821e5c4fd0a02) (w 0x31ea201c51f0a46 0x18d4341449d8a92 0x9f419f82f48def 0x13c030433f8c5a)) (q (w 0x13e0dc82d11a3a 0x1afa030c81f0099 0x170410542d184fe 0xfde1fb873e8c5b) (w 0x53a35fc72917c9 0x19520a7c153085a 0x132088c1150222 0x13b427841158766))) (q (q (w 0x10b600a8dbc8767 0x340c2a683810b55 0x28ec14d44f18a92 0x66427846fd98ca) (w 0x1c061cf834889e3 0x239c0c2c4bf0309 0x17fe02f85fe8e0f 0x34ba020c04111ed)) (q (w 0x16ac1c3854d032e 0x6fc1d483db14ea 0x9942b6856b03ee 0x1740ab41bf8a92) (w 0x2ddc36e8dbd048e 0x37dc3834715884e 0x393c1e984828e0f 0x1a438043d38a92)))) (q (q (q (w 0xfd40a8448385e6 0xb8c1a985f304da 0x291a0a8c549183e 0x134c417426d8972) (w 0x21922f9c26d07eb 0xdbc69c87f11aba 0xb9431085ef0a96 0x15246ac8c7f0b5a)) (q (w 0xfc026831901ba 0x21046378d5c8bdf 0x356463f85ad0bde 0xfc02683190a92) (w 0x37440e45ef89da 0xfc2f9804d0e47 0x2152393c1ef02ce 0x3742f78727095a))) (q (q (w 0x1340f781670be6 0x1b5c45945ef807e 0xf5e1eb8b1e8be7 0x20b422287170f82) (w 0x20bc27682590632 0x1cae34f86208e4f 0x9b426282e50736 0xe6e2f78531191a)) (q (w 0x188416986770d3d 0x31fc29882e5020a 0x1312082c2890a92 0xe6c32a810504da) (w 0x5ca082c5ef0a62 0xb0c00e41739416 0x2a540638635028a 0x13c40fd81f70a92)))))) (q (q (q (w 0x187c37b426d807e 0xb0e1a689d90a52 0xe8c02e8b770356 0x9b432a81c1191a) (w 0x46426284f103ee 0x14c401f8173020a 0x4162f7854918fe 0x6ae31a846f1955)) (q (w 0x2340cc80c11afd 0x321c68185a91442 0x12c0d5801d06f6 0xa2401f8549028a) (w 0xe6e2d58d2e8357 0x15bc215842f14b9 0x162c20683c90baa 0x152463f80c1018a))) (q (q (w 0xd4c31084b50512 0xfc29885ef0d3e 0x17b41ed839a8183 0x187431d839d03f6) (w 0x152463f803f0182 0x17bc34f83530512 0xf2453a40c18a62 0x3041f283df0bda)) (q (w 0x41437a86550356 0x3062f780bb0a92 0x5e433c80870941 0x187444783db0baa) (w 0x1954144846d081a 0x12a425182230222 0x17bc2a48c7f0182 0x10f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,761166618121920597),(1,421967749017621098016838501415330152333316),(2,6235476935654773530676),(3,16979255381),(4,72846562344937013403631797),(5,1769950938648330244),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(18,9335137995813507465384),(19,1153060609606656197),(20,841887481435206282696890613797),(23,9408924972110761500834),(27,631421964108098477983595118724),(30,10920981455021548027940),(31,15503646901),(32,72846082621492610465308837),(35,255041944849045820856086970372),(36,77380587498728999716487330),(37,140203236188335),(38,1474612),(39,72544072401402752992092322),(40,9187564017384837595190),(42,571996610354788228586070671497),(47,8781690634856899723441),(48,1148555906038005812),(50,1842034377115516977),(52,76473745654668519936524456),(54,21925189782162931568489490078293553299195324579864),(59,3657476037802967013552518815928230494878187526),(60,936832844864520327),(62,127247965378616271093178393),(65,11275534376),(67,9298280536462704279649),(68,136903492632601),(69,16979787863),(70,77077359874610465344946338),(72,3800421132487614603289),(73,15033630744),(77,8523413693230765957263),(78,136899398893592),(79,1040432681274671254),(80,14227767321),(85,7748766872050630666602952947908646),(86,172882219891447854267765631997890252881964),(89,1992356458997481521156),(90,314474552378751811843661570103),(91,1270064574820999191),(92,999912929481638033),(93,1966243),(94,1121520014487633944),(95,1017913033534840980),(97,100067639189659),(99,76776087835077566113726638),(105,116551789518869),(110,68725181423645),(112,8855121760255218360344),(113,25388475337673277540712452),(115,959366236432547864),(118,1144037465621446861),(119,80273342496881),(120,72846082598948770449334408),(128,314474553079592963810383011860),(133,12544348973408069525524),(134,103064763508823717417771046),(138,959367336816746548),(142,563009332753899549),(144,7047484998006234005652),(145,31133049917338539434254358),(152,257519336601526065335468851208),(154,139104865665236),(159,38387564205347329960124464),(160,1441185968840482837),(162,140204444541135),(167,113812205420694),(168,9187564047624696160425),(182,18777455038867376406279992088407121925),(183,9335174030109628235964),(184,2031641),(185,75264155684703896891482281),(186,26643054691),(189,105016045478050),(190,732933046702085125956226564104),(194,136904298643510),(195,1315079681447600132),(196,529900603873446858035872211110),(198,127007888580741),(204,810742502202318980),(207,2150190453584585897409895756611588),(208,4259959615288764853432949037710638348119851070),(214,103669226418631032005124134),(215,1008923977698181205),(223,5111761503278687556086030524661928),(225,819750800968704134),(226,1035927981531660455),(227,1035923583082487942),(228,1035927981531652230),(231,255041945254959779763485745174),(234,89462466222551896017911816),(238,911223011752229737491532685329),(239,14094443002825301549118),(241,2535516627715661598327391855517716),(242,1121523314164293758),(245,8818331890087829471368),(247,2064508),(250,1769972931565568044),(252,114860497212371975625351241),(254,123151745261621),(256,9150274191577006022788),(257,15384967400829514850329),(258,102266259734690),(260,1387137825576951828),(261,136905171460222),(262,14020966716627682312237),(263,11363685274753373192237),(267,16912982196),(269,911196412728114770315634802768),(270,98967322140813),(276,10330361342607443001351),(277,14094753694022032130095),(279,26297162171439285639913479),(280,128453054316015210472013865),(281,119861063303365),(283,99136086532888357612363801),(284,72543223797123918272233608),(285,2576138397908276694651119686049814),(289,1540300897656692758),(290,5152326322788222405887375858794695),(294,92368641335345),(295,14362001433),(297,119688268305299409180672066),(301,824258247879999636),(304,936828446482432135),(306,8781690634856698331304),(309,37783433354946639397535773),(310,41875732781499619960465120700201590916),(311,16979329111),(312,33854018585804027250196524),(313,8523413693230765883529),(326,837769598330101906),(328,1842025026031910928),(329,139654687866904),(335,140754199847065),(337,631421661876679606973020651655),(338,4685909891720541560854),(340,1139528367697231896),(345,9408924968812025708689),(346,1139528367697362984),(352,2109625640725028670359478737354774),(353,9408960994307892101270),(356,15503827085),(359,129757540491477),(360,262463237633895815541051154436),(365,824258248953725061),(368,9187397392995724763268),(371,623994626103814075095060914329),(376,9298122900030184144946),(377,9335174030110903410785),(378,126035017979635242799349786),(384,25692699261630871540932613),(386,140200014946457),(387,124258908332187),(388,619038331847659695132846284983),(390,767592648161374726387134816306),(392,26297272838396777641328665),(393,14020088505352482938909),(394,140204443983974),(395,1148550411634614491),(397,684627416702812257),(401,9445881515600564813974),(402,14020088508101261893661),(404,770030744179842629739735072788),(405,959367338091946117),(406,17046683673),(407,26296424243129542303227924),(408,124258572869796),(415,15385156547615750807578),(416,25692699239116721896062996),(417,105015642783906),(418,1121500773102272665),(420,9445872513350387859624),(424,72241841135663475529793704),(425,140754199961769),(426,11275083816),(427,626465972009562487986287083652),(430,108203546837467422681391177),(432,262470492369558262365773406226),(433,462804790350056340991316879557594156417028),(434,126454038577249),(435,887298196832829572),(436,1062973771504853198),(437,279805582112943788293202976836),(438,124804368744580),(443,13422567496),(444,812186592599899355134134648836),(446,76171182036763894597722162),(447,855787845599805582),(450,4685981958111276752969),(451,954875284611965060),(454,13208377720165357969481),(456,215423632351545000857203523588),(458,100617461899397),(460,465523892287816603229916375061739807645702),(461,76171182090802696644034728),(462,76776087835077566113988807),(463,9335137995815655211208),(466,4686035991408582983709),(467,1035945575865450695),(468,963883583378350214),(469,2535563671855448907461402672087084),(473,116556621946973),(475,255041945365640247503338283028),(476,14647106643980540108804),(477,9408961000907109490857),(482,17046683745),(483,124826276857168573095288894),(485,9335065932723589333078),(486,1121519466946756632),(488,89464311009554755215458329),(489,636377351706840179717816262788),(490,5111761499650803220531328954204325),(491,126035128795221417840254997),(492,15053020595190753755202),(494,923326993851793540),(496,1121496369216421942),(497,932334193106534532),(499,6003850750531335441474915779387398),(500,986377388634980484),(501,421967749342211455522458759613479662010372),(502,1022571721747150195295640870967),(504,72544072477963946724499590),(505,15717068780756244143063044),(506,136903425425432),(507,4132561604457372418052),(513,9408852910117939150934),(514,1148557009912176828),(516,77078282337941328869294242),(519,876630),(520,13577312602189103489072),(521,140754199961781),(522,20605326109423714648438051064108302364),(523,102770058275970783923052564),(524,2150098843603716459575852614696964),(526,421967748591700400767235875257951832915972),(527,1711498158918287413),(534,1121520016099434643),(537,11363757328498919055401),(539,20771337599837721755763337266649415684),(543,589386673542727774707744133008072867201028),(546,111225344864155832655675433),(547,2271892347914856037619194541916176),(551,572019281995685929),(552,1639371844329447468),(554,9335119974269850337366),(555,9335034403677772824780),(558,8855419053362740609158),(561,841831266642862133021270769670),(562,12618144960200965808201),(568,981902380739747986),(572,99136086636478846428848196),(573,1135023662652203101),(577,633901773859769369266878742625),(579,4686035991410394767380),(581,2576175536713622981926657091674158),(586,124830114288837714772418585),(589,1679523),(590,132506654777517),(597,1144051209650290712),(603,5637734424),(609,138555177050236),(611,115460939186863923771949111),(612,9408970012505484394658),(613,140203907670151),(614,591805162583386717836973244549),(615,1531276106215890964),(616,4685981958111478079561),(617,136903425990740),(621,76171182090807096301387911),(622,117661972979867),(623,9408852908469007302810),(625,828762948898046100),(627,1040432681274695830),(628,37783470270965980770877486),(629,255041945365640239257001074710),(631,4685981958111276490793),(634,1441220604396478512),(637,1387177408264028180),(642,38388006967746290587762729),(643,138553499295956),(644,89464347903039054343880711),(646,309519165997544756919495245870),(653,262472306053458114634320543810),(654,311992929976338370547801489474),(658,2576128491667288976621953020477446),(661,1711436585126027349),(665,626465972009548977187404972164),(672,9187302803108221173913),(675,27381252195),(684,1878047778421514269),(685,9187518980837935972488),(686,9298240001317346287749),(688,1335320),(691,4612235505416387600413),(692,1148555360644898999),(696,127007955943587),(697,628946084029563750630406291590),(707,38388006882169101574660118),(708,4686035996358532849689),(710,115758705980227952252215369),(712,26297272838395678129823769),(714,1639371844329504812),(715,37480722203628425615786028),(719,14647097636781151133702),(720,1153060607996166317),(721,9445818445962918887597),(725,1135039063399170220),(730,31435871731117794429165575),(734,13503521126143398363182),(735,13503584177088541343790),(740,1153061708514443439),(741,562177046109385386655877040620124123095110),(745,9445881515601102094555),(746,1144046262788145326),(748,33853944816841031409844268),(749,15168209059),(750,1335393),(755,77379554481079015668506758),(756,14020088513048997437500),(758,9372026980363782439110),(759,9298280541963484061793),(761,5050891984291145745601386200506393),(762,626465972009548977187404972167),(763,15435874329),(764,15385147558008749203492),(765,1121500773102067859),(766,5152356033651396646854040734843048),(767,633898146676437117014570901686),(768,1711436584522055740),(770,1589839394113216572),(775,1711436586065559581),(777,571996610354788228586070671494),(779,257522661627167870578587910151),(790,1148554810352263294),(795,1157557611426275524),(797,1144052860663316666),(799,77077913330979720920457388),(805,132506319429828),(807,9408961006405741428833),(808,11806479219254102499369),(810,131951194325124),(811,1144046262788145325),(815,140754602909886),(818,168798831488399070399820055888035888775196),(819,257522661221276443965124845590),(822,13503584177088541483054),(823,4612172453919945285661),(824,1121522761320939592),(830,12544348973408069525572),(831,1153061709118447799),(834,1153061708514320574),(837,9408924972110761820336),(838,9482761492950243082463),(846,38388006967746290453504048),(848,279805582297442758076450619465),(849,1153061707440439407),(850,262472304688200871703109369872),(851,124824616366432827151122451),(852,16711753825),(853,628946084029514202786691473574),(854,1823994134176776196),(855,314473646274736963220564008998),(856,1842008532686258180),(857,1835033),(858,15385147558008749203476),(859,9408961006405741625544),(860,562996686222671901),(861,1017931177758515355),(862,4686035998007800537158),(863,1950104272545177622),(865,77380144848953566018568360),(866,1153054009516957872),(867,14352044320389790793794),(868,77380440005868694546383062),(869,9408924972110023606472),(870,75566202618122520841584795),(871,14056927951404959334448),(872,5071162016913953747814120932409494),(873,12544222866021097775177),(874,9445881522747390787746),(875,75264155175732809044402201),(876,3514649),(877,3547417),(878,1144046262788145343),(879,3219739),(880,139103724478633),(881,3350811),(884,116561655931021),(885,2576135922632292076293463875248172),(886,16643792921),(887,6267579042081335271672296522612780),(889,9187564009137426866321),(890,1040455772226904199),(891,1153061707239350462),(894,37783433354932895502073876),(895,3481897),(896,633901773859769369269026488488),(897,3547433),(898,12618036865013211799574),(899,16711598134),(900,1783483730447679532),(901,1819512527466643500),(902,1842030525603495980),(903,14942340130748496445506),(906,76775977105072977260298439),(907,4612100396326377136148),(910,3547445),(911,1153054011731583152),(913,684615868541739032),(915,35228598746592556010113847225970139160),(916,3547447),(917,9372081033455855206584),(923,3547457),(925,1265559329550417942),(926,1035927981732978822),(935,12138426031493557567526),(938,26374619235),(940,138554573168781),(942,3800421137435417001991),(944,210015244632123),(948,15033171993),(959,3252585),(969,900800198816596040),(971,954843394345042004),(972,1134987379439861884),(973,1143994578694602878),(975,4169450589554852831249),(978,3481959),(982,963850593599782998),(989,819735405523927094),(998,1860053722890649650),(999,1035908187637710950),(1000,684627416702812184),(1001,1008886589873487968),(1003,2031713),(1006,38386604889072259125649433),(1009,51177427936563469212387987541813526534),(1015,136354073264332),(1026,89464347903039054343880729),(1029,16107044961),(1044,67),(1063,38388006967746290587762736),(1081,591805162583386717836973244550),(1084,1153054011731747021),(1095,76171182090807096301387908),(1096,8523413693230765883526),(1105,1396163716931960851),(1110,15385147574503101579341),(1120,38388006895679902000422967),(1125,10957834394281592782856),(1130,1396149973305188390),(1137,257513593650417505646485487624),(1142,1531292598890307652),(1145,1148554806459515033),(1154,130857387352233),(1158,136349240836228),(1159,9445854485203150176280),(1160,846777897163571333),(1197,1441214007326769193),(1203,1819512527802261548),(1205,10330568516986596392967),(1206,14362091606),(1207,1441220607819104301),(1209,103374594950219900188172295),(1215,4612068869479382556701),(1216,12618036868861838114889),(1217,12618036870511105556559),(1220,1720444885033271358),(1221,1540282755446382614),(1223,115465033918152339079282710),(1224,11363577188362718978073),(1225,11363577188362450542617),(1226,3383639),(1228,3383607),(1229,3416445),(1239,1148557009912430812),(1240,1531274456680013844),(1242,3383679),(1243,38388006895682650913603639),(1244,954847243776589908),(1248,10268442696),(1250,6443040792),(1260,1148519072331514006),(1262,1148519072331612310),(1263,3416405),(1265,139104396001476),(1266,12101532538946816909380),(1267,3449173),(1270,101715093651496),(1272,1720444884831944759),(1273,3137857),(1274,14020088513050473570349),(1275,689132662241525788),(1278,11363577185613537116185),(1281,1116976830227316788),(1283,262470492037476332793191841836),(1286,124259109470341),(1287,3416373),(1289,1121496373041627190),(1296,1148522920622260386),(1297,3514709),(1298,1391659019605147668),(1299,140204713124024),(1300,140754199945385),(1301,45943793214225388021391384),(1302,3383655),(1303,9335052421375286984858),(1311,262470492295739760873408970758),(1312,38388006873147058443141158),(1313,8855455092055700259016),(1315,10201341976),(1316,1396185707164614694),(1318,14227873876),(1323,4686035991410395086877),(1324,83572548182040),(1327,2271904730338006202848682145497134),(1329,3449175),(1330,38388006850642805812437047),(1331,1724930340168548422),(1334,15502729255),(1337,421967749342159458715783104809592705564676),(1338,1135039062660972740),(1340,1139514621721690274),(1341,732948758678933967724783665156),(1342,15033630816),(1344,828746454143238153),(1346,8818399452329718177942),(1348,4868370109736605151514842136494226),(1349,9298240001319292731525),(1350,1387141674270367780),(1355,139103389196452),(1356,1396149973036736550),(1357,89464679944432381115809817),(1358,83571272818712),(1359,1126024165750956215),(1361,3514711),(1362,828761849185075333),(1367,1396185707164639270),(1369,132504910110884),(1370,1711437685778513980),(1371,11363757346091440709657),(1372,37783433354950489835978772),(1373,1540282755446382662),(1374,1245281),(1376,1153054011731607725),(1378,124825649627337670324174870),(1379,15384967400829514850324),(1380,1148555905367113890),(1383,12544348967910376710164),(1384,1711436586065731629),(1385,3514697),(1386,257515709381291302889053274120),(1387,9482775003198496850098),(1389,98966247743509),(1391,2031768),(1392,114860497212360430753120276),(1393,9335070422577039343748),(1396,38386973855493776128655380),(1397,12544348967910376710169),(1399,815249950523097250),(1403,277331515939624790701357154348),(1406,1531305793096949828),(1409,16912982191),(1410,1040433780048076967),(1413,49185168260547003370912154196027711524),(1414,1711498158918287452),(1417,1121496924677243028),(1418,563000536660877337),(1419,563003285439946777),(1420,1008890439305035872),(1422,14610298737421724516418),(1423,15385147558010427047996),(1424,12544348966810663755796),(1431,3481929),(1436,139103388934308),(1438,127005875380399),(1442,314474553079782138635239276582),(1444,487301963811353665401371977905545115148292),(1448,136905372737720),(1449,4686035998005652791334),(1450,140203706245310),(1451,6267479994787901047274306755829780),(1453,15503769766),(1456,1117019159009239113),(1457,1121513419029667974),(1459,16711868513),(1461,999903581216817175),(1463,1153061709118447806),(1467,1144046262788087982),(1469,945894393560867997995703517246),(1471,130857387352239),(1475,31133234447846165530722324),(1476,15385147574503235821645),(1477,124257968619629),(1479,12544902944752088555602),(1482,1153061708313157822),(1483,1022420481855627428),(1485,9187302805307244429465),(1486,1022418282630906004),(1487,8523224525002509566087),(1489,108202919607636519171989542),(1490,936845489248206983),(1493,828762948898250902),(1497,462799306899207946952516221462738133770261),(1498,810742502202318983),(1499,1080961229026295973),(1503,38388006850642804537008148),(1504,38388006850642804537008153),(1505,116558434312327),(1506,1400689311288770615),(1510,13422362649),(1511,15973802182),(1512,1720444885033402430),(1513,138551887462461),(1514,93701196901639459355156502),(1517,138004548583588),(1518,9445881505701738938530),(1521,1396163717401862163),(1525,999903580948406407),(1527,108202698242201285109932073),(1528,15385147558008279416877),(1530,208915598762076),(1531,208915598639163),(1532,1711436584052023325),(1536,126035202730823649019469874),(1541,210015244607582),(1542,1071983720075550921),(1543,108312969494662),(1544,10920940888539839766533),(1550,1819512527466668073),(1551,1085494518957400239),(1552,981902380337037398),(1553,1148548762098712766),(1554,8782753830911025701930268279209992),(1555,140200551743650),(1559,4685743240939995267094),(1561,1153060609002537147),(1564,9408961006405741690977),(1565,2941239),(1567,1535794549719973938),(1573,8523413684433464918150),(1574,77380661420845722727334094),(1578,1144046262788169902),(1579,12544348966810663755801),(1580,1396172513025081391),(1583,1121528813467394217),(1585,1148554810150936802),(1586,1711436586065690677),(1592,131404995559591),(1597,132506319233197),(1599,1121527164602957921),(1600,1121496924476006553),(1602,140204444623032),(1603,15839584452),(1605,15385624957713340080188),(1606,127006882062471),(1607,139104932995256),(1608,69520245219352135872135336),(1610,136905171460193),(1611,272378244514564324466885181462),(1620,12617964804669589348377),(1621,137454457340082),(1622,1387141674270367764),(1625,13208422760010325221414),(1626,36875853429412795251048468),(1628,950360688592978068),(1632,9445818456959444811921),(1633,1017930077441392789),(1635,9445881521099398504670),(1636,9445881514501254799550),(1637,9445881516150522241214),(1644,75566387103578757971460242),(1645,1720444885033271351),(1646,138551150084251),(1647,15385134050509878386741),(1653,1396185707164614678),(1654,1396185707164639254),(1655,140754199945369),(1656,1148555910400819431),(1658,1616862088905768998),(1660,14093884498192760496183),(1663,1153061707440685264),(1664,140204712927415),(1665,15503753380),(1667,11437553330685045284889),(1668,13577312605488242302993),(1669,1135039063399170237),(1670,13577312605488242360361),(1672,17614218290707897049534109230584750124),(1674,1017921280006226052),(1679,15089819494550180372486),(1681,1139547611097129129),(1684,1144046262788145329),(1686,2150158272886700134584118252052486),(1687,1062973768954380456),(1689,9335174030110164943016),(1690,127006882062505),(1691,15237573608719084118071),(1692,15385147560759206117436),(1693,981897982155882520),(1698,131957436235919),(1700,138548666146840),(1701,139103388999853),(1706,68310360011387797246804053),(1707,140204444491960),(1708,1148554810352263394),(1709,1139548160853287132),(1714,1008926177124515936),(1716,1022632168259496368033604354070),(1720,562997787881807901),(1722,129755526832261),(1726,119687567288493311217205314),(1728,77078245444448234050519202),(1733,8707881132868618485957),(1735,130857387704359),(1736,130857387704455),(1739,11437445230550093045801),(1740,14093884498193834369086),(1749,115465033918169381509677135),(1750,1148550411231920273),(1753,8191336262859966857351),(1754,8191336257911895941255),(1755,1720444884832075831),(1756,1010196854899861889354893475906),(1757,13577312604388730732561),(1758,1121520016099434630),(1766,14905446623357811671084),(1771,227056332455986),(1773,1387137825308483604),(1774,89464532510089730620424200),(1777,83568588398613),(1781,7305658333200229924999),(1783,140203907670182),(1784,99135754523020228232028167),(1785,108202919607636518030991401),(1787,12214607926),(1805,1143983580289343509),(1813,1711436585126035509),(1814,114859316620739711664037924),(1816,1819512527668027438),(1817,8264952076524132671509),(1819,9663905817),(1820,12617964804669790674951),(1824,819701865049923605),(1833,1085469776657326242),(1839,77380587633858429484122274),(1840,684615869078872088),(1850,14093884496544566591535),(1856,12214255641),(1859,828746454143139861),(1860,8195039380925048233427537897537589),(1877,824241753930367004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2599273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125c169861f0d05 0x2b24510861b0932 0x3062a4804b011a 0x3164bb8b171265) (w 0x91c1c4816700d9 0x12b406085d50bda 0x290c16480bb18fe 0x17bc2a4853107b6)) (q (w 0x6440198c870b52 0x1b604383831a06 0x11c425c816714b1 0x321c2d485ed011a) (w 0xea42b781bd0706 0x2ec2a4800d07b6 0x3c03683df0bde 0x6f45db80af010e))) (q (q (w 0xcc03683a90ade 0xe0c5218d030322 0x14c42a483db0592 0x1b6043800d0bde) (w 0x14c42178a43015d 0x116a082c54918fe 0x41405441118846 0x14c42a48c7f0222)) (q (w 0x316062883a820b 0x59c0f787271045 0x2a2c63f85ad018a 0x29d460780350ab6) (w 0x3c2f7854900da 0xfc0268087001a 0x24641268444818b 0x11dc22f89431166)))) (q (q (q (w 0x38ac3e087e513ce 0x134c18c84ed1a72 0x41406284ad03de 0x156c2c785ab0432) (w 0x303c01a803b0a9a 0x1b453a8a8b06de 0x31fc2d6803f009a 0x3400785ef0a92)) (q (w 0x2c5c391403b810e 0x59c417406d809a 0x130425a81ef00da 0x1aaa01dc03f0076) (w 0x6e469a81730776 0xd5a036c54905c6 0x139c59c85d5032a 0x289c0368109013e))) (q (q (w 0xfc55e82e50982 0x1c1c01d854918fe 0x1b42f98918810f 0xec04588311286) (w 0x21c25c84b50946 0x348c24140878e0e 0xfc01d80870d2a 0x940b7403b8e0e)) (q (w 0x245a012c03f1a46 0x22c4499880d0f3e 0xf6c0068572810f 0x340c53a821f0332) (w 0x215a04fc549190e 0x41649680c581ba 0x31942bd807d0fc9 0x246c4aa862504b2))))) (q (q (q (q (w 0x255c45a89511066 0x189437e4111894a 0x134256811082df 0xfc64384a90b1e) (w 0x5ce0b288108223 0x12944198a430152 0x81459e8b7f048e 0x4c318846b153e)) (q (w 0x12b405d85490b4a 0x66401984a9043a 0x340c01f8c87043e 0x127c16c41798742) (w 0x23451081e50c36 0x5e408886630096 0x340c10f80bb0a92 0x5cc4194111990e))) (q (q (w 0x315421780a9094a 0x6f45db80c10bda 0xcc088856f0ad6 0x340c10e821f0332) (w 0x2ec01f8549190e 0xe0c0094033895a 0x15ec4658a9a8183 0x20cc48d825900e2)) (q (w 0xe2425288b512a2 0x30342b6856b0336 0xcc1b784ad0a92 0x118420a821a8223) (w 0x2b1c23e847f0632 0x23fc3a489df0ab2 0x254445a857b01b2 0x11fc18c866482e7)))) (q (q (q (w 0x1bec4ef8ac708fa 0x15bc0cd8a9b02ba 0x5cc11b83c10712 0x1c42bd807d0f86) (w 0x24b448d825901b2 0x23fc45a89511066 0x152425284a90946 0xcc1b781110b5a)) (q (w 0x13424484ad081e 0xce383803b007e 0x163c088c60718c9 0x1c743f4854d052e) (w 0xd043b78a2302fe 0xc6406c845f08fa 0xb34165815682e7 0x11c431d861d02f3))) (q (q (w 0xe1c1cd800f03f6 0xf6c1f28429084a 0x12c425d8dbd013e 0x15b40e0856b007e) (w 0x7ec31d41ab8a92 0xf94240839b1956 0x12d45b1809f07b6 0x188416281050a92)) (q (w 0xfc02681ab0d3e 0x15242b681c10ad6 0x6e626189548357 0x32aa0e0c4271b79) (w 0x3c063847102f2 0x10bc1cd888f03f6 0x6f41ed83e50856 0xfc2a4856f0bda)))))) (q (q (q (q (q (w 0xe6a0bcc4bb0962 0x2ddc0fb8d2f0802 0x152425d809f02f2 0x8e44084179807e) (w 0xff404f8165079e 0x34bc1cd87590802 0x7962a48b7703ee 0x31c49684810c39)) (q (w 0xe6c1b781fb02e6 0x6f416283db14ea 0x18840f2856f0bda 0x6ac0bc88330d3e) (w 0xfc02681b90a92 0x2a2c1368654818f 0xdbc0b9892d0702 0x6e401f804d0a92))) (q (q (w 0x1f43e185e482e7 0xf542c7891b0af6 0x32340b98c871a06 0x9642d6803f0a92) (w 0xea203ec951116a 0x3c0068471096a 0x87c0cc83df011a 0x15246438d0314ea)) (q (w 0x12c0a280bb007e 0x1741618232811b 0x2341e48173098a 0x514419807d18e2) (w 0x1f62a480c718c6 0x3444783df006d 0x318c0a281c1002a 0xde25d84b10a92)))) (q (q (q (w 0x223a046c51f0ded 0xfec2a141738026 0x2b242d4854b07fe 0x149c34880bb0d06) (w 0x15bc163808d02e6 0x12ec6ab8691006e 0x514025807d0962 0xec0198549018e)) (q (w 0x29b41e040378e0e 0x80c37d874902fa 0x250c459857b00e2 0x12c564856880fb) (w 0x321c53a809f0b52 0x24ac48c807d06de 0x24ec18c84b10976 0x1342a480371062))) (q (q (w 0x1c1c01980bb007e 0x215a01bc03b0372 0x12e4269893b1ae2 0x1340dc8037097e) (w 0x1c1c01d8033007e 0x12e003893a806f 0x12fc03ec4b909a6 0x27e1278830811b)) (q (w 0xcc01b808d0116 0xb3c01240338076 0x1a542cc834900d2 0x29f2012c03f0a92) (w 0x38ca01bc4b10972 0x1fac38e829b0a82 0x24b418c862518ca 0xc22034c04d12ae))))) (q (q (q (q (w 0x2b6c0b7408d8c72 0x31e026831910ca 0x134063866f04d5 0x214c0ae882e818f) (w 0x85c1848623018e 0x1a425f84a50686 0x16740bb817f040a 0xfc6438d030b1e)) (q (w 0x6e42a48c1f1ab2 0x1b0a034c037004a 0x1b22020c54d0082 0x1a6c252853d0be2) (w 0x4c163808c818f 0x179c10b842b0ade 0xfc2a485430d92 0xe1c5a88025001a))) (q (q (w 0x167410280c70b36 0x307c01f869b0082 0x152425284bb0ae2 0x18e426b8caa811b) (w 0xa1c046850b018f 0x1042ce859b040a 0x12ec252869b0ae2 0x942a48c1f007e)) (q (w 0x13401b8069020a 0xcc01281b9007e 0xfc2012c03b0e0e 0x2ec036804f0dea) (w 0x94171890502a2 0x1c32012c5490e0e 0x44414b4033863a 0x214c0038854806f)))) (q (q (q (w 0xfe254891a8077 0x1066ac85c11729 0x13e493808b1231 0x1a60038b1703dd) (w 0x1b641cc8973023d 0x13cc2728999132a 0x264c58a87130e36 0xc6422f80fb01b2)) (q (w 0x340a036c00703de 0xa4a046c17f06de 0x9dc27d40bb865a 0x4461c38d14820b) (w 0x175462583db0be9 0x1a1a08fc54916ee 0x5462e6852d19e2 0x309c69d8e530b45))) (q (q (w 0x193c294852d068e 0xc54262883b1872 0x11cc24485310aaa 0x9dc1be416f853e) (w 0x5e6239863d004a 0x5f62a4855d07a5 0x20ec1768179009a 0x1224239816f0d1e)) (q (w 0x12e4499416f8c7a 0x394c38f41799076 0x14a429683471a76 0x321461c864f05da) (w 0x5bc0bc868f0b82 0x2af20b7c555062a 0x26d4263417985da 0x2ad452087df0336))))))) (q (q (q (q (q (q (w 0x12c441941ab8c4a 0x5e6176882f02f2 0x1bcc0dec1691019 0x1a6c4968b530336) (w 0x70425f869e8383 0x27425c863d004a 0x7060bc86210cc6 0x1b420f2c1790c41)) (q (w 0x1a3433b86731372 0xac42a48c950aba 0x18f464284ad051e 0x2ec0f28691125a) (w 0x27425c80250382 0xb9c0be41c182f2 0x28a431e8179105e 0x70402684b7075a))) (q (q (w 0x27625c809c82f3 0x58c01d417982f2 0x12fc256892d0383 0x5e404e882f126e) (w 0x12fc5a8883a813b 0x12fc418417985d2 0x14643f88cda83cb 0x6ac3aa825319be)) (q (w 0x15f42a487ab0efe 0xbc05d86250407 0x20dc41d80010632 0x72c4148555097e) (w 0x5e402682770ac2 0x79404e845f004a 0xc641018000805f 0x72c414855504ee)))) (q (q (q (w 0x189422f8025129a 0x25441768c850176 0x13426082e682f3 0x20cc4a8893b02f2) (w 0x18f404e8473005e 0x41c08180ee805f 0x19d433986cd02a6 0x1574105817d0cee)) (q (w 0x11cc01282b10a92 0x198c41982ed013a 0x175c31e890f0d3e 0x12fc40e40ef805e) (w 0x13413b86b902f3 0x3be077809d004a 0x796174817d1451 0x18f404e847301de))) (q (q (w 0x24ea017c02f0bae 0x6e400382a9097e 0xbe04e8473005e 0x13b418c83d70e2d) (w 0xce4289850c81df 0x1cc43c784f50a6e 0x189c2f085df01de 0x19145fb86490002)) (q (w 0xc64276882917ea 0xa5404684768407 0x1fac3f2871d13ce 0x26dc05d816f0406) (w 0x9427682770632 0x5f2046c09d08be 0x26dc101c0bb190a 0x9431e82ed08e6))))) (q (q (q (q (w 0x134514809d09da 0x80a10dc02f011a 0xbb423980251182 0x2f4c514809d0c7a) (w 0x1304046804d0436 0xbc2046c02f0c7a 0x11cc012804d04ee 0x11cc0be42038c7a)) (q (w 0xb9c514863d05da 0x11cc31e808d0406 0xba046c4c1013a 0x11cc04681ef0382) (w 0x2ecc085408d813a 0x1fc418c89df054a 0x117c4148cf9136e 0x794026410b89da))) (q (q (w 0x2ec0b785d712fe 0x13b440e831f136e 0xaa4418883f08be 0x11cc012802f011a) (w 0xa2c655402f813a 0x7ac2b6408d8c66 0x24a04ecb05040a 0xbc256802f094a)) (q (w 0x17fc29e86c8805f 0x18842a480250562 0x12e025892c8127 0x34343fd843104c1) (w 0xb2464587c102c2 0x21cc02a800d111e 0x82c0a284a50b5a 0x207427b83a50176)))) (q (q (q (w 0x94158882d0af6 0x175c2a484b1105e 0x20fc017882304b2 0x5be4198d490976) (w 0x139452f81f315ed 0x2e246d58db70c86 0x26544da899b1916 0x20a42aa872f0e62)) (q (w 0x706312845f004a 0x170c43980551749 0x95c3fd809308b2 0xac40e0835b0492) (w 0x12ec0178823106e 0xcec25288310d36 0x20ec6ac80bb004a 0x20bc0b78a9d0a92))) (q (q (w 0x5be41f88330962 0x20a415d82d1057d 0x12c425282a883cb 0x2ea0b7c83302de) (w 0x33220f5c0250676 0x34414b41f38b9a 0x34243e5871d087e 0x290c16482611022)) (q (w 0x5cc02a86130b5a 0xc642a481bf028a 0x253415882770602 0x1c0dc845f004a) (w 0x25442bd893b125a 0x33bc0264055916a 0x12e4020805502e7 0x197c25684c1138a)))))) (q (q (q (q (q (w 0x9419a83390666 0xbc0b781eb097e 0x36cc6da8b5a8083 0x11c456b828300ab) (w 0x54006888f07be 0x15240df86130cea 0x1a3c34480250562 0x25fc42b415182a2)) (q (w 0x117c0a8804d0407 0x130425c893b125a 0x6e40128333095a 0x7ac25f80410d12) (w 0x136a020c02f02de 0x340c2a686130802 0x5fc2a486b7028a 0x24ec00382b1052a))) (q (q (w 0x7ae0128277125a 0x1cc4328862d12a1 0x198c45a81eb141e 0x24b449d80070372) (w 0x82c33b815083d7 0x7ac02682eb0c42 0xc7c42b41518cc6 0x1c0dc815103d7)) (q (w 0x130425c893b125a 0xbc020816f095a 0x5bc18c817282a3 0x18f40a885d70d3e) (w 0x19ac2d681be82e7 0x26d426084b9095a 0x175c0b9895b0e5e 0x22d4020816f0562)))) (q (q (q (w 0x189431e8025005e 0x19aa0b9c1510176 0x9f43f8851904e2 0x13dc0d58c8b016a) (w 0xd6c128824b10ae 0x1042aa85490382 0x189401788b5129a 0x54405d89c502e6)) (q (w 0x24b4256893b004a 0x1060f5816f0972 0x2d6256826f1275 0x1c0a8c4b91259) (w 0x10405a81b882e7 0x1060b784bf02de 0x47a05ac1ff1b65 0x9415881450ba2))) (q (q (w 0x5be5238040823f 0x340a0d5c4c110e5 0x26d467c41c185c2 0xc6414a80bb0e26) (w 0x13408882a304ee 0xac40fd8193051a 0x32542a4802f004a 0x4460bf80150082)) (q (w 0x12e41c38637111d 0x4440cc82eb0c42 0x152431e802f0382 0x2b5a088c041192a) (w 0x54a0e0c5cf15de 0xa0c35d8cab0606 0x1a7c07685c5040a 0x188425c84710382))))) (q (q (q (q (w 0x14c4017819905d6 0x10464a85490ac2 0x19e402a40ed87be 0x11c4655863b0cf6) (w 0x16a40c9828d06d2 0x9415880ed03f6 0x540208c950a92 0x1561ef83db020e)) (q (w 0x154076c3311a05 0x9415888730222 0x15240b7863d005e 0x5bc2608041192a) (w 0x15400681aa80ab 0x941588549192a 0x1560b78041005e 0x94158887318c5))) (q (q (w 0x10402a896c8223 0x6ae256816e80ab 0x9c571405580aa 0x1a2451382eb0a66) (w 0x4440f7800d0c5e 0xbc2a484c10972 0x34ea013c4ad00aa 0x8142028283018e)) (q (w 0xbbc6a58a791cbe 0x18bc3448a270b9e 0x20fc2a48c95028a 0xbc01282b1004e) (w 0x9e02a85610082 0xbc158854906a1 0x10464a8427004a 0xfec03c81bc818f)))) (q (q (q (w 0x1540f785a5190e 0x1524309804102de 0x9415880c7005e 0x184c00c84b90592) (w 0xbc01282b10356 0x1e62a480c702de 0x4466978d330cad 0x175436e80b50bd9)) (q (w 0xffc08882eb191e 0x7bc22b85a5190e 0x14c4158852f0c26 0x940138055005e) (w 0x32542a480c702de 0x6ac03c84730082 0x5ba03cc16f0982 0x9142f640b58982))) (q (q (w 0x7bc1c38c870b32 0x2d4309800d0972 0x15401785310562 0xf940b78025004e) (w 0x32542a4807907be 0x9e0b784ad0082 0xbe04b834f02a9 0x217a020c167004d)) (q (w 0xc7c5e0405582ba 0x7400c845c80f3 0x6fc266888e816b 0x1acc01340c78a92) (w 0xafc5368ca88223 0x1fe43f9872914c6 0x9c07d833b1b6e 0x1afc3fc4145804a)))))))) (q (q (q (q (q (q (q (w 0x3ec19d8db7028a 0x78a0a2c025004e 0x51412740d581aa 0x356405d86250b5a) (w 0x24a0a2c549004e 0x1c040dc81450d36 0x1345a8869b05d2 0x24e0138119098a)) (q (w 0x17f2076c54901d9 0xa7465584c9073a 0xf7c23880ed0326 0x21cc00a8571018e) (w 0x94158854905d2 0x14041508660818f 0x115a0a2ca970b4a 0x12432e85d10c62))) (q (q (w 0x13f43268cd88093 0x321c14e82a10092 0x352c0a283871a06 0x21cc00a800d018e) (w 0x15c42a480250562 0x13740aa404985d2 0x321c364864d1956 0x51432a8387050a)) (q (w 0x9942b6823f047a 0x15246c88dbd084a 0x187c02481bf179e 0xba40138119098a) (w 0x31e02680250562 0x250c48c879f101d 0xd40548087000e 0x340c2c7836f0dd2)))) (q (q (q (w 0x108406381970a9a 0x17c15a8dbd047e 0x2f3c6c882650ada 0xba430f8049037e) (w 0x152402680250562 0xd60138119098a 0x5f42fe8715037d 0x18846ab86970a76)) (q (w 0xac42628093006a 0x1340138119004a 0x1263b48026806b 0x12201ac0350976) (w 0x9c0448035094a 0x1260ae8026806b 0xd202fc6d7004d 0x35c1b140358082))) (q (q (w 0x135405a4087819a 0x18bc34484050cba 0x13c25d893a8113 0x9c08c808b0c7a) (w 0x13c252803e809f 0xccc5b5403f8082 0x13e13b8a99057a 0x26bc36a85a50805)) (q (w 0xa32049c697110a 0x32ac2f682f9085a 0x18c426c8d5b0cba 0xac4364842b08ae) (w 0x24c34b8549004a 0x22c01f83ad098a 0x9c08c8035051e 0x16436e81588153))))) (q (q (q (q (w 0x17b46de805d1b22 0x115c3188d5b0d9a 0x24c2a480250562 0x22c01f83ad098a) (w 0x9c08c8035051e 0x363c02740598152 0x13a02ec429084e 0x2d6c2b5819b085e)) (q (w 0x264c389899900ba 0xac4366865d0616 0x22c4958549004a 0x9c08c8035051e) (w 0x15b40da82ee816b 0x2d431982050ba2 0x9415880a900b2 0x1a5c2d08621110a))) (q (q (w 0xfc1d684c50a92 0x46401a828f0116 0x1fc40ef4059804e 0xdbc1858ac70676) (w 0x321c330865903c2 0x1642d280ed1a5e 0x942d080930176 0x22c49580d90a92)) (q (w 0x1a5c3108035051e 0xeb40138119098a 0x362c6434059807e 0x78408f40938a92) (w 0x266402e8b5b0ad6 0x940bf89fd0e26 0xa3c045892b0a92 0x1760138119006a)))) (q (q (q (w 0x32ac14682ff029d 0x3c0068471022e 0x1b3402e8d03070e 0xf2c29c80930c9a) (w 0x16427e8501073e 0xac426286970c42 0xd4147808b004a 0xfc1d680270232)) (q (w 0x2ed40e1400f8a92 0x188402ccb5b03c2 0x169c32984270ba2 0x140c6438d031842) (w 0x94158848509fe 0x3c258893b192a 0x46401a828f0116 0x174402c405d804e))) (q (q (w 0xa3c01282b1084e 0x6343094059806a 0xa8a049c549001a 0x1b5404485a505f2) (w 0x168410285d5135e 0x18c465540a98a92 0x11541b440b588ce 0x2a40ff828d016a)) (q (w 0x6640f08891002a 0x18842d080590126 0x22c44280250562 0x9c08c8035051e) (w 0x9040c440598a92 0x24e2ea8d290bda 0x6ec1f184690119 0x109c2e88b5b040a)))))) (q (q (q (q (q (w 0x22cc37081910126 0x16430f86890dae 0x1524442803f075a 0x24ec1798943192a) (w 0x464045800f0962 0x22ca02cc05d004e 0x1c940dd8b2f046e 0xc1c046804f06ce)) (q (w 0x17445ad82050336 0x942158427085e 0x250c2208c95110a 0x12c449d803f05e6) (w 0x9c08c80350116 0xdbc2a48b39141a 0x3c02c8d030902 0x22c02f88b2809f))) (q (q (w 0x175202fc0270232 0x2260ff82f90112 0x22458282730139 0x2d40618a2f00be) (w 0x2ce4240804f1842 0x17402c80ed1a06 0x24ec64a82f31286 0x22142a4800f0962)) (q (w 0xa3c04580250562 0xeb40138119006a 0x1294088400f807e 0x33b2007c00f007f) (w 0x32d2027c625178a 0x1b422f85850b06 0x125202cc27701b2 0x264c3898999061a)))) (q (q (q (w 0x215202ec2770b22 0x214a01fc03f0092 0x17442b80498962 0x1042a4831902ba) (w 0x9c01f8035004a 0x190a007c00f03de 0x2012c321041e 0x375c02c82bd0aae)) (q (w 0x264c2c887131332 0x7bc07d82770632 0xd4a000c45f000e 0x448c40278d22) (w 0x23842588917094a 0x13425f882d004e 0x625d86911452 0x2142013c2e90099))) (q (q (w 0x130c494891700f2 0x129448c8917000e 0x42588531138a 0xd60ae8e368003) (w 0xf2000c4bb0001 0x2b3c0f7403d8346 0x8646ba403f800e 0x1fe43d48b7a8083)) (q (w 0x3c28f85d280b3 0x17e488804c80bb 0x1c5a036c75d0b3d 0xa1402640798632) (w 0x5540bd80a48113 0x23634786848117 0xf62049c34d0cbd 0x1fac570409d8522))))) (q (q (q (q (w 0xa3c14640a58ede 0x2d6175804c8153 0x13205dc2a70099 0xb7c02640c38556) (w 0x336075804c818f 0x13206bc2ad0099 0x39402640eb855e 0x3a6074804c81cb)) (q (w 0x132076c2dd0099 0xa0c02641118502 0x47e193804c822f 0x1320a2c18f0099) (w 0x65c026414f8326 0x5be14782ee82b3 0x85a0bec28f0331 0x138c0264189851e))) (q (q (w 0x63e589804c831b 0x1320c9c4130099 0x2eac0264197860a 0x6ae552804c8333) (w 0x1320dacb970099 0xcac02641bb973a 0x6fe1ca804c837b 0x1320e0c63f0099)) (q (w 0x2fc02641218242 0x77e63d804c817f 0x132073c0e70099 0x32e402640098012) (w 0x78e16d804c83c3 0x1320f5c25b0099 0x3c497404d893a 0x3dc114420b926a)))) (q (q (q (w 0x262420d851a81ef 0x24f2107c6250cd6 0xca10bc20b000e 0x14243564033861e) (w 0x266c01b421b8832 0x182c5f74037941e 0x7ba10eca2d0572 0x277c20b4223800e)) (q (w 0x6046ee4229941e 0x24f40078944846f 0x181c67a8cb28473 0x1e94659423f8d5e) (w 0x2abc2d787250d5e 0xcec35742418676 0x12fc4a242458346 0x91c4b6893a848f))) (q (q (w 0x9361a182d6848f 0x6542a882250085 0x16740a78552832b 0xeb437684b6844b) (w 0x12bc25a895308e6 0x9863498cca84b7 0x1c7437787eb13e9 0x8441ad42658c4a)) (q (w 0x183a108c2550bca 0x12fc45f425589ee 0x9b621a85e284d7 0x9be1b884390779) (w 0x20a139cc0f0a99 0x20e1aa88b504d6 0x88a135cd710445 0x2bf406b410b8216))))))) (q (q (q (q (q (q (w 0xa0e04889168503 0x86e414821b0e15 0xa1615484b11079 0xe12145c50f1981) (w 0x8ee07d85af0476 0x2aa146c8c10445 0x2ae2d78a2d136a 0x17a2147c4d11075)) (q (w 0xecc23d42918c4e 0x25f41c2895e8527 0x1d740ba429d928a 0x2ad41488b1d086e) (w 0x18944cd8b8919be 0x37c13b845f0632 0x28c1df417581a2 0x2c7451f816b087a))) (q (q (w 0xee428b848d0dce 0xd6c6768e3913e2 0x1c843a487730fe2 0x37c06881750e62) (w 0x18942b3845f0632 0x1142051ca651182 0x1ebc23e8c65041a 0x1b1c51187310fd6)) (q (w 0x13cc38d8a0f0e3a 0x1e4656810109ca 0xc643128a650146 0x184432d40a388be) (w 0x4062cc86950a9a 0x20a04fc247013d 0x110c6dd4145828a 0x7c60f8808282eb)))) (q (q (q (w 0x30a14fc4ad12a5 0x2fba150c0e50112 0x19f411142a39876 0x88c1d98ae8854b) (w 0x1ee03d8082854f 0x20a155c1a315a9 0x65c55e41ed83da 0xabe0638d56855b)) (q (w 0x2c0c64842b1907a 0x20ca15ac11100be 0xab60cb82ad0562 0x57442b82af10c1) (w 0x7a156c2ad02ce 0x29f2157c7d302c6 0x14c16a42b1957a 0xb0e07681090222))) (q (q (w 0x25ec162c45f090d 0x280c4be8135128a 0x12fc06480cd10c2 0xab425382c3025a) (w 0x1fba161c10901da 0xf741f183e9097e 0x4642b080e901ca 0xb0e08482c303d6)) (q (w 0x7ba0f5c10903d5 0x24b4025893b058a 0x324066829f058f 0xab44ab885703d6) (w 0xe3c15341eb8586 0x12b4260885510a2 0xabc5cf885910c2 0x33407289f710ca))))) (q (q (q (q (w 0x3b415681110192 0x58c0df81090586 0x3b408481eb031a 0x6342588bc2819b) (w 0x33408982b115be 0x1462f80e081db 0x39c0e383f50002 0x4440c682d50332)) (q (w 0x3860078835106e 0x130c1fa80c9177d 0x20c414281bd03c6 0x39e088805f0616) (w 0x52c04780310115 0xd0c090814d0292 0x12c415482b51606 0x43c3e8805f01ce))) (q (q (w 0x1fec252883101c2 0x1584420881d02c2 0x3b415882ad0222 0x22e0668adf001e) (w 0xc4057845910bd 0x4840bd8505011e 0xc2c58183330686 0x2114088805f056a)) (q (w 0x71a018c08310b2 0x17e08882d50332 0xc600780310985 0x3aaa070c4b10075) (w 0xc6007805f0062 0x217c2ba80050091 0x384018800118be 0x3c42c885b10aa)))) (q (q (q (w 0x57401a8865094a 0xac40768adf0116 0x2b7a000c0cd055a 0x600080c7019a) (w 0x19542cc827313c5 0x12c444e400586da 0x12ec1c3403186ce 0xd9c018889d0936)) (q (w 0xd60b387d28063 0xc43e985dd06cd 0x126348805c8063 0x88a02ecaeb0445) (w 0x159c111405f8d7a 0x31e5e082228117 0x88a066c00f1899 0x15fc2ec40e79712))) (q (q (w 0x43e0d4861681db 0x88a088c57f15ed 0xc6401b411394ca 0x4865c78a02806f) (w 0x88a0a4c6250455 0x60c00140d581aa 0x52e17680828007 0x20a0a6c2670105)) (q (w 0xb8c041419984d2 0x6f613180828353 0x20a042c0850105 0x6c404140818102) (w 0x6ce0d980828363 0x20a0c5c18b0105 0x6dc04141918322 0x9e0138082836f)))))) (q (q (q (q (q (w 0x20a0dfc1e90105 0x72c0e2408383ce 0x70e0e581c2838b 0x5f20e3c1cb038d) (w 0x72c0b7417d8396 0x16002879882df 0xc6a0e5c1450a9d 0x24342528d65095a)) (q (w 0x78e1f183e907ba 0x152c2a7821f02f9 0x7a60c18b4883cf 0x1e6a0e1c23d0385) (w 0x1e4c1c7805f190a 0x1e5c25684c10f5a 0x52c25f87d30972 0x243400787cf0caa))) (q (q (w 0x32140f380b483d7 0x1e5c1c7805f0f36 0x12e43d687d30f26 0x195425684bf0982) (w 0x3c3e7836d0062 0x7a0f5c1eb121a 0x5dc2a9858f023a 0x7e002803103c6)) (q (w 0x243400f84a30f2d 0xabc258890c803f 0xe3c25d8792823b 0x1eb400787cf0b22) (w 0x2c5c3e98319003e 0x7ac3e8811d0f2e 0x6a4310401f800a 0x1a6c00f87bb02ef)))) (q (q (q (w 0x19540028b170fa6 0x7ac3e8811d0f2e 0xdb4018890d03ce 0x2440c987ba800b) (w 0x1a6c0f587d1000a 0x1f3c25d87930caa 0xdb401881cb001e 0x7ac3e88035000a)) (q (w 0x176c0f14005921a 0x143d6836d0062 0x4e42908152800b 0xc60db8004803f) (w 0xd60cc81bd0409 0x38b208ec4ed1c55 0x1dbc511871d0fd2 0x166c1c085528273))) (q (q (w 0x6f62d8826c8327 0x120f1c06b03b5 0xa0f3c1070206 0x228c62c803d066a) (w 0x1c644cc86ff0572 0xe0d182770e26 0x28b43f5860117dd 0x365a0f5c7130e3a)) (q (w 0xfe4088422b8546 0x32416388568223 0x7c439e81ec847b 0x41c58c819104c7) (w 0x52c00781250212 0x4960cc81f0820f 0x27744ec82890061 0x72c200888e8063))))) (q (q (q (q (w 0x7ec30c80a90a9a 0x52c03d8125002a 0xdbc5128104802b 0x86405d85531d0e) (w 0x540a581f1042a 0x12c00781c900f6 0x24b422f82230912 0x239c0fb81070972)) (q (w 0x2a60cc81be802b 0x95418c802b07e5 0x13a414888ed099e 0x5d4208851d0b66) (w 0x7e455d8e391a12 0x277c4cd89950f92 0xf0c3a4874715a6 0x2044058825d0886))) (q (q (w 0x18c03d80850fa6 0xe3c08c894d11fe 0x252c48d857508be 0x12e44968223001e) (w 0x54054895103da 0x52c331803111ce 0x95442b402b820e 0x2a44a883c70fbe)) (q (w 0x252c47380150676 0x189448d814b001e 0x24b4111802b12ae 0x2a439540158972) (w 0x18e2ba8b448063 0x4a40c7808b10ad 0xccc0318951024a 0x66c0db87d30bf6)))) (q (q (q (w 0x255c31280150062 0x246c1c7814b0056 0x1224025800f1296 0x5625c892d0446) (w 0x22410281b30009 0x222411e80c3022e 0x28c111402b8296 0x18e0d885408063)) (q (w 0x23fc015833b0061 0x246c08c8489129a 0x18c47384b9125a 0x88a015c889002a) (w 0x2ea045c45f0406 0x15c102811706fe 0xa843e940a38366 0x255c613808b0146))) (q (q (w 0x222403188e70056 0x41c25c892d0296 0x1ec0f6402b802a 0xac0a582a1000a) (w 0x12e4045892c8147 0x93447340a38146 0x222400a802b0146 0xd0a00ac1070296)) (q (w 0x222447382d70316 0x24b404581448057 0x18a045c0150972 0x22c473802b0316) (w 0x41c0a58889002a 0x11e2015c191002b 0xdbc22185450e9e 0x86402088110a9a))))))))) (q (q (q (q (q (q (q (q (w 0x7b40f8819b029a 0x4944a88575071e 0x7b2020c00f1296 0x52c444804100c6) (w 0xac00a80811236 0x34040802b04c6 0x13040a5800f002a 0x163c1298646801b)) (q (w 0x2aec6f9854d0836 0x266c3d286030a8a 0x1c84392822b035a 0x2a34539896702fe) (w 0x9dc0d181050866 0x37ca00ac2230632 0x28b462c8abb0cda 0x1c4c0018999132a))) (q (q (w 0x1ee4356801504ee 0x48c11783b901fa 0x253447f82770602 0x3c4a5838f0af2) (w 0x180c568400388be 0x1e9401e85630052 0x1c944ef899b0dfe 0x560d185790e42)) (q (w 0x1c0c0648a8103b5 0x2b4412987eb1572 0x158c6f986030b62 0xae2c982590346) (w 0x7e429581bd1639 0x28b44ef899b0f7e 0xfac2c9802b0f42 0x1ab437880150572)))) (q (q (q (w 0x68c1c785790772 0x3f4079822308be 0x1ac47140158246 0x2b44014402b86ea) (w 0x1c0c4ef899b007a 0x1ab43d487a10de2 0x181c305827f17de 0xac111845f002a)) (q (w 0x15e41c781a304b2 0x43c305875c802b 0x2d46428951002a 0x12e4496845f0006) (w 0x246c2bc894d11fe 0x3c4a5800d0982 0x65c47340038cc6 0x24b411180c50006))) (q (q (w 0x222408a40038972 0x8f4084818c802b 0xc4ab8489002a 0x232c6084015816a) (w 0x13dc1f980238046 0x3f451f847708fa 0x117c08981cf0b6a 0x6b4232810d0446)) (q (w 0x68c2bc838f0676 0x253400a88e702a2 0x130448d800d0232 0xc4ab800f1296) (w 0xc2c0bf8100802b 0x41414b829912aa 0x7441bc402984ee 0x38c43a08141151a))))) (q (q (q (q (w 0x304435686b101c6 0x1cbc6f985bb0052 0x283c37f8b2f0f4a 0x1c944cc80ff01fa) (w 0xc44a881230e42 0xcec1208277155e 0x15e44a688ff0346 0xa6007894b071e)) (q (w 0x323c2a6841f12a9 0x213a015c5450c06 0xc655a8c650dd6 0xc401ec07d12a9) (w 0x9641c2813f0a2e 0x23fc301802b12a2 0x252c2bc8489129a 0xa447382e5001e))) (q (q (w 0x246c0018957002a 0xae08c800d0982 0x17ac3b0833d0159 0x1cdc3df87f512b6) (w 0xd743d48a2d0f4a 0x254412c85af070a 0x255c2bc894d11fe 0x2554600892c8083)) (q (w 0xac0208c8f0972 0xb94007894b1336 0x255c00a802911ce 0x34260891b0006) (w 0x34451f402b8232 0x16e425c83c1125a 0x158c2af81a5039a 0x252c1c78579129a)))) (q (q (q (w 0x246c0018957001e 0x18e00a800d0982 0x16bc12b83ef088d 0x37c42b281db0786) (w 0x146405981a500ce 0x18c30484931302 0x1d243b987a108ca 0x60c0c0802b0df6)) (q (w 0x253447f829502fe 0x3c4a5838f0af2 0xc4ab80150052 0x46400684c11236) (w 0x2e6a015c01503fa 0x252c4448041040e 0x5401488e7001e 0x130448d800312ae))) (q (q (w 0x182c13a8119001a 0xb5402981c68083 0x3c0848c81025a 0x239c064827505ca) (w 0x246c00189570052 0x3426080150232 0x18e2d7826480a7 0x2b1412881a507cd)) (q (w 0x1c4c51686ef0aca 0x347a03ec7190dfe 0x50c27c84751be2 0x16e41ec86c70f06) (w 0x2ad463283f900fa 0x11940b989550c4a 0x1c744ca8b2f0fd6 0x14c01587130e32)))))) (q (q (q (q (q (w 0x15e44a688ff03fa 0xa4007894b071e 0x246c0018957002a 0xae08c800d0982) (w 0x1fd433583f90341 0x1cdc4cd80370d6a 0x1ea43d087a50666 0x67c2eb8563068a)) (q (w 0x9ec13c80410306 0xa5c14d82750c16 0x15e44a688ff1bb6 0x239c007894b071e) (w 0x34260891b0052 0x255c312802b0232 0xae00a83190006 0x319418c81111569))) (q (q (w 0x1064ca84650c4a 0x81c0c082511615 0x1bbc2dc804080a7 0x1bfc3f5810900a6) (w 0x1c4c38c871d00c6 0x222447f83190056 0x3c4a58579129a 0x5401488e705ca)) (q (w 0x130448d800312ae 0x165a001c119001a 0xc01e400d8876 0x2352001c9530912) (w 0x561288c1d12ce 0xa618f830f0d49 0xac2015c2c510ad 0x1cec4b5403d8006)))) (q (q (q (w 0x24a2020c0f9072e 0x74002405384b6 0x1022009c0130032 0x662e0868b1582) (w 0x7610c821f03e1 0xf6203ec0031275 0x624113406580ca 0x16740c585530dd2)) (q (w 0x18241c6408b8332 0x2a60cd8ba28147 0x4cc314827d05e9 0x97c38886df03ea) (w 0x4400b8004815b 0x1a8c1f640118036 0x66c0df40178666 0xdbc30c82808037))) (q (q (w 0x20ca058c5530a9a 0x342c075407d80fa 0x15342a78cc30802 0x3602059c549028a) (w 0x3160fb834b150a 0x472071c1b51985 0x192207ccbf107ee 0x13b44cd8d3908a2)) (q (w 0x37bc26581c28203 0x3b60768640820b 0x1a4c18b88790025 0x8b413841078b82) (w 0x20d42ba882c821f 0x4565b387d68223 0x47622584530025 0x48e25684a50561))))) (q (q (q (q (w 0x48c4a984a715be 0x8243674115822a 0x2182091c59313ea 0x44102412581ba) (w 0x4ce0088a208253 0x3c20a0c01117b9 0x4461340f18022 0x536008817a8287)) (q (w 0x6201ac0110069 0x4406240198022 0x3165aa813c8023 0x5462fc81810201) (w 0x25820b9c00f10b1 0x1c5a0bac92f162e 0x172a0bdc3191c36 0xe3c2d78a2d0152))) (q (q (w 0x265428e898a8153 0x2adc2c887130726 0x2b20c0c2230632 0x283c4cd80cb004a) (w 0x13c390832f045a 0x3ec683833b185e 0x96312831904ee 0x110429b86050d41)) (q (w 0x2b65338668809f 0x4a2065c07f0401 0x54c3f780970276 0x2c7a05cc0b902ae) (w 0x37c18c899b01f2 0x88a07cc4ed00f2 0x12cc49a4125824a 0x1f5c25989528277)))) (q (q (q (w 0x254a0c4cadf0307 0x4ee56f87d70276 0xaaa0c5c3b904a5 0x119451f418d871e) (w 0x117c08681ad08ee 0x15e40c6418f871e 0x7e4148870e831b 0x1f9c3b587f51d12)) (q (w 0x4ea0c8c3190e6a 0x49608a8945024a 0x331a057c215015d 0x6629184490032) (w 0x4ee1ad89f317a1 0x216443284d110a1 0x15d411d419790be 0x57c14783648333))) (q (q (w 0x3c08a809f032e 0x57c416419f824a 0x45404f8197033e 0x21020cfc125001e) (w 0x3c0cf819702be 0x57e0928115013e 0x57c0cfc76900f9 0x58c0cb415f822a)) (q (w 0x4540af82470006 0xea0afc125001e 0x45455e81630972 0x45404f803d024a) (w 0x1a1c0088a88807b 0x42430a82870512 0x4628788f3069a 0x144c3ae83711a59))))))) (q (q (q (q (q (q (w 0x117c1b580790a22 0x21341d98853009e 0x12e413b844110b6 0x207418c800f10b2) (w 0x3c008410990c6 0x12e4149401185ca 0x4244258011009e 0x218c0b3881d0632)) (q (w 0x58c42a885f10b2 0x57c092800f022a 0x67a008c377007a 0x492008c011022a) (w 0x4540cf80110d52 0xf612388308023 0x12c413584bf105d 0x57401e8011024a))) (q (q (w 0x12c41fa404f822a 0x57e25d88508213 0x45429880e10371 0x3860278011024a) (w 0x5e20cbc4b10249 0x3c42c838f0b22 0x67e18c815f10a6 0x48c3ef80650061)) (q (w 0x18c05485191322 0x219431283850b5e 0x34c27984e51aae 0xc6442d884d162a) (w 0x3c42c85750352 0x212c0af817910a6 0x45442a8197033e 0x217c00880e1024a)))) (q (q (q (w 0x12c40084031809e 0x8c40c84063824a 0xcdc09f85170a1a 0xc641c28505067a) (w 0x33fa032c57704b2 0x59427087fd023a 0x12425f881d162a 0x216403288650d22)) (q (w 0x217c42d884d001e 0xc4031815f10a6 0x44027885501c2 0x92008c125022a) (w 0x962c4851702ca 0xc649c806912ad 0x9dc1dc806d170d 0x5d44a5404f88be))) (q (q (w 0x196060819480c7 0x11e2488047091d 0x28fc0398439077d 0x260c0b485111afa) (w 0x117c3a487731302 0x402034c00b0d82 0x167c3da806917e2 0x117c13b875d1a3e)) (q (w 0x37c0688b170632 0x1ec40a8872080d3 0x7ac027843314e6 0x117c13b875d0346) (w 0x13e03c80df0632 0x29cc00a807503a9 0x1c8437d86c102d2 0x68c07c86ad0016))))) (q (q (q (q (w 0x2c5c22f82770eba 0x602036c0df01a2 0x3ec41487131bae 0x13cc22f8277156e) (w 0x27a039cb1509ca 0xffc3254075822a 0x24c6d686110a16 0x492054c69b0cfe)) (q (w 0x65c05040c182e6 0x9403940a18d66 0x239c031894d02ba 0x1c23980110bae) (w 0x3c03a8223162e 0xc643ee4025824a 0x117c243884b0446 0x28403a822301b2))) (q (q (w 0x9dc5ab8ab680c7 0x1ce11180d908be 0xeb400384730115 0x4429385c90282) (w 0x20a403988f5004a 0xf8403180750142 0x4940398223162e 0x5dc03a80a11052)) (q (w 0x1a6c3594025824a 0x960928011004a 0x22e00982330c95 0x3c0088c8512c5) (w 0x940b78063024a 0x24402840d38232 0x18c092801101a6 0x464012816f00ea)))) (q (q (q (w 0x18c642805280a3 0x494008805102de 0xc2029c119004a 0x5bc0318075190a) (w 0x46401281250022 0x1cc48b403180a6 0x14c01884bb11c2 0x1d4092882900a2)) (q (w 0x146258894a8063 0x302a022c0450009 0x14e2c085830b1a 0x1fdc11b81490fc5) (w 0x1cdc381871d006e 0xc643bd87731546 0x117c24380c0806f 0x1d4050822301b2))) (q (q (w 0x149401b898080c7 0xde2bc845f0446 0x14c40a869b0515 0xd7c01b4053929a) (w 0xedc02080f500a6 0x1384031857909d6 0x36418c81650e2e 0x1c4050822308be)) (q (w 0x9403a8011024a 0xe4c056403782ce 0xaa020c5190b72 0x214425d822301b2) (w 0x121c01b8167024a 0x28422f822301b2 0x144497402b80ea 0xde0b38125001e)))))) (q (q (q (q (q (w 0x14649c84b112ad 0x157c0798c250f51 0x5fc28785ad192e 0x15140c986830d02) (w 0x22c00986110c32 0x1a3c1a68093011a 0xe3c01580510af2 0x940188071006e)) (q (w 0x4940b3801100ea 0x214c0ad880c806f 0xac0288d010152 0x24b409280310022) (w 0x30201bc167006e 0xac432405182ba 0x1314308856880a7 0xd3404680130c96))) (q (q (w 0x49408a868f0126 0xeb401881190022 0x2b04099406388e6 0x14a038c2610b8e) (w 0x1441db836f00c6 0x1d401b80d902ba 0x12ec4944037804a 0xdc015812512ae)) (q (w 0x28403a8223162e 0xde01b8bcc8057 0x84c0be80390815 0x1b14559837b0a0e) (w 0xdc22684bb0b36 0xd34049808d0026 0x1c2398031004a 0xac34780a100ea)))) (q (q (q (w 0x2072009c1250022 0x58c00981250972 0x96092801307ea 0x4c012819700f9) (w 0x4c09283f5022a 0x14c41d681ae804b 0x1a403c402b822a 0x3c4b18971071e)) (q (w 0x20a400885d7024a 0xf4146822309da 0x321401281150026 0xac00881250296) (w 0x15e4027402b804a 0x3c4b18971071e 0x20a400885d7024a 0xf4146822309da))) (q (q (w 0x4e2018c1150026 0x1b4c09882bd039a 0x35f429a848d06c2 0xc64390859f0a22) (w 0x20a4276807901a2 0x117c13b802b045e 0x4c01e80250446 0x189c61f4037822a)) (q (w 0x10e41d78b1d054a 0x167c1c580370a6e 0x20a411184ed00f2 0x117c13b802b045e) (w 0x454009803d004a 0x9bc6be40378f1e 0x1e42cf80371576 0x8bc414822309da))))) (q (q (q (q (w 0x9422f82770056 0x1d2408a8013007a 0x2f543e640378ee6 0xa94287848d0eca) (w 0x117c1da83b10a6e 0x4e201cc22309da 0x28fc36983bf03a6 0x14442898d7d0a6a)) (q (w 0x1e3c01b80391576 0x151c39087490ee6 0x4434785d702a2 0x34468f83190062) (w 0x13b403c859f0f62 0xac11788290446 0xf4012845f04ee 0x3c4ac81150026))) (q (q (w 0x16fc6f94031824a 0xe3c2bc8c591306 0xc439087730f42 0x167c3d887b902a2) (w 0xac117831900f2 0x442eb8277051a 0x88c276845f1052 0x9408a8013007a)) (q (w 0x17c1c8898a8057 0x3bc4b187730a2a 0x20d447482e5190a 0xac0088125001e) (w 0x13b403c80df01a2 0x454009803d0446 0x17c0bd4031804a 0x88c2768031071e)))) (q (q (q (w 0x454009803d004a 0x11cc08a84c48063 0x32141728e40806f 0xdc0158011024a) (w 0xeb429880790062 0x4c01e822309da 0x28aa015c025022a 0xac03e84bf08be)) (q (w 0xf40128223024a 0x209a018c1150026 0x12fc34d803102ee 0x454009802b00fa) (w 0x88a018c011024a 0x454009803d0e46 0x39841114037804a 0x4c08a803d004a))) (q (q (w 0xa6c6ed81e88073 0x1dbc3d0871d052e 0xc6441489b10452 0xe3c41b80250446) (w 0x20d42bc8115007a 0xc40098125001e 0x12fc01280391bc6 0x4c015807d024a)) (q (w 0x58c085402b822a 0xe600786708063 0x13e01b802b024a 0x42c28a8773008d) (w 0xac22f892901de 0x37c06880dd009e 0xf411184ed00f2 0x130401281150026)))))))) (q (q (q (q (q (q (w 0x3214023c037024a 0xdc00881250296 0x32141728a12809f 0x375c3ef8bf480a3) (w 0xe4028827700da 0x4940278079008e 0xac22f88290bae 0xdc008800309da)) (q (w 0x454009803d0446 0x49401b84bf004a 0x7cc03881048007 0x4634986cb0892) (w 0x215a009c0950009 0x64083402580ba 0x12e40c140198d26 0x600180008057))) (q (q (w 0xde001811f1865 0x62401584b10561 0xc01386208057 0x11e0da854c8073) (w 0x872027c5af0489 0x6746e640519332 0x1c3c68882bf0576 0x263c0f283731052)) (q (w 0x2445e640538486 0x18e1c7866680bb 0xf02034c9991ad1 0x1be403581d9005a) (w 0x204131402d8e8e 0x15dc027406d800a 0x3940228462809f 0x11600180c901d2)))) (q (q (q (w 0x7c410a801d008d 0x28fa00ec003028a 0x144c288806701fa 0x1a840c6806306d6) (w 0x15ec11184ed08be 0x2c3405840478882 0x19e00189df1336 0xc07581b51aa9)) (q (w 0x291c26087d680e3 0x1d60158a4c80e7 0x1f5c05a8c850789 0x91c03a80310006) (w 0x17a018c7d7095a 0x23a447088f5071e 0x91c64280750062 0x1cc00780b5095a))) (q (q (w 0x202c52380030fae 0x38c075403182ce 0x279c07b846280bf 0x191405287e50db6) (w 0xc0a2807080e7 0xc015805e80e3 0xcec0d180aa80bf 0x20635487d680f3)) (q (w 0xc0a2802700bd 0x16c1bf812880bf 0x7b40a6823500ae 0x1b403d81f1003a) (w 0x3c0a2805f0542 0x7600187d7016a 0x2164428885b008d 0x7412c84ad007a))))) (q (q (q (q (w 0x58c01887d7001e 0x7655e80750102 0x32402280a31641 0x7600e8df68063) (w 0x72022c223013d 0x42449a401d82ce 0x11e00e802b125a 0x30a02bc0030175)) (q (w 0xc06b405b8006 0x20600180e480eb 0x222045c00301d1 0xc08b40898006) (w 0x24e0018186811b 0x562050c003029d 0xc09040a38006 0x2ae00181aa8153))) (q (q (w 0x182056c0030375 0xc53d40618006 0x2d600181c08163 0x77a05dc003017d) (w 0xc00440bf8006 0x30600181e08013 0x892026c0030099 0xc0e540c38006)) (q (w 0x9e001802681a3 0x27b2069c0030289 0xc15040d78006 0xe00180b281b3) (w 0x27c25684a712a5 0x2ce00e80470446 0xaa406ec4a51079 0x7401580b31066)))) (q (q (q (w 0xa7c03e40b383de 0x25f43498b6e81bf 0x129c01e8861058a 0xbf406480df097e) (w 0x23402b805b05ee 0x1b403d81f1006a 0x155400e80d701b2 0x1a6c01c403581a6)) (q (w 0xd4419883d00af 0xd60598047003a 0x10da036c01d01bd 0x63c23e84f30046) (w 0x6b4086848f0a4a 0x15e41c780ff01fa 0x270402081cf12d2 0x189422f81a3097e))) (q (q (w 0x2e2011c03d0676 0x10c203808f0286 0xe9c6f580050146 0x149c15980cb01e2) (w 0x1460d180508087 0x94460e85950625 0x50c0a9407b8f66 0x24c03a820719ba)) (q (w 0x22403d81d702fe 0x2c403788190086 0x1bc402887df0df2 0x36c1b783710d5a) (w 0x43401f84770152 0x117c0d1863d0aaa 0x3cc27b838f12d2 0x18c29380fd01fe)))))) (w 0x3f8af2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,76171182113325094169673768),(2,9798992004),(3,16979255381),(4,8892402629997194018998),(5,1769950938648330244),(6,2515298598248234991777954761556012),(7,2040039),(8,77077913371531361235042345),(9,80274080784516),(10,122112945239815046927032358),(11,68626588210672242716571518999592427575),(12,140203907670241),(13,828759099465596967),(14,1491041),(15,1013430325433516179),(17,306289690181255007528053709609850754113560),(18,12544794829221423390745),(19,16711622696),(20,309517049897614463419134705680),(21,213),(22,124523196671875395038265349),(23,1148539962515472529),(24,3992296199980501826581829815371489052891619357),(25,1842040974185308206),(26,1085467572666957848),(27,140754468872379),(28,17181909032),(29,139102583947292),(30,14362001432),(31,7040617131226006406709301635851272929262378942779132859238862039017660445),(32,4686022490507453284431),(34,14362312789),(35,12214501400),(36,1148554810285105371),(37,1139533865390080096),(38,16175128749),(39,4686022496006084943913),(40,124825428261887042562482217),(41,2341909129543791830898170205470605264791267232556859596822),(42,16107044889),(43,136905372737576),(44,130568674500338612504674366),(45,101167016476820),(46,7379161548077886939161),(47,136902620971048),(48,140204578373780),(49,31435871731112846156963862),(50,68312352516479326662754437),(51,126037453409255872808058965),(52,124825649627337668176429078),(54,123157517377560),(56,56826302486723726131503144),(57,1393962650317358500623207213995408973159931924),(58,103366039732372),(59,3657476037802967013552518815928230494878187526),(60,124826276857169123924697129),(62,123159664394264),(64,10268876947),(65,6789194543930004275240),(66,84122371432488),(67,462804790350056340991316879557594626301958),(68,1466515),(69,10268876933),(70,1532083),(72,3800421132487614603289),(77,8523413693230765957263),(78,2150173129678328833665701832228880),(79,1753174),(80,1417381),(81,1351813),(82,15938549880221713530900),(84,12544902946952722751570),(85,101167016345733),(86,124806919127188),(87,7674696810110234230920),(89,12214829080),(90,9408924967160610447532),(91,1270064574820999191),(93,124256760733844),(94,1121520014487633944),(95,16175087789),(96,116010826104980),(97,16174842029),(98,9408911438769273659538),(99,4685864854623078293529),(101,1116976830026489993),(102,77380661420850671200747726),(104,15168208936),(105,1351720),(106,26297272851903727293145113),(107,12416393256),(108,101166076862611),(110,123709487775768),(115,1878068120661958733),(118,7707625171273826089460332090474540),(134,103064763508823717417771046),(135,33854018585804027250221100),(136,8486403077402335715352),(137,4685864854624353722423),(142,123709689569425),(148,12483674284),(154,139104865665236),(157,4686036005152948191280),(160,1153061707238981804),(182,18777455038867376406279992088407121925),(184,2031641),(185,16710942748),(194,136904298643510),(197,20771337599840442171142082630437232644),(198,255041945181172799619887079432),(199,95042366073930910531760063616798252182774048496959494),(202,8338811121961370976389),(204,38387564200843729929953305),(214,103669226418631032005124134),(226,1035927981531652137),(238,911223011752229737491532685329),(241,89464347903039054343880709),(242,767554863178799545422083964932),(243,10268893316),(247,2064508),(252,114860497212371975625351241),(261,14227914836),(262,14020966716627682312237),(263,63473212974266446591045718230008610878),(264,111232981829720296198225965),(267,1139537163924963430),(269,3300654586387551407578436753094382396029157380),(273,8322211925),(284,14362132566),(287,38387453524891682654838822),(290,38387896273771601955577897),(295,14362001433),(298,1711436586065502237),(321,524947026748403106550892535833),(328,1711436583985127484),(334,76775940166535082154901577),(335,123159731970144),(340,1139528367697231896),(352,2109625640725028670359478737354774),(392,26297272838396777641328665),(401,9445881515600564813974),(402,14020088508101261893661),(404,770030744179842629739735072788),(415,15385156547615750807578),(466,4686035991408582983709),(469,2535563671855448907461402672087084),(476,14647106643980540108804),(483,124826276857168573095288894),(486,1121519466946756632),(488,89464311009554755215458329),(492,15053020595190753755202),(501,421967749342211455522458759613479662010372),(520,13577312602189103489072),(526,421967748591700400767235875257951832915972),(551,572019281995685929),(581,2576175536713622981926657091674158),(597,1144051209650290712),(622,117661972979867),(623,9408852908469007302810),(631,4685981958111276490793),(658,2576128491667288976621953020477446),(707,38388006882169101574660118),(725,1135039063399170220),(734,13503521126143398363182),(740,1153061708514443439),(763,15435874329),(846,38388006967746290453504048),(851,124824616366432827151122451),(854,1823994134176776196),(855,314473646274736963220564008998),(856,1842008532686258180),(857,1835033),(861,1017931177758515355),(881,3350811),(895,3481897),(897,3547433),(898,12618036865013211799574),(900,1783483730447679532),(903,14942340130748496445506),(916,3547447),(923,3547457),(938,26374619235),(948,15033171993),(1026,89464347903039054343880729),(1044,67),(1110,15385147574503101579341),(1142,1531292598890307652),(1197,1441214007326769193),(1203,1819512527802261548),(1207,1441220607819104301),(1220,1720444885033271358),(1226,3383639),(1228,3383607),(1229,3416445),(1242,3383679),(1248,10268442696),(1250,6443040792),(1263,3416405),(1266,12101532538946816909380),(1272,1720444884831944759),(1283,262470492037476332793191841836),(1302,3383655),(1316,1396185707164614694),(1323,4686035991410395086877),(1370,1711437685778513980),(1384,1711436586065731629),(1385,3514697),(1391,2031768),(1423,15385147558010427047996),(1431,3481929),(1450,140203706245310),(1456,1117019159009239113),(1475,31133234447846165530722324),(1477,124257968619629),(1510,13422362649),(1512,1720444885033402430),(1517,138004548583588),(1521,1396163717401862163),(1525,999903580948406407),(1527,108202698242201285109932073),(1532,1711436584052023325),(1550,1819512527466668073),(1553,1148548762098712766),(1579,12544348966810663755801),(1653,1396185707164614678),(1670,13577312605488242360361),(1691,15237573608719084118071),(1698,131957436235919),(1707,140204444491960),(1740,14093884498193834369086),(1756,1010196854899861889354893475906),(1850,14093884496544566591535),(1856,12214255641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2599273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2d40bf82fb00e9 0x307410381d70252 0xb405486ad12ce 0x5c0a986f90eca) (w 0x71401f8333066a 0x3fc07e85270b92 0xe3c349806301e6 0x25a44be88610af2)) (q (w 0x8c25e84bf1382 0x117c0d18555003a 0x1b42538829007a 0x5e02380b3006a) (w 0x7400b80dd1065 0x63c016818a8047 0x1894020833b00a2 0x3fc1c7845f0346))) (q (q (w 0xfe2bc806301fa 0x11dc35889e51b71 0x2b4c016848f11da 0x1e9c51681ad021a) (w 0x15143418bef0666 0x30c05f836f0c22 0x68c29385c90282 0x3fc1c7869b08be)) (q (w 0xb62bc806301fa 0x2714016803f1081 0x20cc0118831107a 0x20a401a8017106e) (w 0x5e0598047003a 0x744a884bf12e9 0x254a00bc0171076 0x5c00e894b001e)))) (q (q (q (w 0x242e281288047 0x12944af802b009a 0x166434c809f006e 0x295a004c1ef0446) (w 0x117c068886106de 0x12fc00c897d0a92 0x1edc3aa8d36805b 0x2f4428c85bd021e)) (q (w 0x9443ef89b51312 0xc7c1d28ab50496 0xcec016886109ee 0x24253803d08be) (w 0x257c00c897d008e 0x2601184bf002e 0x2441a800f1079 0x35c0014009802e))) (q (q (w 0x3c4ba40038056 0x2600b800912ba 0x1cdc394801506b5 0xf64019820f0ff2) (w 0x68c2dd85b90e1e 0x5627984e50676 0xf44185817f00cd 0x1c944cd86ff0c8a)) (q (w 0x83407640178e42 0x1bfc4cd88ad0e6a 0x1acc00440198df6 0xb600e87688047) (w 0x1294019c1710011 0xd6440240358046 0x183413e80730032 0xcec15f8a490236))))) (q (q (q (q (w 0x57401d40198c4a 0x21a01bc02b03de 0x1c8419489df01ce 0x3ec18882bf072e) (w 0x46402b8ade8077 0x10e0048023007f 0xca023c1a30075 0x24aa019c0230976)) (q (w 0x5c00c404d8506 0x9142dd85b9002a 0x20a449f89190af2 0x1340d18625003a) (w 0x11a00ac02b0012 0x117c0488041123e 0x20a4015804d002a 0x56312833b0012))) (q (q (w 0x82c48e80d510b1 0x3c00a893d002f 0xac021803302e2 0x560048035006e) (w 0x257a00cc4bb02e1 0x24944be80910022 0x17400b4011928a 0x64008800f049e)) (q (w 0xac01a8015007e 0x2182008c0230012 0x154004401581aa 0x61447840098022) (w 0x2600e800911ce 0x32008c01d053d 0x179431582110822 0x13c39787bf1a1a)))) (q (q (q (w 0xcec03c85af09de 0x20ca006c57b04b2 0x46016801d0022 0x13dc063830b00e1) (w 0x24b44a9802710ae 0x7bc312807d1276 0xac008801d0096 0x1a43b28024802f)) (q (w 0x252c0d185af0aee 0x3ec00b8953001e 0x24b4008893b00fa 0x5e004801d0056) (w 0x129400cc4a71079 0x12940b84023802e 0x33aa011c023002e 0xc3c19f86e3016e))) (q (q (w 0x9650383d904fa 0xce41684bf1249 0x67473a86071491 0xd64da89990676) (w 0x24d201bc3a510b1 0xfe01589170976 0x5c4021c01d1389 0x6e124801a808f)) (q (w 0x10419d869d0076 0x17c48e845f0616 0x9c25d8919123e 0x1143128047001e) (w 0x20a4069803f0086 0xee01180170012 0xfe015844f0415 0x11412c83a510c1)))))) (q (q (q (q (q (w 0x24011803b007e 0x13c12c83a502e6 0xec01f80450c4a 0x9201dc0230012) (w 0x1ca44b7825503f2 0x1f7c3b287f1034e 0x366435780590e5e 0x16bc1c783c70a2e)) (q (w 0x2d8414e833b0226 0x7bc001862512be 0x4d449a8969107a 0x175c414802b007a) (w 0xeb401186630012 0x8fa01fc1710076 0x6e34e833b0036 0x10608888350b5e))) (q (q (w 0x8e42d785750035 0x664105401b804e 0x31c0cc8858808b 0x7bc020801b008a) (w 0xc2c01c84bf0d2e 0xfc007802700be 0x5c004802b01a6 0x5e01d83ad0046)) (q (w 0x11da00dc0231289 0xd44f883ab0a4a 0x44c312845f136a 0xc7418780fd01fe) (w 0x6740f1800a8073 0x7740b580290dca 0x20a437c87470f7e 0x2412c857b003a)))) (q (q (q (w 0x2cbc03b400b863a 0x1dac28b848d0a4a 0x2c4da803913e2 0x44c31289691052) (w 0x2412c83a50076 0x8c09a81ef002e 0x3f407f802b126a 0xa44012400b8036)) (q (w 0x26644cd88ad15a2 0x4ec39787310b6e 0xe9419d862512b6 0x77404e402584b2) (w 0x1d1c3b287bf03f2 0x7441487df0df2 0x122a014c0090af6 0x79402983ab02da))) (q (q (w 0x26644ca89b5006a 0x2c2c385170052 0xe94012830f063a 0x117c19d82590226) (w 0x4d449a896903de 0x74414802b0036 0x2400b857b0046 0x5449a400b8076)) (q (w 0xec00b800b0036 0x3410b400b8056 0x2c007882903de 0x24011803b002e) (w 0x13c105400d8056 0x9640278036802b 0x2c3128015001e 0x340158009002e))))) (q (q (q (q (w 0x7400c89528017 0x560b8800d928a 0x19241b780ad1715 0x277c4cd8b1f0062) (w 0x13dc3978731145a 0x3cc054812c802f 0x20c0cd82c1021a 0x6606b835b0492)) (q (w 0x4b40ab808b0025 0x266c19283ea8027 0x1dcc06782750e52 0x8404580ab0ef6) (w 0x3cc0f38705170e 0x21400c83330026 0x149c00b81611032 0xe3c43084f7063e))) (q (q (w 0x3640018b6112be 0x242eb882901ae 0x88c22f83ad01a6 0x25a44a98047000e) (w 0x7449a801512fa 0xe56f800b0056 0x12aa009c4a50799 0x74009807d1aae)) (q (w 0x2c3b48013804e 0x219200ac01d0006 0x1c143b989df18ae 0x117c11184bb1252) (w 0x252449c896301f6 0x4c00a84a51aae 0xac001800f004e 0x110c0c640038016)))) (q (q (q (w 0x181c20e401380de 0x9545fc832506ea 0x26644cd8b1f17c6 0x13dc4ad872f0e62) (w 0x4a200ac223063e 0x5e04481370176 0x1c241c182070b55 0x28c1dc854f0a9a)) (q (w 0x242eb88290042 0x1404080168033 0x25404b8c230032 0x20640a981571a8a) (w 0x1554031801301e6 0x149c2bd8259000e 0xcd419c833312fa 0x25a40218861002a))) (q (q (w 0x2400189350bae 0x254c41e800d1052 0x1e015801d0016 0x36c0ed87030149) (w 0x81c4b386ad00d6 0x55c35d809b0252 0x3fc07e82b702a6 0xeb4244802b01e6)) (q (w 0xccc111831f09ee 0x88405740178a92 0x36403a811d0256 0x1a9a00cc089003e) (w 0x1bec3b2821b019e 0x187458f847704ea 0x840ca863506de 0x640658005027a))))))) (q (q (q (q (w 0x25409482070142 0x4bc26e86bb0136 0xeb422f815302ae 0xce4199831f09ee) (w 0x58440c8549066a 0x1c4af80170446 0x21844be8527002a 0x25a412c80430af6)) (q (w 0x3441e80090912 0x2c49a801d12a6 0x5e41480030056 0x10c458f87c11a19) (w 0x2d54053836f0b5a 0x4a409e808f032a 0x6601581550d76 0x7fc2e780c5005d))) (q (q (w 0x4a426f80648037 0x304341808d0a7e 0x264093806100b6 0x1fc00d8019028e) (w 0x5c0f381030146 0x1524199831f09ee 0x257c11181611032 0x25f42938015000e)) (q (w 0x25a4021857b10c2 0x3441e80090912 0x2c49a801d12a6 0x1e41480030056) (w 0x2040f38beb0009 0x58440c80070116 0x218429380150666 0x344b4897d0086)))) (q (q (q (w 0x744148953107a 0x2c49a80030012 0x42002c1710056 0x12aa003c005094a) (w 0x1c03e80050016 0x2f6c066400b803a 0x142c1ed85a907fe 0x47419185430142)) (q (w 0x149c12c80130ff6 0xcc088806301e6 0x12fc25d88350552 0xf400586910092) (w 0x175c00e802b00fa 0x1400780030012 0x2e0168009800e 0x12ec5e68091049d))) (q (w 0x2c00180070012 0x3c00485f7000a 0x2f44784003800a 0x3a0400e800311ce) (w 0x10006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s2599273 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3899,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R Z2911 u116 116)⟩,⟨⟨Z181,Z3996,Z181,Z181⟩,(R u121 Z1265 121),(R u108 Z2145 108),(R Z3259 u123 123)⟩,⟨⟨(R Z533 u15 15),Z4086,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u85 Z1487 85),Z2369,Z3514⟩,⟨Z894,(R u114 Z1755 114),(R u37 (R u21 Z2716 21) 37),Z3739⟩⟩,⟨⟨⟨Z35,Z3921,Z35,Z35⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z349 u69 69),Z4014,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1325,(R Z2222 u123 123),(R Z3316 u96 96)⟩,⟨⟨Z593,Z4109,Z593,Z593⟩,Z1518,(R u79 Z2412 79),Z3574⟩,⟨Z944,Z1808,Z2794,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2028,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1367 u59 59),(R u108 Z2269 108),Z3352⟩,⟨⟨(R u16 Z683 16),Z4128,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1571,(R u108 Z2478 108),Z3641⟩,⟨Z982,(R Z1842 u44 44),Z2837,Z3827⟩⟩,⟨⟨⟨Z139,(R (R Z3958 u60 60) u78 78),Z139,Z139⟩,Z1214,(R u57 Z2070 57),(R Z3210 u122 122)⟩,⟨⟨Z480,Z4053,Z480,Z480⟩,Z1428,Z2329,Z3447⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4152,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3689⟩,⟨Z1017,(R u101 Z1892 101),Z2872,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3905,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨Z186,Z4000,Z186,Z186⟩,(R u121 Z1277 121),Z2170,Z3291⟩,⟨⟨(R u79 Z544 79),Z4096,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1496,(R Z2379 u78 78),Z3521⟩,⟨Z920,Z1765,(R u101 (R u85 Z2742 85) 101),Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,(R Z1337 u122 122),(R u108 Z2257 108),Z3321⟩,⟨⟨(R u108 Z606 108),Z4113,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1544,(R u79 Z2424 79),Z3579⟩,⟨Z956,Z1813,(R u114 Z2798 114),Z3792⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3944 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,Z2045,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,Z1375,(R u108 Z2274 108),Z3412⟩,⟨⟨(R u79 Z762 79),Z4132,(R u79 Z762 79),(R u79 Z762 79)⟩,(R u79 Z1596 79),(R u121 (R u114 Z2516 114) 121),Z3653⟩,⟨Z988,(R u108 Z1846 108),Z2841,Z3831⟩⟩,⟨⟨⟨Z156,Z3982,Z156,Z156⟩,Z1221,(R u121 Z2100 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,Z1435,Z2339,Z3475⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R Z4156 u60 60),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,(R u101 (R u65 Z1698 65) 101),Z2639,Z3710⟩,⟨(R Z1037 u116 116),(R u101 Z1898 101),(R Z2883 u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4006,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1294,(R (R Z2193 u44 44) u59 59),Z3296⟩,⟨⟨Z554,Z4100,Z554,Z554⟩,Z1507,Z2383,Z3546⟩,⟨(R u114 Z925 114),Z1774,Z2767,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3930,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),Z2011,(R u121 Z3137 121)⟩,⟨⟨Z406,Z4023,Z406,Z406⟩,Z1341,(R u108 Z2261 108),Z3327⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4119,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R (R Z1552 u78 78) u96 96),Z2435,Z3615⟩,⟨Z967,Z1821,Z2812,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3949 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1193 32),Z2051,Z3194⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,(R Z1389 u123 123),(R u37 Z2290 37),Z3430⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4137,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,(R Z1601 u96 96),(R (R u114 Z2592 114) u122 122),Z3660⟩,⟨Z1001,(R u108 Z1855 108),Z2851,Z3837⟩⟩,⟨⟨⟨Z161,Z3986,Z161,Z161⟩,(R Z1230 u96 96),Z2112,(R Z3237 u59 59)⟩,⟨⟨(R Z510 u78 78),(R Z4062 u60 60),(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1446 u96 96),Z2345,Z3495⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4160,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1723,(R (R Z2645 u116 116) u123 123),Z3716⟩,⟨(R Z1041 u116 116),(R u37 Z1907 37),Z2888,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3915 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z335 79),Z4010,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2200 108),Z3304⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,(R u32 Z1513 32),Z2399,Z3568⟩,⟨Z930,Z1788,(R u114 Z2790 114),Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),Z2022,(R u121 Z3150 121)⟩,⟨⟨Z429,Z4028,Z429,Z429⟩,(R (R Z1363 u28 28) u59 59),(R u108 Z2265 108),Z3337⟩,⟨⟨(R u79 Z657 79),Z4123,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u32 Z1558 32),(R u108 Z2462 108),Z3620⟩,⟨Z971,Z1831,Z2823,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3954 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1200 32),Z2057,(R Z3205 u122 122)⟩,⟨⟨Z475,(R Z4047 u60 60),Z475,Z475⟩,(R Z1393 u123 123),(R u101 Z2313 101),Z3437⟩,⟨⟨(R u79 Z776 79),Z4148,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u32 (R u16 Z1620 16) 32),Z2607,Z3666⟩,⟨(R Z1013 u28 28),(R u37 (R Z1888 u5 5) 37),Z2862,Z3861⟩⟩,⟨⟨⟨Z172,Z3992,Z172,Z172⟩,(R u57 Z1242 57),(R Z2139 u44 44),Z3251⟩,⟨⟨Z521,Z4080,Z521,Z521⟩,(R u85 Z1478 85),Z2351,Z3508⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4164,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1737 u50 50),Z2657,Z3722⟩,⟨(R u85 Z1061 85),(R u37 Z1913 37),(R Z2906 u116 116),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3900,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1073 85),(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨Z183,Z3997,Z183,Z183⟩,(R u121 Z1268 121),Z2152,(R Z3260 u123 123)⟩,⟨⟨(R u79 Z539 79),Z4090,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u85 Z1488 85),Z2372,Z3515⟩,⟨Z897,(R u114 Z1757 114),(R u37 (R u21 Z2719 21) 37),Z3742⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3922,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z3105⟩,⟨⟨(R u16 Z370 16),Z4015,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1328,(R u108 Z2252 108),Z3317⟩,⟨⟨(R u108 Z595 108),Z4110,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1519,Z2416,Z3575⟩,⟨Z945,Z1810,Z2795,Z3787⟩⟩,⟨⟨⟨Z87,(R Z3941 u78 78),Z87,Z87⟩,(R u85 Z1169 85),Z2030,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4033,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1368,(R u108 Z2270 108),Z3353⟩,⟨⟨(R u16 Z684 16),Z4129,(R u16 Z684 16),(R u16 Z684 16)⟩,(R u79 Z1591 79),(R Z2485 u80 80),Z3645⟩,⟨Z983,(R Z1843 u44 44),Z2838,Z3828⟩⟩,⟨⟨⟨Z141,(R Z3959 u78 78),Z141,Z141⟩,Z1215,(R u57 Z2074 57),Z3211⟩,⟨⟨Z481,Z4054,Z481,Z481⟩,Z1429,Z2330,Z3449⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4153,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3696⟩,⟨Z1020,(R u101 Z1894 101),(R Z2880 u64 64),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z1957,(R u57 Z2927 57)⟩,⟨⟨Z187,Z4003,Z187,Z187⟩,(R u121 Z1280 121),Z2181,Z3292⟩,⟨⟨(R u79 Z545 79),(R Z4097 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1500,(R Z2380 u78 78),Z3524⟩,⟨(R u114 Z922 114),Z1770,(R u101 (R u85 Z2745 85) 101),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u57 Z3117 57)⟩,⟨⟨(R Z403 u80 80),Z4020,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1338 u122 122),(R u108 Z2258 108),Z3322⟩,⟨⟨(R u108 Z611 108),Z4114,(R u108 Z611 108),(R u108 Z611 108)⟩,(R (R Z1547 u78 78) u96 96),(R u79 Z2427 79),Z3591⟩,⟨Z957,Z1817,Z2803,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3945 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1187 32),Z2046,Z3186⟩,⟨⟨Z462,Z4039,Z462,Z462⟩,Z1378,(R u37 Z2278 37),Z3415⟩,⟨⟨(R u79 Z767 79),Z4134,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1597,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3654⟩,⟨Z989,Z1848,Z2842,Z3832⟩⟩,⟨⟨⟨Z157,Z3983,Z157,Z157⟩,Z1224,(R u121 Z2102 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z501,Z4059,Z501,Z501⟩,Z1436,Z2340,Z3488⟩,⟨⟨(R u16 (R Z799 u15 15) 16),(R Z4157 u60 60),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2641 u116 116) u123 123),Z3712⟩,⟨(R Z1038 u116 116),(R u101 Z1901 101),(R Z2884 u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨⟨Z300,Z4007,Z300,Z300⟩,Z1305,(R (R Z2194 u44 44) u59 59),Z3298⟩,⟨⟨(R u79 Z555 79),Z4101,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1510,Z2387,Z3563⟩,⟨(R u114 Z927 114),Z1782,Z2768,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3931,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1154,Z2016,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z408 1),Z4024,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1353,(R u108 Z2262 108),Z3328⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4120,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1553,(R u16 Z2439 16),Z3616⟩,⟨Z968,Z1822,Z2813,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3950 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1195,Z2052,Z3198⟩,⟨⟨Z471,Z4044,Z471,Z471⟩,(R Z1390 u123 123),Z2299,Z3432⟩,⟨⟨(R (R u79 Z773 79) u80 80),(R Z4138 u60 60),(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,(R u32 Z1608 32),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3661⟩,⟨Z1005,(R u108 Z1859 108),Z2855,Z3840⟩⟩,⟨⟨⟨Z162,Z3989,Z162,Z162⟩,(R Z1232 u96 96),Z2117,Z3239⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,(R u21 Z1449 21),Z2346,Z3500⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4161,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1725,(R Z2646 u123 123),Z3718⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),Z2894,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3917,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z343 79),(R Z4011 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2201 108),Z3307⟩,⟨⟨(R u16 Z566 16),Z4105,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u32 Z1514 32),(R Z2404 u15 15),Z3569⟩,⟨Z936,Z1797,(R u114 Z2791 114),Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3936,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),Z2023,Z3155⟩,⟨⟨(R u65 Z434 65),Z4029,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1364 u28 28) u59 59),(R u108 Z2266 108),Z3339⟩,⟨⟨(R u79 Z660 79),Z4124,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u32 Z1560 32),(R u108 Z2467 108),Z3632⟩,⟨Z972,Z1834,Z2824,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3955 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1201,Z2058,(R Z3206 u122 122)⟩,⟨⟨Z477,Z4048,Z477,Z477⟩,Z1422,(R u101 Z2317 101),Z3439⟩,⟨⟨(R u16 Z788 16),Z4149,(R u16 Z788 16),(R u16 Z788 16)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2610,Z3668⟩,⟨(R Z1014 u28 28),(R u101 Z1889 101),Z2863,Z3866⟩⟩,⟨⟨⟨Z175,Z3993,Z175,Z175⟩,(R u57 Z1245 57),(R (R Z2140 u44 44) u58 58),Z3252⟩,⟨⟨Z522,Z4082,Z522,Z522⟩,(R u85 Z1481 85),Z2353,Z3509⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4165 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u114 Z1750 114),Z2666,Z3724⟩,⟨(R u85 Z1062 85),(R u101 Z1932 101),(R Z2907 u116 116),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3901,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨Z184,Z3998,Z184,Z184⟩,(R u121 Z1271 121),(R u108 Z2154 108),(R Z3262 u123 123)⟩,⟨⟨Z541,Z4093,Z541,Z541⟩,(R u85 Z1490 85),(R Z2377 u78 78),Z3517⟩,⟨(R Z906 u50 50),(R u114 Z1758 114),(R u37 (R u21 Z2720 21) 37),Z3746⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3923,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R u57 Z3106 57)⟩,⟨⟨(R Z400 u80 80),Z4016,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1331,(R u108 Z2255 108),Z3318⟩,⟨⟨(R u108 Z600 108),(R Z4111 u60 60),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1520,(R u79 Z2417 79),Z3577⟩,⟨Z946,Z1811,(R u114 Z2796 114),Z3789⟩⟩,⟨⟨⟨Z88,(R Z3942 u78 78),Z88,Z88⟩,(R u85 Z1170 85),Z2034,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4034,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1369,(R u108 Z2271 108),Z3401⟩,⟨⟨(R u16 Z687 16),(R Z4130 u60 60),(R u16 Z687 16),(R u16 Z687 16)⟩,Z1592,Z2488,Z3651⟩,⟨Z984,(R Z1844 u44 44),Z2839,Z3829⟩⟩,⟨⟨⟨Z149,(R Z3960 u78 78),Z149,Z149⟩,Z1218,(R u57 Z2076 57),Z3227⟩,⟨⟨Z488,Z4055,Z488,Z488⟩,Z1430,Z2335,Z3470⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4154,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59),Z3707⟩,⟨Z1023,(R u101 Z1895 101),(R Z2881 u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3907,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z1958,(R u57 Z2928 57)⟩,⟨⟨Z189,Z4004,Z189,Z189⟩,Z1282,Z2188,Z3293⟩,⟨⟨Z546,(R Z4098 u60 60),Z546,Z546⟩,(R u32 Z1501 32),(R Z2381 u78 78),Z3525⟩,⟨Z923,Z1771,(R u101 (R u85 Z2746 85) 101),Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u57 Z3118 57)⟩,⟨⟨(R Z404 u80 80),Z4021,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1339 u122 122),(R u108 Z2259 108),Z3325⟩,⟨⟨(R Z612 u80 80),Z4115,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1549 u78 78) u96 96),(R u79 Z2428 79),Z3613⟩,⟨Z959,Z1818,Z2806,Z3795⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3947 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,Z2049,Z3192⟩,⟨⟨Z463,Z4040,Z463,Z463⟩,Z1381,(R u37 Z2285 37),Z3424⟩,⟨⟨(R u79 Z769 79),Z4135,(R u79 Z769 79),(R u79 Z769 79)⟩,(R u79 Z1598 79),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3656⟩,⟨Z992,(R u108 Z1849 108),Z2849,Z3833⟩⟩,⟨⟨⟨Z158,Z3984,Z158,Z158⟩,Z1227,(R u121 Z2106 121),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z505,Z4060,Z505,Z505⟩,Z1440,Z2341,Z3489⟩,⟨⟨Z830,Z4158,Z830,Z830⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2642 u116 116) u123 123),Z3713⟩,⟨(R Z1039 u116 116),(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z331 79),Z4008,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3301⟩,⟨⟨Z558,Z4102,Z558,Z558⟩,(R u32 Z1511 32),Z2388,Z3564⟩,⟨(R u114 Z928 114),Z1783,(R Z2776 u50 50),Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3933,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2017,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z411 1),Z4025,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1355,(R u108 Z2263 108),Z3331⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4121 u60 60),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u32 Z1554 32),(R u16 Z2444 16),Z3617⟩,⟨Z969,Z1824,Z2814,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3951 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1197 32),Z2054,Z3199⟩,⟨⟨Z472,Z4045,Z472,Z472⟩,(R Z1391 u123 123),(R u101 Z2304 101),Z3433⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4139,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R u32 (R u16 Z1609 16) 32),Z2594,Z3663⟩,⟨(R Z1010 u28 28),(R Z1867 u116 116),Z2856,Z3841⟩⟩,⟨⟨⟨Z163,Z3990,Z163,Z163⟩,Z1235,Z2135,Z3245⟩,⟨⟨Z516,Z4064,Z516,Z516⟩,Z1470,Z2347,Z3501⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4162 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1727,Z2653,Z3719⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z2900,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3918 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u79 Z344 79),(R Z4012 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1316,(R u108 Z2205 108),(R Z3313 u96 96)⟩,⟨⟨(R u16 Z570 16),Z4107,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u32 Z1515 32),(R Z2406 u15 15),Z3570⟩,⟨Z941,Z1799,(R u114 Z2792 114),Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3937 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),Z2024,Z3158⟩,⟨⟨(R u65 Z437 65),Z4030,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1365 u28 28) u59 59),(R u108 Z2267 108),Z3341⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4126,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u32 Z1562 32),(R u108 Z2472 108),Z3637⟩,⟨Z980,(R Z1839 u44 44),Z2829,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3956 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1202 32),Z2059,(R Z3207 u122 122)⟩,⟨⟨Z478,Z4049,Z478,Z478⟩,Z1423,(R u101 Z2320 101),Z3441⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4150,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,Z1659,Z2613,Z3670⟩,⟨(R Z1015 u28 28),(R u101 Z1890 101),Z2869,Z3868⟩⟩,⟨⟨⟨Z177,Z3994,Z177,Z177⟩,(R u57 Z1248 57),(R (R Z2141 u44 44) u58 58),Z3257⟩,⟨⟨Z528,Z4084,Z528,Z528⟩,(R u85 Z1482 85),Z2358,Z3510⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4166 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u114 Z1752 114),(R (R Z2669 u50 50) u60 60),Z3735⟩,⟨(R u85 Z1064 85),(R u101 Z1934 101),(R Z2908 u116 116),(R Z3896 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3902,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1076,(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨Z185,Z3999,Z185,Z185⟩,(R u121 Z1274 121),(R Z2168 u122 122),(R Z3263 u123 123)⟩,⟨⟨(R u79 Z543 79),Z4095,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u85 Z1493 85),(R Z2378 u78 78),Z3519⟩,⟨(R Z908 u50 50),Z1760,(R u101 (R u85 Z2736 85) 101),Z3747⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3924,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R u101 Z1996 101),(R u57 Z3111 57)⟩,⟨⟨(R Z401 u80 80),Z4017,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1336 u122 122),(R u108 Z2256 108),Z3319⟩,⟨⟨(R u108 Z601 108),Z4112,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1533,(R u79 Z2418 79),Z3578⟩,⟨Z954,Z1812,(R u114 Z2797 114),Z3791⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3943 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2035,(R Z3183 u58 58)⟩,⟨⟨Z455,Z4037,Z455,Z455⟩,Z1372,(R u108 Z2273 108),Z3403⟩,⟨⟨(R u79 Z761 79),Z4131,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u79 Z1595 79),(R Z2511 u50 50),Z3652⟩,⟨Z985,Z1845,Z2840,Z3830⟩⟩,⟨⟨⟨Z151,Z3981,Z151,Z151⟩,Z1220,(R u121 Z2096 121),Z3231⟩,⟨⟨Z495,Z4056,Z495,Z495⟩,Z1434,Z2336,Z3471⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4155,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,(R u101 (R u65 Z1692 65) 101),Z2636,Z3708⟩,⟨Z1036,(R u101 Z1896 101),Z2882,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z285,Z4005,Z285,Z285⟩,Z1288,(R (R Z2191 u44 44) u59 59),Z3295⟩,⟨⟨(R u79 Z550 79),Z4099,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1504 32),Z2382,Z3536⟩,⟨(R u114 Z924 114),Z1773,Z2753,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3929,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R u121 Z3132 121)⟩,⟨⟨(R Z405 u80 80),Z4022,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1340 u122 122),(R u108 Z2260 108),Z3326⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,(R (R Z1550 u78 78) u96 96),Z2429,Z3614⟩,⟨Z962,Z1819,Z2811,Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3948 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1191 32),Z2050,Z3193⟩,⟨⟨Z466,Z4041,Z466,Z466⟩,Z1384,(R u37 Z2287 37),Z3428⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4136,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,(R u79 Z1599 79),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3658⟩,⟨Z996,(R u108 Z1853 108),Z2850,Z3835⟩⟩,⟨⟨⟨Z160,Z3985,Z160,Z160⟩,(R Z1229 u96 96),(R u121 Z2109 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z507 u78 78),Z4061,(R Z507 u78 78),(R Z507 u78 78)⟩,(R Z1441 u96 96),Z2342,Z3491⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4159,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1712,(R (R Z2644 u116 116) u123 123),Z3715⟩,⟨(R Z1040 u116 116),(R u37 Z1906 37),Z2887,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1105 85),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z334 79),Z4009,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2197 108),Z3302⟩,⟨⟨Z562,Z4103,Z562,Z562⟩,(R u32 Z1512 32),Z2394,Z3566⟩,⟨(R u114 Z929 114),Z1785,(R Z2778 u50 50),Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3934,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),Z2019,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z417 1),Z4027,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1358,(R u108 Z2264 108),Z3333⟩,⟨⟨(R u79 Z656 79),Z4122,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u32 Z1557 32),(R (R Z2456 u44 44) u64 64),Z3619⟩,⟨Z970,Z1825,Z2815,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3952 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1199 32),Z2056,Z3204⟩,⟨⟨Z474,Z4046,Z474,Z474⟩,(R Z1392 u123 123),(R u101 Z2307 101),Z3436⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4140,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,(R u32 (R u16 Z1614 16) 32),Z2604,Z3665⟩,⟨(R Z1011 u28 28),(R u37 Z1873 37),Z2859,Z3854⟩⟩,⟨⟨⟨Z164,Z3991,Z164,Z164⟩,(R u57 Z1239 57),(R (R Z2138 u44 44) u58 58),Z3246⟩,⟨⟨Z520,Z4079,Z520,Z520⟩,(R u85 Z1475 85),Z2348,Z3505⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4163,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1735 u50 50),Z2654,Z3721⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),Z2905,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3920,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),Z1983,(R u108 Z3097 108)⟩,⟨⟨(R u79 Z346 79),Z4013,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1319,Z2211,(R Z3314 u96 96)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4108,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u32 Z1516 32),Z2411,Z3572⟩,⟨Z943,Z1801,Z2793,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3938,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),Z2025,Z3166⟩,⟨⟨(R u65 Z441 65),(R Z4031 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1366 u28 28) u59 59),(R u108 Z2268 108),Z3351⟩,⟨⟨Z677,Z4127,Z677,Z677⟩,Z1566,(R u108 Z2473 108),Z3639⟩,⟨Z981,(R Z1840 u44 44),Z2830,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3957 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1205,(R u57 Z2067 57),(R Z3209 u122 122)⟩,⟨⟨Z479,Z4052,Z479,Z479⟩,Z1424,Z2325,Z3443⟩,⟨⟨(R u16 Z790 16),(R Z4151 u60 60),(R u16 Z790 16),(R u16 Z790 16)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3680⟩,⟨Z1016,(R u101 Z1891 101),Z2871,Z3873⟩⟩,⟨⟨⟨Z178,Z3995,Z178,Z178⟩,(R u57 Z1251 57),(R (R Z2143 u44 44) u58 58),(R Z3258 u123 123)⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,(R u85 Z1484 85),Z2361,Z3512⟩,⟨⟨Z883,Z4167,Z883,Z883⟩,(R u114 Z1754 114),(R u37 (R u21 Z2710 21) 37),Z3737⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),(R Z2910 u116 116),Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
