import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136355548954736) (lf 57349) (lf 57349)) (lf 62125695639569) (lf 14966989007) (lf 62129722499121)) (node (lf 11745222791) (lf 101717107974313) (lf 52232641470487) (lf 140204511707326)) (node (lf 6241624085) (lf 11732417495893935570990) (lf 139103322218709) (lf 3260743)) (node (lf 26391030841352) (lf 56630687948871) (lf 60480052543558) (lf 100066832859176))) (node (node (lf 9463472261) (lf 8855301943827497287824) (lf 62128917192777) (lf 2056403)) (node (lf 1543675923) (lf 8254890043) (lf 136903762043093) (lf 3326217)) (node (lf 6509830161) (lf 140200551833775) (lf 12913288357382577635406) (lf 3293535)) (node (lf 7315267629) (lf 1646665) (lf 2040049) (lf 138550545711156))) (node (node (lf 10134560903) (lf 32988906012708) (lf 132506252353737) (lf 17114833147)) (node (lf 5704687637) (lf 4362575931) (lf 8255168603) (lf 3309861)) (node (lf 12148088997) (lf 106115691389089) (lf 17114587343) (lf 3342703)) (node (lf 3288719399) (lf 1794255) (lf 139104396091565) (lf 126456722931776))) (node (node (lf 9740205138888510980100) (lf 34638307680279) (lf 14698602707) (lf 139105000063196)) (node (lf 14429905047) (lf 139101174472891) (lf 6241869909) (lf 3309873)) (node (lf 10847144912193109417990) (lf 117111747322053) (lf 8302034753247350751392) (lf 136349106503696)) (node (lf 16040583343) (lf 13758931085) (lf 13503584176538181550126) (lf 136353669906516)))) (node (node (node (node (lf 1106053) (lf 139654620758136) (lf 1106053) (lf 1106053)) (lf 106114751783081) (lf 16040714439) (lf 62129789599792)) (node (lf 26940249612297) (lf 136901614297257) (lf 47834259308566) (lf 3162371)) (node (lf 14966595735) (lf 12953575611) (lf 1135030266232520908) (lf 3195211)) (node (lf 385069) (lf 12027736550504854511622) (lf 16040911047) (lf 117659019165736))) (node (node (lf 11074117765) (lf 3959857203) (lf 101553901283135817486237712) (lf 1728691)) (node (lf 3025491222364862709779) (lf 8254873627) (lf 136904298930389) (lf 3211543)) (node (lf 12953329809) (lf 35738356260913) (lf 123710025162959) (lf 3195235)) (node (lf 7315365933) (lf 44535120437257) (lf 2039977) (lf 116560447045686))) (node (node (lf 11208351879) (lf 103915996995733) (lf 8855446076609906933904) (lf 17114816699)) (node (lf 98966046916740) (lf 8389107771) (lf 14967087323) (lf 3227943)) (node (lf 810742502202318980) (lf 7121298999747529801888) (lf 53332689952801) (lf 3195259)) (node (lf 3154436111) (lf 6241787981) (lf 15906480301) (lf 139650862661696))) (node (node (lf 110512261177481) (lf 34088551858198) (lf 50583239802948) (lf 139104060407996)) (node (lf 14698111123) (lf 139101174472877) (lf 6510321749) (lf 3211583)) (node (lf 100617059360903) (lf 13490495621) (lf 1013430876934635680) (lf 1490998)) (node (lf 35737416622121) (lf 8707854109071898083468) (lf 140203907735727) (lf 126458199326806)))) (node (node (node (lf 1089541) (lf 106114751766697) (lf 8781650092566125265038) (lf 1007715)) (node (lf 2951695242168969052172) (lf 136902151184553) (lf 122609976533143) (lf 3227907)) (node (lf 855771900466610318) (lf 140200686117047) (lf 69825498701915) (lf 3342667)) (node (lf 1433773) (lf 118210990497927) (lf 1071983720075411622) (lf 138549740404776))) (node (node (lf 7231862348606289805445) (lf 11289668611578937106450) (lf 114912858284177) (lf 2056315)) (node (lf 14161240211) (lf 16845873339) (lf 1117012018962530504) (lf 3244315)) (node (lf 1351717) (lf 292768064666468384) (lf 15101321423) (lf 3178861)) (node (lf 11879686285) (lf 43985364615176) (lf 1941613) (lf 131953610063926))) (node (node (lf 13356032135) (lf 103915996881045) (lf 6107603027) (lf 68727664902236)) (node (lf 47832446984199) (lf 4362575917) (lf 14698569883) (lf 3162411)) (node (lf 56628003282983) (lf 869299194036617376) (lf 53332622835744) (lf 3342715)) (node (lf 4058562945784431820814) (lf 5167947789) (lf 62129856897103) (lf 126457259802696))) (node (node (lf 9887797121270329483268) (lf 101717107859607) (lf 119311307415701) (lf 69826438225983)) (node (lf 4093911067) (lf 1564735) (lf 68725718556749) (lf 3350935)) (node (lf 1035923583082487942) (lf 954875284611965060) (lf 1941669) (lf 1753174)) (node (lf 62125695688721) (lf 7449747535) (lf 131407143362735) (lf 126458870415456)))) (node (node (node (lf 4630618117) (lf 132504104607913) (lf 62128917192783) (lf 811059)) (node (lf 7674638256168252850316) (lf 1116998273120764072) (lf 999917878962077846) (lf 3326211)) (node (lf 999903581619536014) (lf 12819325111) (lf 69825364451415) (lf 3293523)) (node (lf 1417261) (lf 127008023044231) (lf 1892521) (lf 109963242962996))) (node (node (lf 4764803079) (lf 12550856883) (lf 123709085556937) (lf 8523833435)) (node (lf 5704425491) (lf 16845856923) (lf 6376104027) (lf 3178789)) (node (lf 1315075283132653572) (lf 35738289045536) (lf 17114587355) (lf 3211631)) (node (lf 12684992653) (lf 745551) (lf 1639371844329504812) (lf 109964048269376))) (node (node (lf 40134925950983) (lf 846776247694688404) (lf 12470404365078758055954) (lf 68726725247036)) (node (lf 14429642899) (lf 68723570810925) (lf 53332555817045) (lf 3309867)) (node (lf 56628540203047) (lf 46734143692805) (lf 123710025179297) (lf 105562780467216)) (node (lf 16040468655) (lf 14832771277) (lf 69826438291535) (lf 117661971955796))) (node (node (lf 9731956871) (lf 828762948696850582) (lf 972894631594852500) (lf 69826371108926)) (node (lf 4093911061) (lf 69823350956087) (lf 123709890978005) (lf 3342661)) (node (lf 26940786663433) (lf 43435608825863) (lf 1892455) (lf 2031736)) (node (lf 35737416605713) (lf 7449862223) (lf 1974385) (lf 131956831289446))))) (node (node (node (node (node (lf 155653) (lf 138554572243056) (lf 155653) (lf 155653)) (lf 62126769446929) (lf 16040730831) (lf 62129789829200)) (node (lf 13892968591) (lf 136901614297269) (lf 52232641372183) (lf 140204511576254)) (node (lf 270233571573268492) (lf 11732696719620923932718) (lf 139103322218701) (lf 3293511)) (node (lf 26391030824968) (lf 56630687883271) (lf 60480052543526) (lf 105564391079976))) (node (node (lf 10000343173) (lf 8855301943827363070096) (lf 53331750363153) (lf 2056371)) (node (lf 3422724115) (lf 4228341811) (lf 123709622509769) (lf 3178765)) (node (lf 6510092321) (lf 17114325175) (lf 123710025195735) (lf 3318163)) (node (lf 4094009381) (lf 44535120453701) (lf 1974473) (lf 139650057355316))) (node (node (lf 11208302727) (lf 32988906012692) (lf 123709085524113) (lf 16980599003)) (node (lf 46732801122309) (lf 68723839311931) (lf 6376087579) (lf 3326245)) (node (lf 12148121765) (lf 106115557171377) (lf 1843297) (lf 3252619)) (node (lf 4228259887) (lf 14631420108) (lf 132507057627309) (lf 131954281152576))) (node (node (lf 9740205152082650513412) (lf 30239992635415) (lf 14430134419) (lf 139105000063164)) (node (lf 118209782145159) (lf 139100906021045) (lf 8389369947) (lf 3326257)) (node (lf 100617059377319) (lf 13758963909) (lf 1013431976714764448) (lf 139647641436176)) (node (lf 16040452239) (lf 15906611405) (lf 140203907735783) (lf 138552693194836)))) (node (node (node (lf 1204357) (lf 97318524493969) (lf 13893165199) (lf 62129655382064)) (node (lf 1771031555610981269512) (lf 106115288703145) (lf 51682885550102) (lf 3187075)) (node (lf 12819062935) (lf 140200686117051) (lf 1135028616763703500) (lf 3244363)) (node (lf 483373) (lf 118211393167559) (lf 16040911015) (lf 126455112319016))) (node (node (lf 13221601413) (lf 3557187603) (lf 101553901350691461298487312) (lf 137454121795762)) (node (lf 10134659219) (lf 4501284810151336230938) (lf 136903762026697) (lf 3227927)) (node (lf 15100813457) (lf 35738356260897) (lf 140202833862871) (lf 3228003)) (node (lf 3984766962290204639244) (lf 43985364631620) (lf 1646761) (lf 117659958689846))) (node (node (lf 13355835527) (lf 103916265447589) (lf 8855446076609772716176) (lf 1144052860663316666)) (node (lf 116558232961156) (lf 35738221977645) (lf 16846135515) (lf 3260711)) (node (lf 1368103) (lf 869299194305118384) (lf 53332622934096) (lf 3219847)) (node (lf 7449468967) (lf 7315529805) (lf 1135039063399170220) (lf 116561655005256))) (node (node (lf 900812293645844612) (lf 30239925518358) (lf 50583239802900) (lf 2089087)) (node (lf 14698373275) (lf 139100905971885) (lf 68725987057741) (lf 3277119)) (node (lf 127005875364007) (lf 14295867589) (lf 23757373539) (lf 1572928)) (node (lf 26941189333009) (lf 1695823) (lf 132507191861423) (lf 131955757547606)))) (node (node (node (lf 1409359877) (lf 106114751766673) (lf 1712209) (lf 1007699)) (node (lf 6493974569610265067656) (lf 864792845495992488) (lf 999917878962176198) (lf 3252619)) (node (lf 999887088542466190) (lf 12953575599) (lf 53332690001999) (lf 3178833)) (node (lf 1532077) (lf 127008023109831) (lf 1974503) (lf 139649252048936))) (node (node (lf 1105927) (lf 12282405043) (lf 132506252353743) (lf 8523849851)) (node (lf 7748434236364146507923) (lf 12819325083) (lf 1117015867454570696) (lf 3277083)) (node (lf 29140078370853) (lf 35738289143856) (lf 17114603743) (lf 3244397)) (node (lf 15906250925) (lf 7969930299079227113608) (lf 68727060930637) (lf 136351656640566))) (node (node (lf 7305658333200028598407) (lf 846777897163571364) (lf 5704933395) (lf 68727664902204)) (node (lf 1252030384766599174) (lf 68723839311917) (lf 16846119067) (lf 3195179)) (node (lf 30239321546759) (lf 869298094524989600) (lf 53332488618016) (lf 1179664)) (node (lf 11879702695) (lf 7315628109) (lf 62129856897071) (lf 131954818023496))) (node (node (lf 95117487743109) (lf 100617327796375) (lf 121510330671253) (lf 69827176546398)) (node (lf 4093861909) (lf 35738356244535) (lf 6241820749) (lf 3178821)) (node (lf 1384489) (lf 1630279) (lf 1613989) (lf 1835104)) (node (lf 35737416605737) (lf 6375989319) (lf 140203773255855) (lf 131956428636256)))) (node (node (node (lf 2483200005) (lf 132504104607889) (lf 53331750395977) (lf 679987)) (node (lf 7674638256168252850312) (lf 1531963) (lf 999917328870719638) (lf 3350935)) (node (lf 999903581216882830) (lf 140200551866551) (lf 69825364418639) (lf 3211615)) (node (lf 3288703013) (lf 963883583378350214) (lf 16175128777) (lf 123157382692916))) (node (node (lf 2617434119) (lf 12282388627) (lf 114912724066449) (lf 8523833403)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 6241869907) (lf 3195173)) (node (lf 1315079681447600132) (lf 35738154827808) (lf 140202699579599) (lf 3244399)) (node (lf 15906349229) (lf 181425459019852) (lf 1639378441399271468) (lf 116561118134336))) (node (node (lf 40134925950981) (lf 846777897163456660) (lf 14430150867) (lf 139105067180253)) (node (lf 118209782145171) (lf 8389107765) (lf 68725987057755) (lf 3326251)) (node (lf 56628540137479) (lf 46734412128261) (lf 123709890961617) (lf 116557896908816)) (node (lf 12819226791) (lf 15906513101) (lf 69826438291503) (lf 123159530176596))) (node (node (lf 11745239183) (lf 855785096552431766) (lf 990909030104334484) (lf 140204578824415)) (node (lf 6241394709) (lf 69823350956079) (lf 139103322218715) (lf 3162439)) (node (lf 26940786647049) (lf 56630687899719) (lf 61029808365639) (lf 2064508)) (node (lf 62126769446957) (lf 7449731087) (lf 62129856946257) (lf 136354877866086))))) (node (node (node (node (node (lf 155655) (lf 139654083887216) (lf 155655) (lf 155655)) (lf 91880723694654925561987088) (lf 14027448463) (lf 62129789829168)) (node (lf 927837190414786694) (lf 106115288719529) (lf 51682885648454) (lf 140203706269886)) (node (lf 414364153214615564) (lf 11732696719070832541742) (lf 139103053717709) (lf 3342663)) (node (lf 12416524453) (lf 12027664488512367419398) (lf 56631426072614) (lf 109962437656616))) (node (node (lf 11074084997) (lf 1466419) (lf 62127843385361) (lf 1859795)) (node (lf 1812127763) (lf 4228341787) (lf 136904298930391) (lf 3211535)) (node (lf 53330676293649) (lf 17114325167) (lf 140202833862875) (lf 3342687)) (node (lf 3020201997) (lf 40136939708425) (lf 1974441) (lf 105565330604086))) (node (node (lf 13355786375) (lf 29140413874196) (lf 132506252353681) (lf 16980598971)) (node (lf 117110136283283) (lf 4094124085) (lf 8255135771) (lf 3162407)) (node (lf 11611185285) (lf 106115557171361) (lf 53332690051153) (lf 3162491)) (node (lf 7449485359) (lf 1679437) (lf 16980484301) (lf 136352327729216))) (node (node (lf 110510650499207) (lf 34638307581975) (lf 1744981) (lf 139104999932092)) (node (lf 963870385950048390) (lf 106115557138605) (lf 53332555767885) (lf 3277107)) (node (lf 100616656707719) (lf 14295834821) (lf 1013431976714698912) (lf 1376296)) (node (lf 8781505959783715618958) (lf 14832738445) (lf 132507192058031) (lf 139652204838996)))) (node (node (node (lf 1204359) (lf 106114751783057) (lf 16040845519) (lf 16175177937)) (node (lf 2951623176328392572936) (lf 136902151184565) (lf 119311441649815) (lf 3195139)) (node (lf 12819030159) (lf 106115691372719) (lf 1826911) (lf 3260747)) (node (lf 483375) (lf 113812943986823) (lf 15503777959) (lf 131952670539816))) (node (node (lf 11074183301) (lf 3959873587) (lf 123709085573321) (lf 2039929)) (node (lf 10403094675) (lf 12819341499) (lf 136904298930377) (lf 3277079)) (node (lf 15101075617) (lf 35738356162593) (lf 15101321431) (lf 3309923)) (node (lf 11879686309) (lf 40136872591368) (lf 16174882985) (lf 123157516910646))) (node (node (lf 11208417415) (lf 103916265447573) (lf 1728595) (lf 2072701)) (node (lf 1237015) (lf 4362575925) (lf 14832853147) (lf 3309863)) (node (lf 30239724216359) (lf 869299194305118368) (lf 436900847076114464) (lf 3277179)) (node (lf 4228243471) (lf 6241755205) (lf 1957999) (lf 117661166649416))) (node (node (lf 900812294115631238) (lf 34088551759894) (lf 46734747664404) (lf 69827243663455)) (node (lf 119859250946194) (lf 864795044787683500) (lf 6510321741) (lf 3309887)) (node (lf 127005338427527) (lf 13758931077) (lf 1892579) (lf 1638472)) (node (lf 62125695688745) (lf 5436465223) (lf 140203773452495) (lf 136353804124246)))) (node (node (node (lf 2483101701) (lf 132504104607917) (lf 53331750412361) (lf 1007667)) (node (lf 7674566190327676371080) (lf 1116994424628740264) (lf 999917878962176150) (lf 3260675)) (node (lf 999903581619568790) (lf 140200686117039) (lf 69825498701911) (lf 3211601)) (node (lf 1532079) (lf 118211393151111) (lf 2040039) (lf 100067638165556))) (node (node (lf 1543577607) (lf 12550840499) (lf 123709085573265) (lf 8389615707)) (node (lf 1220629) (lf 16845889723) (lf 1117015867454554312) (lf 3211553)) (node (lf 29139809902597) (lf 35738289143840) (lf 140202699612375) (lf 3309933)) (node (lf 12684992677) (lf 647245) (lf 68727060930605) (lf 138550679928886))) (node (node (lf 1122313) (lf 846777897163571348) (lf 6107619411) (lf 68727664771132)) (node (lf 1252047976952643590) (lf 8389140541) (lf 9224371956933029675162) (lf 3244331)) (node (lf 56628540153895) (lf 1613893) (lf 123710025212121) (lf 92368640737296)) (node (lf 12819243183) (lf 3984911095072614285324) (lf 69826572574799) (lf 136352864600136))) (node (node (lf 112161729912964) (lf 855785096552530086) (lf 990910679573217476) (lf 69827176546366)) (node (lf 6241624091) (lf 69823350956091) (lf 8389369941) (lf 3227973)) (node (lf 26940786663461) (lf 47834058006599) (lf 15906414757) (lf 1884262)) (node (lf 26941055115281) (lf 7449731143) (lf 1080995317645164718) (lf 136354475212896)))) (node (node (node (lf 4630683653) (lf 8855301943827497320616) (lf 62127843418185) (lf 67076786634802)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 123709622509781) (lf 3178761)) (node (lf 1318945) (lf 17114325179) (lf 12913153249393756520526) (lf 3244383)) (node (lf 4094042157) (lf 1035941177416278150) (lf 16175128745) (lf 126455917625396))) (node (node (lf 4764917767) (lf 1482805) (lf 132506252353741) (lf 8255135803)) (node (lf 3556941829) (lf 1548349) (lf 8255152219) (lf 3227941)) (node (lf 99517413531813) (lf 106115691421881) (lf 14967038159) (lf 3285391)) (node (lf 8707709976289488437388) (lf 1695949) (lf 16980517101) (lf 117660629778496))) (node (node (lf 40134926016521) (lf 1499191) (lf 14698586323) (lf 139105067180221)) (node (lf 12282159239) (lf 8389107757) (lf 6510321755) (lf 3178801)) (node (lf 10846928735012546469894) (lf 1459208065542299652) (lf 123709890961569) (lf 117657408552976)) (node (lf 11745419407) (lf 14832738501) (lf 13503521126143398363182) (lf 126458065109076))) (node (node (lf 13892722831) (lf 855784546461073558) (lf 990910679573102740) (lf 140203773386943)) (node (lf 6241624097) (lf 69823216705591) (lf 139103053766869) (lf 3211591)) (node (lf 26391030841380) (lf 47833655336967) (lf 56631493189671) (lf 2080894)) (node (lf 35737416572945) (lf 4058707078566841466894) (lf 62129856946225) (lf 138553901154406))))) (node (node (node (node (node (lf 141838207991812) (lf 138555109113976) (lf 141838207991812) (lf 141838207991812)) (lf 91882494649641645491191824) (lf 14966972615) (lf 508967238280806448)) (node (lf 1187857) (lf 136902151184567) (lf 51682885648406) (lf 1148555359906676926)) (node (lf 10805797015) (lf 106115691405495) (lf 1008927827197329612) (lf 3162443)) (node (lf 6789194545579406164104) (lf 12027736546106405347334) (lf 60480052314150) (lf 116559507521576))) (node (node (lf 10000375941) (lf 3691421747) (lf 62128917192721) (lf 1859763)) (node (lf 3422740499) (lf 8254906427) (lf 123709622493385) (lf 3244303)) (node (lf 1297089473536073744) (lf 1581121) (lf 15101321435) (lf 3162467)) (node (lf 7315234853) (lf 44535120453641) (lf 2040009) (lf 109963377180726))) (node (node (lf 10134610055) (lf 32988905898004) (lf 8855378520966094717072) (lf 17114816731)) (node (lf 117110136283269) (lf 68723570860085) (lf 4501428942933745877018) (lf 3211559)) (node (lf 12148056197) (lf 106115557105825) (lf 53332690051105) (lf 3187075)) (node (lf 4228243495) (lf 5436448837) (lf 16980484269) (lf 138551351017536))) (node (node (lf 110510650499205) (lf 34088551858214) (lf 51132995510293) (lf 1139548160517701820)) (node (lf 1270064576834265106) (lf 139101174472885) (lf 68725987057749) (lf 3309875)) (node (lf 127005875314855) (lf 117111478853765) (lf 1013431976446263456) (lf 1474612)) (node (lf 1450033) (lf 15906480269) (lf 140203907735759) (lf 123159664394326)))) (node (node (node (lf 9798992004) (lf 132504104607919) (lf 16040714383) (lf 1085498367919390896)) (node (lf 2951695233922430500872) (lf 136901614280873) (lf 118211661586583) (lf 3219847)) (node (lf 14966841495) (lf 12953575607) (lf 53332690034775) (lf 3293515)) (node (lf 163831125229612) (lf 127008023060679) (lf 131407143297191) (lf 136350717116456))) (node (node (lf 13221666949) (lf 3691405331) (lf 132505178595529) (lf 16711876792)) (node (lf 10403111059) (lf 12685107355) (lf 1008925627905638600) (lf 3326231)) (node (lf 123708011454609) (lf 35738221944865) (lf 140202833862863) (lf 3342691)) (node (lf 12685025453) (lf 43985364631560) (lf 1117024664419893416) (lf 126456051843126))) (node (node (lf 13355901063) (lf 101716973625493) (lf 5839167571) (lf 68726792364093)) (node (lf 47832446984211) (lf 68723839311925) (lf 16846151899) (lf 3326247)) (node (lf 25841275035655) (lf 869299194305052832) (lf 53332622934048) (lf 3309947)) (node (lf 7449600047) (lf 7315497029) (lf 69826572574823) (lf 123158724870216))) (node (node (lf 900812294115631236) (lf 105015777091735) (lf 50583239688212) (lf 69827243532351)) (node (lf 2214813717) (lf 1135012671898730668) (lf 8389402717) (lf 3326271)) (node (lf 127005875298439) (lf 14295801989) (lf 1941701) (lf 1736788)) (node (lf 62126769446959) (lf 6376005711) (lf 140203773452463) (lf 139652339056726)))) (node (node (node (lf 4630585349) (lf 106114751733905) (lf 62127843434569) (lf 811091)) (node (lf 7674638247921714299016) (lf 1116998273120780456) (lf 972895731106496662) (lf 3293443)) (node (lf 999903581619568782) (lf 17114341567) (lf 69825498701903) (lf 3293521)) (node (lf 12483674284) (lf 127007486173319) (lf 1892553) (lf 105565196386356))) (node (node (lf 2617319431) (lf 12148170899) (lf 132505178595473) (lf 8389615675)) (node (lf 3556941843) (lf 12550824091) (lf 1794139) (lf 3244321)) (node (lf 29140078338053) (lf 292768064666468384) (lf 14967070935) (lf 3342701)) (node (lf 11611185293) (lf 745549) (lf 62129722466349) (lf 139650191573046))) (node (node (lf 22541129293831) (lf 828761849185206420) (lf 5839151123) (lf 563017030879117372)) (node (lf 12282159251) (lf 4094074925) (lf 1810525) (lf 3260715)) (node (lf 56627600613383) (lf 46734412161093) (lf 123710025179345) (lf 100065222246416)) (node (lf 11879702671) (lf 14027432133) (lf 69826572574767) (lf 139651399532616))) (node (node (lf 1216014783430647814) (lf 855785096552530070) (lf 990910679573217428) (lf 69827176415294)) (node (lf 2214764557) (lf 35738356211759) (lf 8389369933) (lf 3293509)) (node (lf 22542605918217) (lf 56630151028807) (lf 129757540286628) (lf 1966192)) (node (lf 62125695672361) (lf 5302181903) (lf 1144046262788145326) (lf 138553498501216)))) (node (node (node (lf 4630814725) (lf 8855234388183685070992) (lf 62128917192781) (lf 2056419)) (node (lf 1204243) (lf 4094124083) (lf 119311441764553) (lf 3211529)) (node (lf 4362346513) (lf 12819292335) (lf 12913288357932669026382) (lf 3277151)) (node (lf 3288702989) (lf 1035945575462789254) (lf 15503794345) (lf 131953475846196))) (node (node (lf 4765048839) (lf 33538661720085) (lf 123709085556881) (lf 13946306041455445753914)) (node (lf 5704425477) (lf 35738222026805) (lf 6376087635) (lf 3260709)) (node (lf 99517145063557) (lf 106115691389105) (lf 17114587351) (lf 3309935)) (node (lf 1433647) (lf 1794253) (lf 139104396091597) (lf 123158187999296))) (node (node (lf 9740061023700435124228) (lf 34638307680295) (lf 14295916691) (lf 139104127525053)) (node (lf 14429642887) (lf 106115557187765) (lf 68725718605909) (lf 3211569)) (node (lf 10847144907794660253702) (lf 1459212463857246212) (lf 1013431976714764496) (lf 131951059927056)) (node (lf 16040452263) (lf 15906480325) (lf 13503584177088541343790) (lf 131955623329876))) (node (node (lf 113811198713999) (lf 106115288719541) (lf 1761367) (lf 140204511707358)) (node (lf 4093812749) (lf 69823216672815) (lf 123709890928845) (lf 3227975)) (node (lf 22542538801160) (lf 56629748359175) (lf 61029808136231) (lf 98967321215016)) (node (lf 62126769446953) (lf 14027448519) (lf 62129856716849) (lf 139653412798566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1212405c37b0909 0x9da406c3810a26 0x18cc33b480f8466 0x204e22784869023) (w 0x194440ac61308d1 0xc2c18a8196902f 0x206630986768617 0x9aa40dc53b0925)) (q (w 0x122a40ec5850c32 0x534133481f86f6 0x1b5409c818f05fe 0x1a4434586930d72) (w 0x19d2410c0070d12 0x188433f48238b9e 0x209e2de8660904b 0x185413448298c86))) (q (q (w 0x20b630d84869057 0x20be330862108ed 0x1982418c22704d1 0x113c23548338c82) (w 0x14a41c58498906b 0x31c1b38478906f 0x8ec11c80ec9073 0x1b2e39e86ca9077)) (q (w 0x20f63be88330ef5 0x20fe3cf85bd0f41 0x21063fb812d0f8d 0xc261848313032d) (w 0x1de43b684ab0edd 0x1db425687728627 0x190433244ab8ef2 0x1fd409687c49087)))) (q (q (q (w 0x211622784848feb 0x1f0c423c5bd1065 0x1e42424c7c70f92 0x212e3c68793108e) (w 0x1a94426c74b0e11 0x213e00080770776 0x1df4428c2e71085 0x1992429c76b0ef6)) (q (w 0x65a42ac64105d6 0xc8c13b4857864a 0x216e2d3877890b3 0xa143b5485d8eda) (w 0x39a42fc7690eca 0x1de2154c4c50552 0xa463b2876b0522 0x19ca262c52d0929))) (q (q (w 0x218e24288618c26 0x21963b2828b0ed5 0x198a433c36108e9 0x8cc42c48698c82) (w 0x21b617c867690d7 0x65a437c6a901a5 0x1aa406a4871827a 0x21d6108819690e7)) (q (w 0x7260e681c904cd 0x199a43bc2270489 0x19a243cc4d70b62 0x188c331487b8b7a) (w 0x1b64391870e90fb 0x65a43fc18f0776 0x220617082e90bd2 0x218a441c0c5001d))))) (q (q (q (q (w 0x19921fbc3f707f6 0x1a6c36d43fb85ce 0xc5c08c46db831e 0x2216322819690c7) (w 0x1aba355c7430d55 0x6b40cb46af8d36 0x22262df8668910f 0x9ea445c391092d)) (q (w 0xc6c0cb488d82c6 0x223e31c86768637 0x1352448c62904f1 0x140c2af48938c86) (w 0x1b6636c818e912b 0x218e096853310c5 0x13bc44bc2db0ca9 0x226e06388829133))) (q (q (w 0xce244ec36508f1 0x18cc32a489f83fe 0x1d9c14187689143 0x229617c83389147) (w 0x902453c2f904cd 0x2d412348a9844e 0x22b630a86549157 0x1212457c61b0485)) (q (w 0x10842a848b18a2a 0x22d6055800e9167 0x22de1dd884d0e71 0xb5419d48b98bba) (w 0x1ddc0ff81231177 0x22fe09188a4917b 0x99a460c2cd0675 0x190433f48c3844e)))) (q (q (q (w 0x231e02e8752918b 0x1b54464c7430d21 0x1bcc1af48cb800e 0x23361dd87070d16) (w 0x233e17182eb032d 0xeec00388c90e15 0x1a34347886e9193 0xbc4133468f800e)) (q (w 0x2346277855290df 0x94a469c0d7001d 0x48c2a948d58286 0x1a6634d869891af) (w 0x65a34dc2370165 0x95418c88d9836a 0x236e119880f04ae 0xcca46ec2d50ca9))) (q (q (w 0x4742a948df85aa 0x238e187827691c3 0xd72472c2d50cb1 0x1c1c473c68b0de6) (w 0x8e40cb48e98776 0x23b6319865091d7 0x152a477c2f91185 0x143424248f18842)) (q (w 0x23d6321862a91e7 0x13a447bc0c108d5 0x1ddc0ff88de91f3 0x23f630a826691f7) (w 0x195247fc1ff0675 0x10842a94901859e 0x2416286848a9207 0x241e0ff82cf0675)))))) (q (q (q (q (q (w 0x602484c649032d 0x10841d7490b83fe 0x243e113826a921b 0x194a488c5b50ca5) (w 0x109c2a849138bfa 0x1a4c3488006922b 0x1a4e30d846a8d23 0x245e0ed81d30695)) (q (w 0xd3a349c6930489 0x1d0248cc1db03a6 0xf3c328491b8db6 0x1a2c39885b8923b) (w 0x9da48fc3bb0e0e 0x94a490c16b11d6 0x232c0c749238466 0x249630a82429197))) (q (q (w 0xb3c493c2270485 0x24ae27385529253 0x63a496c4210755 0x186413346d58daa) (w 0x11ac3098650925f 0x1c2e38583ba9263 0x1952499c2df032d 0x24de23489358c26)) (q (w 0x154a49cc02d04a9 0x94035493b89d2 0x24fe0da8254927b 0x199a4a0c2831245) (w 0xa0c40749438b8e 0x251e30a8676928b 0x1a4a4c4e508d1 0x11aa345c68b0d12)))) (q (q (q (w 0x239c344494b89d2 0xaf41a44689800e 0x2536274854e91cf 0x153a4a7c0cd0915) (w 0x139c2a749518a1a 0x2556374830092a7 0x9b24abc6410d01 0x113c47c495985e2)) (q (w 0xabc0dd82ec92b7 0x11da4aec6650cc2 0x3a4afc0b509ae 0x186c2444961828e) (w 0x6ec15882ee92c7 0x259e191868692cb 0x90a456c8ad0485 0xdcc4a7496985b6))) (q (q (w 0x25ae3198898929f 0x11d24b6c22504ed 0x33408c496f86ca 0x1e2428a879292e3) (w 0x117c11d862a8f13 0x25d6274883492e7 0x25de16d80c10485 0x18aa4bcc45b0929)) (q (w 0x194a15bc2b9056e 0x122215cc5b505b2 0x213438d497b819a 0x1486290884d8776) (w 0xcea042c1dd0109 0xadc076497d8406 0x24ce172893292ff 0x95a4c0c1b505dd))))) (q (q (q (q (w 0x6541774983828e 0x4742b249858322 0x4c4123498789ae 0x262e29685609313) (w 0x18124c6c3ff0ac1 0x1094305498f8b62 0x264e22d84789323 0x20d24cac4f50ca9)) (q (w 0x2666060899789ea 0x12244cdc6170b01 0xd341068932933b 0x1294317499f86a2) (w 0x188c0d682529343 0x11aa0d6c1b30cc6 0x1ec04d49a389ea 0x269e2e78672934b))) (q (q (w 0x65a4d4c4a90c5d 0x14a424949ab8bde 0x8cc49c8940935b 0x118429184929273) (w 0x26be23184969283 0x36c00749b181b6 0xc4429586829367 0x26de2998682936b)) (q (w 0x26e6027805104f1 0x21fa4ddc50b0abd 0x16124dec5d90bb6 0x76c0b849bf8c2e) (w 0x2706314889104ee 0x173c4e1c1550b0d 0x271e3088580938b 0x272628184390ad1)))) (q (q (q (w 0xc224e5c6330ce5 0x27361a68353042a 0x159a4e7c4330acd 0x14a42b349d18a5a) (w 0x15cc23c49d38866 0x275e1b9859093ab 0x135c23e49d98b9a 0x954156898093b7)) (q (w 0x10941d8498184ae 0x74c1a849dd80ba 0xb94499830913bf 0xd4c109830893c3) (w 0x1ec0f249e3869a 0x2784184820d13cb 0x27864f182e51266 0xc1c1868215032d))) (q (q (w 0x12224f3c34d06a6 0x13d445049e9937e 0x27b61b9858493d7 0x9d24f7c307032d) (w 0x12744bc49f18622 0x27ce2d8857692f3 0x221a4fac5bd0cc5 0x95412d823503aa)) (q (w 0x173c4e5488786a6 0x27e6313825293ef 0xec234cc699000d 0x83c49949fb80ba) (w 0xc344ef827493fb 0xd44186893293ff 0xdec2444a0186a6 0x28161bd85869407))))))) (q (q (q (q (q (q (w 0x9d218dc3210635 0xc843408a0783be 0x76c13c4a098c82 0x65c505c233101e) (w 0x173c3044a0d8c8a 0x16f43e14a0f884a 0x24fc12b4a118cc2 0x52c178827a927f)) (q (w 0x28562e786049427 0x1d7a50bc5cd0d0d 0x9ea3afc1ff03fa 0x282c46d4a1983a6) (w 0x286e15e89ea91b7 0x28763a982010eed 0x281250fc311101d 0x28244674a218b9e))) (q (q (w 0x8043ef4a238466 0xc241a84a258eb6 0x240654a27825a 0x13413a4a29801a) (w 0x28b621287529457 0x2422517c50108ed 0xb840cb41d983b2 0x3044d14a3185d2)) (q (w 0xc3450c83509467 0x1d6410087c29433 0x28de2b78660946b 0x242251cc6330ce9) (w 0x28ee34286830bd2 0x279a51ec5bd105d 0xd4a500ca0113fa 0x15da51fc2e5042a)))) (q (q (q (w 0x290e3308a418c3e 0x24240cb831d0d05 0xb9c443834c948b 0x2160248084910f) (w 0x259241bc4a3106d 0x9fc50f49658cba 0x24e61418938943f 0x278a0d6c2eb0359)) (q (w 0x146c1fb49e38252 0x278609489e087ef 0x1a34bc697000d 0x1a54003468d8d1a) (w 0x1a56368818e800f 0x63a368c6d3031d 0x1b94118418f8dae 0x8c637382308da7))) (q (q (w 0xeea36bc7070775 0x1c341dd46e58e12 0x1c1e38783ba8dcf 0x11621ddc7110775) (w 0x1cac2b544598e32 0x1c36397856a8e13 0x15aa387c7290ad5 0x1c9c2b547118e5a)) (q (w 0x1c663a6863e8ad7 0x18fa393c7510c7d 0x1d3c31f47298e92 0x18fe3a2863e8e57) (w 0x1bea362c7470d89 0x1d1c34a46fb8e8e 0x1b5e3a386d68d2b 0x18fa2b5c7470ad5))))) (q (q (q (q (w 0x1d2c35d463f8e8e 0x1a363a5868c8d77 0x1b92368c74b0da1 0x1d2c38746e58e96) (w 0x1ca63a587288e1f 0x1b2235ec7430d79 0x1d0c37a46c98e86 0x1bfe3a186fe8deb)) (q (w 0x1afa384c7430e11 0x1cf438046bf8e7a 0x1e39e80068e03 0x1b9a0c7c73d031d) (w 0x1c8c37b46e78e7a 0x1c0e39187028def 0x1c8238bc7230e2d 0x1c8c34b47218e46))) (q (q (w 0x1c1e39187068d2f 0x1bba22cc72308b1 0x1bc436146ef8de2 0x1b3e37886ce8d87) (w 0x1b8a350c6f10d41 0x248413d46e38de2 0x1c8e4f986588de3 0x11f423c84d70c4a)) (q (w 0x8ac11488ca8e5b 0x91c12181350e5f 0x1d0e0dd86648e7b 0x11e23a2c31b04ed) (w 0x1e723a3c44d06aa 0x1a423a4c79906f6 0x121c245845706fa 0x1d3610183388e97)))) (q (q (q (w 0x8cc3a7c13f04ad 0x2486219855e8ea3 0x1a0c34281af03b1 0xc5c0ecc351069a) (w 0x84c4f74a478a7e 0x27be1a9834d041a 0x834524c30d06a1 0x11ea525c9ef1462)) (q (w 0xaf419d4a4d86aa 0x29460168252949f 0x294e22984511191 0x221252ac4210761) (w 0x6ce33486650366 0x232a442c4a10c5d 0x1a0a52bc15102ae 0x17343024a598c82))) (q (q (w 0x84c106819694b7 0x297e288888e94bb 0x298620c841f0775 0x125a531c6230ccd) (w 0x21e43054a658c42 0x1cd42dd48798aa6 0x8bc1344a678e0e 0x29ae07088e294d3)) (q (w 0x11a2536c23304fe 0x14442a74a6f89b2 0x29ce29f8a5894e3 0x29d618783170f6d) (w 0xf0a53bc27f1245 0x19143324a798a6a 0x29f618b8a5894f7 0x13745384a7f8a7e)))))) (q (q (q (q (q (w 0x2a061f0807494e3 0xeca541c1550b09 0xf8c332438d871a 0x2a1e1c5881a950b) (w 0x9aa433c50510cd 0x16c43014a8982a6 0x1bbc31d83009517 0x2a3e13f8276951b)) (q (w 0x180a548c41f0aa5 0x63c3754a938b9e 0x2a5e14e8a958606 0x222a54cc2f1069d) (w 0x8b430e488b81be 0x2a7631b86549537 0x37c0074a9f8592 0x38c4d94aa181b2))) (q (q (w 0x70c0e286749367 0x70c0e286789547 0x9641198296954b 0xc241a74aa784b6) (w 0x70447e8aa29553 0x1a5436e48fd8386 0x1c4a555c2070dbb 0x2ab621487138dae)) (q (w 0x124a557c2fd04cd 0x8b45574ab1871e 0x8cc13f8254955f 0x116c24f84949567) (w 0x279618f89e4956b 0x28ea55bc32314b1 0x9fc188834b05ca 0x2aee30c85849573)))) (q (q (q (w 0x2af60e181c104d9 0x196255fc1c304cd 0xb0c54e4ac1833a 0x2b1629f87c89587) (w 0x1ff2563c03d0b09 0xb9c12c4ac98bc6 0x2b361fc85809597 0x2b1a567c2e71565)) (q (w 0xa9c1814ac78076 0x9fc173892295a3 0x2b562e0830895a7 0x96456bc6230cc9) (w 0x2b6e31d867695b3 0x178c3424add85ea 0x2b8622d847a95bf 0x1544571c3f10ce5))) (q (q (w 0xbd419a4ae58a2e 0x2a3e1198a8e95cf 0x2b02574c01b02fd 0xd545704ac18342) (w 0x2bb60b7827c95d7 0x1262577c2f10ced 0x38413e4af1819a 0xdcc286849895e7)) (q (w 0x177257bc0cd15eb 0x18ec33a473b8e76 0xbac2e0886895f3 0x3340a5827c95f7) (w 0xf1c1e5881695fb 0x2c063a085dc95ff 0x1952581c2d31195 0xb0c5734b058c6a))))) (q (q (q (q (w 0x7a40f986d895cf 0x2c2617d8338960f 0xc4455c82151475 0xc1637583049573) (w 0x1a0a375c9b30929 0x116c24d4b0b8636 0x2c3e56e887e961b 0x11a2079c0f3098d)) (q (w 0xc2c51d4b1188a2 0x2c5618b86849627 0x2c5e10d8129069d 0x2ac258cc2fd04d1) (w 0x1262558c49f08b6 0x2c760668b1b86e6 0x198a58fc3c10a11 0x7845224b218c8a))) (q (q (w 0x2c8e57d8a59118a 0x65c46785c10cc5 0x2c9e0a78180964b 0x2372594c4ef0a9d) (w 0x27b424d4b2b89de 0x145c288870693db 0x145c288870a965b 0x29be2288a6e965f)) (q (w 0x11da598c4d70a9d 0x2162599c45b0942 0x7844994b3581c2 0x4a44f189e1133e) (w 0x8541078196933f 0x2cde311825693c3 0x33459cc3730935 0x2cf61c583c29677)))) (q (q (q (w 0xcea41cc45b1071 0x14342a84b3f85a6 0x2d0e06284789683 0x17d2528ca5104a9) (w 0x29644628b4583c2 0x2a165428868968f 0xe461c880e30931 0x2cd25a4c463001d)) (q (w 0x14144194b358466 0xc943404b4b8b7e 0x11cc12c4b4d8bd2 0xeac1f9855088e7) (w 0xddc5664b4f882a 0xd7437b8734959b 0x5641334b518b72 0x56c1354b5385ee))) (q (q (w 0xfc41f6858096ab 0x26c010809896af 0x2d6e0b1827496b3 0x160a5aec5350925) (w 0x18c430886870b9a 0xb3c3294b5f8caa 0x2d8e204839c96c3 0x13c20384910735)) (q (w 0x26c01080748923 0x48c4a640218132 0x2d9e066827a96cb 0x14c45b4c42d0acd) (w 0x2db6280847c96d7 0xb8451889e11491 0xd544f949e793ce 0x1254203839c96df)))))))) (q (q (q (q (q (q (q (w 0x17441bb858096e3 0x2dd62e7867896e7 0xfd42eb863b10fd 0x2dde24286790cee) (w 0x202a5bcc45d08f5 0x15d423d4b7b937e 0x188c31486670aeb 0x7845034b7d84aa)) (q (w 0x2dfe06e800e940f 0x31c4c14b8181ae 0x2e1622d84969707 0x25125c3c36508f9) (w 0x5c2515c2331456 0x52c13d4b89809a 0xfde1fb83fc9717 0x11d21fec5d506ea))) (q (q (w 0x281c4844b8d88b6 0x2e3e18d86850d06 0x25ba46ac2e511a9 0x129c5c3496f894e) (w 0x2e462808668970f 0xcea525c12f1495 0x159a5c9c2d31582 0x11aa5cac4a30882)) (q (w 0x11da25fc4b9097e 0x9aa5cbc475005e 0x244c33a4b9982aa 0x2e6e16a88a09227) (w 0x1a125cec1230a9d 0x78c08c4b9f8bd2 0x128c2af4ba18d0a 0x11142b24ba38882)))) (q (q (q (w 0x2e9e2f1867e974b 0x26325d4c2a11535 0x14bc342498d8a52 0x90a5d6c5e71757) (w 0x2ec60608baf859a 0xa2c12d4bb3844e 0x14cc3424bb58282 0x2ee62a08684976f)) (q (w 0xba43314bbb8bce 0x4e25dec5c70c82 0x19045a64bbf8d7a 0x2f0e21a85669783) (w 0x125e24a8407092d 0x19a25e2c4a10929 0x2f262818bc78b8a 0x11e2262c4a50989))) (q (q (w 0x16025e5c47707ba 0x18cc4364bcd8b9a 0x2f4617c8822979f 0x12525e9c12b0acd) (w 0x12625eac493009e 0x2f525ebc0df072a 0x126a5ecc45b0942 0x340764bdb81be)) (q (w 0x2f7e3198bd097bb 0x2f86004800d0191 0x20be417856f16d9 0x2db633f8b450d05) (w 0x1cb25e7c515179d 0x9041218131016a 0x2f8e1138bae8e5b 0x219e22d849f10cd))))) (q (q (q (q (w 0x3b25f2c3950935 0x2f525f3c64509a6 0x89c4b44be98c42 0x2fae2e78a3892d3) (w 0xcea5f6c5330ac9 0x16f45904bef823e 0x2fc60ea860e9643 0xcca449c5231125)) (q (w 0x100c3424bf385f2 0x18843304bf58802 0xf5c1ed847517ef 0x25de113897697f3) (w 0x9a2488c2d31221 0x2ff61138bfb85f2 0x18225e9c53317a5 0x172a5ffc203084a))) (q (q (w 0x11845ea45cb8376 0x300e0ff86089803 0xa4a602c2f10229 0x135c2a94293847a) (w 0x302635580d4980f 0xcd2605c50d0cf1 0x48c4604c0d857a 0x30460918334981f)) (q (w 0x11a2609c39d0925 0xd945c64c1589ce 0x118429b8494971b 0x30662308494982f) (w 0x9f24dac6411369 0x140423a4c1b8646 0x307e2808832983b 0x95a610c16704f1)))) (q (q (q (w 0xa0412a4c238466 0xa040a08c22984b 0x19e03383b2984f 0x126424a83991691) (w 0xbcc05088ca9693 0x30a61338b5304d6 0x30ae0a0823504a5 0xeea43ac20910e9)) (q (w 0x21fa616c3d30972 0x572617c2fd05fe 0x30c62c085850396 0x107432883cd0755) (w 0x4b45234c338b66 0x30d62738936948f 0x1a6e22f80c50d35 0x224e27d84611125))) (q (q (w 0xf0a61bc2b301d9 0x255a61cc42d0872 0xab40cb4c3b8636 0x30f633286610376) (w 0x194c00d86991859 0x30fe12086550486 0x2d72397c72f0485 0xb6432a4b5d88c2)) (q (w 0x8ac00f868e9883 0x119c1218247044e 0x31162e485769887 0x1af40688a890271) (w 0x311e36c86d50d2e 0x17d2624c1a70cb1 0x902625c1e3081e 0x1222624c2d91892)))))) (q (q (q (q (q (w 0x3136068826b007e 0x269a627c3ed070d 0x31c3a74c518a2a 0x20e624f88388e9f) (w 0x121a629c14115a5 0x127c44e486190c2 0x178c4ab4c5588b6 0x31661e783aa98af)) (q (w 0x1a1262dc4d70a95 0x126a62ec5cd0a1a 0x31863438c5f8c42 0x3142631c50d134d) (w 0x108c4684c518c66 0x319e273883498cb 0x30ae14582df1855 0x2542634c3a30a95))) (q (q (w 0x13945484951823a 0x82e10589a498d7 0x22c24d2c4010ad1 0x2b9657283ed0c26) (w 0x189c24589d910c1 0x145413d8275019a 0x31b6222856693b3 0x28be22d849d145d)) (q (w 0x2e5a637c6310d05 0xa0c5154c7189ae 0x2f1622d8bc49457 0x1d425c6c49f1719) (w 0xf645fc47518502 0x31ce27e882897f3 0x2802542c6411509 0xef458f4a0184fe)))) (q (q (q (w 0x31d60fd8b3e963f 0x1ba1fec51b07f9 0x88a004c06d0012 0x1122036c2210322) (w 0x2bfa037c44b077a 0x105c1fe422189e2 0xff605589ae8447 0x112626c84e50775)) (q (w 0x19a456c86210ae9 0x231c3b6444b8cca 0x231e07087a48aeb 0x1a644d7c70d0c39) (w 0xdec067826115b3 0x1214243881106fa 0xf7e1ef866895ff 0x158c2b284410961))) (q (q (w 0xa7414f826698ef 0x24be497858298f3 0x160263dc1c50386 0x11345264c7d86f6) (w 0x31fe24283ab149b 0x19a2640c6410c55 0x11aa641c5c105d6 0x1c6c28f4c858c2e)) (q (w 0x137c2344c878dca 0x322634c86890776 0x322e067822f04d5 0x3236278891d08d1) (w 0x11a432a801d1605 0x72c2f04b0388d6 0x21141f783ae991f 0x66c09d4c9186ea))))) (q (q (q (q (w 0x325635c813a9927 0x158a4d5c9ab0b21 0x139c2a549a5934a 0x3266295849a992f) (w 0x326e187828504f5 0x32760e081cb0c11 0x26da64fc49d1839 0x6845334ca1862e)) (q (w 0x3092651c6030c12 0xec06a4c258466 0x1262652c26904ce 0x2502653c041008a) (w 0xd9c033438f871e 0x18e428c867280cf 0x32a6095811286cf 0xe1a415c82b0ce9))) (q (q (w 0x146c43f4cab8e0a 0x10d41e14cad8a32 0x171c3304caf887e 0x32ce312847a9963) (w 0x32d62a883c90a9d 0x32de3bc84a10ee1 0x32e634b86cd02bd 0x21fa65dc37f0b09)) (q (w 0x1dba0fccaad03f2 0x1a72556c62d196e 0x1a5c3604cbd8d16 0x1b240ae4cbf8272) (w 0x10843044cc18daa 0xcec1798b069987 0x48c5944cc5866a 0x132420683c29653)))) (q (q (q (w 0x21441f1895714b2 0x23a2663c2e710d2 0x18642c14cc98842 0x33360aa8ccb84d6) (w 0xc2a667c5410785 0x331e6638cd1977a 0x334e23180db0929 0x255a1efc3dd07bd)) (q (w 0x189c4f948819102 0x27ce31186608c4f 0x28b63bb8a2d0ed9 0x2c605884d101d9) (w 0x13465a4839d0931 0x904121801b197d 0x19cc1f7860299ab 0xdd42424cd78baa))) (q (q (w 0x6541764cd98a36 0x63c1824cdb8322 0xc161408922831f 0x3376289850f0e15) (w 0x23aa66fc1c50bb9 0x23ae13d874502c6 0x13d4670c0c11159 0x339618d868699c7)) (q (w 0x2e4673c3571191 0x113c4cb8469017e 0x1d3a674c37d06ea 0x52c4eb474f8502) (w 0x33ae273846a93af 0x1642676c6950de5 0x1bfc1c34cef9372 0x1c243854cf18e16))))))) (q (q (q (q (q (q (w 0x2f6e1cc8bda99e7 0x60267ac15504cd 0x89c67a4cf782aa 0x33e6090855299eb) (w 0x21fa58dcb1b0b0d 0x5544874cfb8b6a 0x33fe30c8c7c99fb 0x2e2613a8b8904ed)) (q (w 0x1822680c37b0755 0x4b408c4d03884e 0x32ae34c8caa9a0b 0x253e2c8894f04f9) (w 0x1872683c02f06e1 0x19bc30e4d098e12 0x343606784869a17 0x327a687c94704cd))) (q (q (w 0x116c5cb4c9f88b6 0x224424a4d118a02 0x344e241826c9123 0x21fa68ac2cf0665) (w 0x2aec4534d17839e 0x1a643824d1982aa 0x21ce34688729a37 0x2dea68ec1350305)) (q (w 0x32f40304b7b86f6 0xe0c06889e8997b 0x347e0aa8b7a93d3 0x1942690c6bd0da9) (w 0x26da691c63509be 0xbc45db4d258646 0x55455d82669a4f 0x34a62868d0e9577)))) (q (q (q (w 0x2d9a695c0bb0d1d 0x344c6874b6785e2 0x344e0aa82f91a32 0x21fa696c0510739) (w 0x18cc3294d2f8ba6 0x1254226846a9a63 0x34d60aa8a209a67 0x31f269bc1551409)) (q (w 0x152a69cc80b0c2e 0x11d269dc4210a2a 0x12c1ce4d3d8a12 0x34fe0ff83328097) (w 0x15da6a0c49d0931 0xb40a44d438262 0x351e26d854a9a8b 0x19ca6a4c2290481))) (q (q (w 0x2c426a5c5170bb2 0x1a543984d4d89be 0x35462bf817e9a9f 0x2be2389c7130855) (w 0x128c4c54d5385ea 0x3556117861c9317 0x1a426abc1c70301 0x19426acc6d502a6)) (q (w 0x194a6adc6350972 0x1b526aec637058e 0xa044074d5f8bae 0x358e0ce887e9ac3) (w 0x18246b2c1a10c05 0xa1418783509acf 0x35ae27285529ad3 0x16cc32883c90c05))))) (q (q (q (q (w 0xfbc1f983aa9adb 0x35c607089789adf 0x1b626b9c0b508ed 0x208a6bac2fb05ea) (w 0x12126bbc5cf138e 0x1a426bcc6170ce2 0x5f40c080d1002a 0x113c6464d7b9916)) (q (w 0x35fe1fa83ba9afb 0x160a6c0c14b0b0d 0x173c4d38d838c22 0x361e02e83ae9b0b) (w 0x18226c4c2f310fd 0x5d44614d8b839e 0x2efe5df86d49b1b 0x160a6c7c15b13d1))) (q (q (w 0x9026c8c1c7039e 0x364e19988c302ea 0x365665280070d59 0x11ba6cbc4e70ca9) (w 0x6a43054d9986b2 0x2ec430d88f89b37 0x367e09c88769b3b 0x6026d0c0c30d21)) (q (w 0x368e1c38039007e 0x36961fc83ef0c11 0x369e19d82d11ae9 0x60a6d4c533156d) (w 0x3e41994dab803e 0xfcc2444dad8672 0x36c606886989b5f 0xeec1ae84b91621)))) (q (q (q (w 0x7740b84db38df2 0x18726dac1190092 0xfd44e54db7897a 0x36ee62784849b73) (w 0x315a6dec5331749 0x337c57c4dbf8646 0x1b546e0cd750a36 0x371626f8b049b87)) (q (w 0x1f226e3c71f0a3d 0x37263df87a51b52 0x2a3a6e5c2a30461 0x7040b04dcd861e) (w 0x32a6e7c17f0306 0xb65678ad3005a 0x5fa6e8c51b1b91 0x62c1184dd3807e))) (q (q (w 0x18c43394dd58276 0x8cc60d4dd78cce 0x6040c481609bb3 0x376e6e78c930276) (w 0x1f226eec6cf1b9d 0xd3a6ecc7a51bb2 0xf1c2a94ddf83ce 0x18ec2bf86749bc3)) (q (w 0x379617c86749bc7 0x376a6f3c72b0c39 0x1a3434b86c70d82 0xeec1ab8caa9bd3) (w 0x344c13681531bd7 0x12241f9851905f2 0x324c0bf4ded889e 0x32ac360815519ee)))))) (q (q (q (q (q (w 0x324c0c04def8d2e 0xe943444df182fe 0x15fc1364df3802e 0x1c6c28f82f91056) (w 0x37d61f9868d1956 0xce26fbc2030c15 0x369e56e8b071b4e 0x1e843cd8da90f45)) (q (w 0xfd443f4df98f2a 0x35f41dd4dfb9396 0x37f628c851b0c66 0x35fa6ffc3c70d11) (w 0x35d433b8679097a 0x246413e4d7f8d2e 0x37ea700c34f0366 0x37ee4e58811039e))) (q (q (w 0x33c701cda90ed1 0x17bc19289569c0b 0xeec1c087751c0f 0x210c4678e050d32) (w 0x38262278485007a 0xd9c1c3857b0c39 0x1821dcc3b9097a 0xe046d38ddb023e)) (q (w 0x1b0c35083b911d2 0x1be437b86c50df6 0x1a241ae80a70de6 0xee6242803d079a) (w 0x18746f886c30e19 0x1a3c2c880a70296 0x1a8625e83670b9a 0x1c2c35c86c91bb5)))) (q (q (q (w 0x1dd42b686a10dae 0xee41ba83a506f6 0x121401e8373079a 0x12f4648870a8773) (w 0x21b43488df30d12 0xf41e683b9019e 0xee6409844f090a 0x7fc25ec5a30eed)) (q (w 0x5c00f876d0306 0x60a1dcc3b906b2 0x38243bb801f03fe 0x19042708df3104e) (w 0xf3426b877b1c0a 0x204c2278485007a 0xee43be87730ece 0x1a8629283c28773))) (q (q (w 0x11ac23689970771 0x4b448c43b9889e 0x19cc3ba85cd0b22 0x171c3bb8197134e) (w 0x18c4322866910f6 0xdcc17383fb0c3e 0x376a362c44f090a 0x23a41d2837b15fe)) (q (w 0xeec36786c30c66 0x7c6a88cf09233 0xfd448c8359002e 0x1b143bd84df1396) (w 0x121401e83cd09ae 0x24663b38813089e 0x1df442889970ef5 0x1dcc1dc876b1232))))) (q (q (q (q (w 0x11ac26b846d0ece 0x1b3c6ed43b9889e 0x24662b5870d0d72 0x1e843d188470f3d) (w 0x15f46ee870c95ff 0x4ec0be4d5182fe 0xd641ba88c89bbb 0x382e17383529c0b)) (q (w 0x21fa6bfc6991afd 0x34a706c38102a2 0x112447486af0006 0x36aa26cc4d9079a) (w 0x331c3be4dab802e 0xee2707c7670ef6 0xee6227846b09d2 0x284e6c28a1316e9))) (q (q (w 0x2bbe3188aef04ed 0x3846183830d032d 0x2fc27084f31191 0x2ba60098ae89c27) (w 0xf405080bf0d1d 0x3856409844f090a 0x6c0c14e178772 0xfd47094e198026)) (q (w 0xf405082f90cf2 0x385c409844f090a 0x1df270bc3b90ed6 0x1c32704c7731c12) (w 0x1cac30e8e130702 0x113c19882f304c2 0x13d4270810101f6 0x28405f86970d32)))) (q (q (q (w 0x135c7044331807a 0x204c05f84f309c2 0xee470b84f50ef6 0x385e36287729c13) (w 0x386e1f683f50c05 0x13d43bd84d71c2d 0x34a70bc23d1c12 0x369c58380f917e6)) (q (w 0x369e050876b15ba 0x3876242803d0d1d 0x1a5c34686a91b4d 0x11a400e8485007a) (w 0xee440980a11c2e 0x37c26d3c44f047a 0x37aa70fc6970d82 0x9946f5c155111e))) (q (q (w 0xb740e786d49c43 0x27ac4e58811153e 0x38762278e1c93d7 0x2b3c3b44e239026) (w 0x1dcc3628da6959f 0x7ae0f586d48d8b 0x99c1d28061045a 0x1a7c34884691c3e)) (q (w 0xc240cc8deb0d1a 0x11a40f3834f05e2 0x3b460240618d32 0x89411a823704ce) (w 0x38840be813104b2 0xf0c1f5853100c2 0x4b4362850309f6 0x7434c80cd0ee6))))))))) (q (q (q (q (q (q (q (q (w 0x121401e8e1708d2 0xb9c40980a1089e 0xee405a8da7159e 0x27ac3bd4061847a) (w 0x3814132888e8d8b 0x1a5c36083571be2 0x204c2278485007a 0x1a4403086c493d7)) (q (w 0x11a4242801d007a 0xee422788130142 0x91a030ce17047a 0x251a362c1330596) (w 0x91412381830652 0x2ec2602c017003e 0x1b146028d7f0456 0x121401e846d079a))) (q (q (w 0x35fe3b38813089e 0x11aa695c0c31a55 0x121401e8d2b1afe 0x35fe3b38813089e) (w 0x1b5458382cb17e5 0x11b26d3c6910d2e 0x5346d380c3180a 0x2b746bf80cf11de)) (q (w 0xf403087670ed6 0x3016409844f090a 0x35fe099819d048d 0x19dc1fa86390775) (w 0x6840c14da78cf2 0x173c1b388e89bd7 0x223a70bc37b0702 0x1a244108e0505fa)))) (q (q (q (w 0x89c06788770266 0xf344098485007a 0x223e227846b08da 0x37a270fc9a71b9d) (w 0x168c3a44de9803a 0x27aa710c5770ada 0x27ae2278485074a 0x3802030c0610ecd)) (q (w 0xc3c0968ad795ae 0x3341158243057a 0x1ddc3638e1e9c03 0x6740e0887b0da2) (w 0x5fc30a8229057a 0x5c12282470306 0x1da47008e23026a 0x11b44098485007a))) (q (q (w 0x3806227846b09ae 0x223e43b8135111d 0x373a700c0c11c02 0x1a3a70fc3a506f6) (w 0x32f2712c03d0186 0x2082048c1830122 0xd3a713c2270266 0x3804602421b8436)) (q (w 0x171c2bb4c0580c2 0x301660287729c03 0x1dec26f82c71bf5 0xf34242822b0486) (w 0x37ee227846b08da 0x1b246e784e11c19 0x35fe0e08d7f0daa 0x9140bf81830452))))) (q (q (q (q (w 0x121401e8135002e 0x11ac23683cd1026 0x4cc6fd4e0d889e 0x3834711822b048a) (w 0x113c242803d1a56 0x3044474dfb9026 0x18660280611bf6 0x1c1a447cacf0ecd)) (q (w 0x251c3398dcb07ea 0x27ac6ff49478c2a 0xf427484690a96 0x204c050844f090a) (w 0x1cfc66f49eb9c2a 0x18ec36d870703ee 0x19e433b8da707ea 0x2a94132815509ca))) (q (q (w 0x38640bf846914de 0x27ac009801d0036 0x121440983b91c2a 0x19da4f5c061089e) (w 0x27aa602c63b053a 0x186030844f11f2 0x1a3a4f5ce1f0d11 0x13847024dfb826a)) (q (w 0x37fe1e681350d12 0xf3434686c713d5 0x121401e846b08da 0x60a4f5c813089e) (w 0x27ac00b817f1afe 0xf346ff82450452 0x121401e846b08da 0x33ca4f5c813089e)))) (q (q (q (w 0x379a6bfc37506f6 0x379e1ba8d7f0e0e 0x18fc6ffc7110c39 0x23a437986f70702) (w 0x13841628de706ba 0xc11582431466 0x11ac23683cd13d6 0x1841dc844f090a)) (q (w 0x7dc0f686d48c7f 0x38361e985ba93d7 0x388e27884df0e15 0x5fa0f5c1f503d5) (w 0x1b540f581c1197a 0xb1c6a441f58d22 0x135c7048afe9a93 0xe946f44e0980c2))) (q (q (w 0x2847124de986f6 0x2843474e25890a 0x38ae242803d1c53 0x36da31fce150c7d) (w 0x11b41e68e050e22 0xdec227822708d6 0x11b41e686889b6f 0x28c44214e1588d6)) (q (w 0x197c2bb4e2d8ef6 0x30c09a88769c5f 0x113c6db8e149c63 0x3440608e310d2e) (w 0x73403b4e33819e 0x38d61e78658839b 0x1a447118c8908d2 0x38845e088ce9c6f)))))) (q (q (q (q (q (w 0x38ba5e0c9f50b7a 0x384c2344e218ada 0x41271cc183074a 0x37bc0738cbd023e) (w 0x11a434483b5076e 0x1a44358844f0662 0x1daa71dc0d1019e 0x32843cd4e3d9c1e)) (q (w 0x38fe153861c8f37 0xaa40824e4184ce 0x98c199861d024e 0xe8c6f8808f04ca) (w 0x1dc7098469074a 0x4ec0d181a50312 0x1adc35886a71c72 0x38e634b86c10d22))) (q (q (w 0x1874583863d1c09 0xe941ab8df104c6 0xc9c0ff8e0908d2 0xdec3888e390d82) (w 0x38cc1dc83750d2e 0x204c06780d1090a 0x412721c44f0c7e 0x6740cf8e45824e)) (q (w 0xaa431e86d503d6 0x37c40a682630c3a 0x11a41d283571c0a 0x1c4471c8e431c26) (w 0x38cc1dc837506f6 0x1adc358844f090a 0x33c34b86c10d22 0x67e31f881301a2)))) (q (q (q (w 0x1b541e881a31c75 0xbdc179868902fa 0xcc46d6846904ca 0x3440678691089e) (w 0x204c22784851c7a 0x11a41da86888663 0x7fc65e8e091bde 0x344067832703fa)) (q (w 0x38cc1dc819f0662 0x18fc409844f090a 0xa94082419f80c2 0x7ac1168c7904ce) (w 0x37bc0aa8cbd0112 0x1a241da83d11956 0x38f2152c69108ce 0x113c2428e33033e))) (q (q (w 0x18631f80611026 0x113c6e2863501e5 0xb746ee40f389ea 0xed46d18e3702aa) (w 0x3cc6748689054a 0xee403084f508d2 0x1c1422784851c66 0x33c34b86c10d32)) (q (w 0x18631f881301a2 0x1820cfc6150ca1 0x121471983b9017e 0x186227863f1026) (w 0xa963dc85a30f85 0x182198c95b00c1 0x74714463f89d2 0xfec42446b1807a))))) (q (q (q (q (w 0x48465e46b795fe 0xed41e38def0a9a 0xf43588c690d12 0x2842348485003a) (w 0xee4030844f1026 0x2962030c63f0662 0x19843d885c70636 0x2c1a198c641104e)) (q (w 0x1240b843b98452 0xaf44c48a428a9b 0x381231fc5bd10f6 0x374a358c35706fa) (w 0xd40bf495b8072 0x256e4ad84890076 0xb345d883b90665 0x1dda1dcc7071aea))) (q (q (w 0x135c1aa877b0c7e 0x113c060846b08da 0x1cce34887329313 0x1c6c2a283b90a3d) (w 0xf3453386e50c16 0x11ac23684bf0d8a 0x182a1dcc1ff1b4a 0x23a41e38aff879e)) (q (w 0x31e6701877c98d3 0x2bfe5308aff0775 0x18422780c10771 0xc4452c43b99312) (w 0x29d452c877c9ba7 0x37763bd850d1b92 0x37726f7cab70f49 0xee4030844f11f2)))) (q (q (q (w 0x380e02c83ae9bbb 0x5c00c884f011d 0x23a43a98a1d0bae 0x104c1d084431946) (w 0x4b42b185650962 0x143423f84650ee6 0x146c28c85150bf2 0xb5c1234e058ed6)) (q (w 0xf347024e098266 0x18b4235846d09ae 0x377403083b9089e 0x2a21dcc0c11312) (w 0x161c38840a9819e 0xeec0a6861d07f2 0x389c62387191b6e 0x1c34b8e150d32))) (q (q (w 0x38c416280f50152 0x89c12184bf189a 0x113c235846d079a 0x122238cc8770266) (w 0x5546554989819e 0x19c42c34db784d6 0x26ba6eec15519ea 0x120c6db49af8cde)) (q (w 0x18406087189b6f 0x2c1c59343b98772 0x23a4383887f00b2 0x1cc40f486948e33) (w 0xd401d85b90302 0xfbc1fc84891806 0x1a0a38cc71907e6 0xf3c38c4b278622))))))) (q (q (q (q (q (q (w 0x113c5618dc50cb2 0xdf402c83ac8e33 0x113c51983b89c0b 0x280c1d28dda8773) (w 0x1a640538e338912 0x378c2444e3786ba 0x1c6c35480d30a3e 0x1c1c3668dcf0dca)) (q (w 0x328c1034de382fe 0x122419a808d0afe 0x13642a28547109e 0x62c0c6829f1bc6) (w 0x372c0bf81831b9e 0xd6400b80190462 0x1bcc71b8003003e 0xeec36086cd0dc2))) (q (q (w 0xf3425f87070dae 0x66227846b08da 0x7c00b86cb1b9d 0x29c069868f0d5a) (w 0xfcc1fc84890b02 0x113c23686190032 0x2363608dd48033 0xd741f983ef1c05)) (q (w 0x256c04686f70e0e 0xf3400c80050002 0x113c235846d097e 0x321a00cc3b900c2) (w 0xcc43be408d879a 0xfbc1fc877b1806 0x23626b850d011a 0x290c66d864511b1)))) (q (q (q (w 0x63641f86690cc2 0x21ec2de824b1485 0x387c4bd42318eee 0x209c5218131141a) (w 0x1ddc1aa85bd1906 0x1da41aa84d70462 0xc9c1aa84d7031a 0xf3438386cd11d2)) (q (w 0x15fc6ba8af8831b 0x5fc24481f3160e 0x5c0698dcf0306 0x8c63668003003e) (w 0x1aa411883b90319 0x146c22787070dca 0x37fa0c6c3cd00c2 0x60a198c66d0b9e))) (q (q (w 0xea453384d9834e 0x7fc1988c030c0a 0x6343bd46ad8e0e 0x1aa411888e90d5a) (w 0x23428d87070dca 0xf3403084bf0032 0x236227846b08da 0x37c41ae86f70d81)) (q (w 0x122401a803b075e 0x63600083f307de 0x1646f8803b0911 0x1c1c47486c106fa) (w 0x1daa118c001031a 0xb9c43d402d805a 0x1d9c01687b10f4a 0xa740388102805b))))) (q (q (q (q (w 0x184433a83010316 0x16040938151014a 0x10946ed8df10912 0xcc465183a90746) (w 0x1a64474809f005a 0x1bb436686c108ca 0x1b5c35186b50e0e 0xeec372871b0a3e)) (q (w 0x11ac26b83cd0462 0xb6227846d097e 0x1d9c30e863107f5 0x34c2448d510ed6) (w 0xb4001801f002e 0xf3411886e50d52 0x11b425f846b09ae 0x8c4046877b089e))) (q (q (w 0x11b425f846b079a 0x113c03083b90032 0x1dec7078dd08033 0x8c404680190a36) (w 0x11ac23684bf079a 0x25d41dc8061089e 0x40407d833a8033 0x1b043668e32805b)) (q (w 0x37a424440718142 0x23600e844f0d1e 0x37e455b8b230f61 0x1a22052c77d0ef6) (w 0xbc44db40d3811a 0x1df432087731b5a 0x1dec28680a503fe 0x1e546e98796814b)))) (q (q (q (w 0x2b3c3b546a38f46 0x1dec05286a30d5b 0x232052c0b50a1a 0xd5c118870700e2) (w 0x31a4038c44f003a 0xb423446a39c32 0x23a2016c1ff0d46 0x1db2351c01d00e2)) (q (w 0x1c43bb86cb8b46 0x384a038c5190a36 0x7f43a946e18172 0x47409582bd0676) (w 0x18b43bb8c7710f6 0x11a426b847f08ca 0x1c42868773089e 0x1464227802d014a))) (q (q (w 0x1d9a016c0a50a36 0x1dec05a802d0d5a 0xb600c83b900c2 0x14343d18ab70f29) (w 0xf1c46b40718a2a 0x143c28986a3014b 0x13a4234479588ce 0x1ab42278795107f)) (q (w 0xb43bd80b500e2 0x661dc80610032 0xb65f980fd0671 0x3282038c5cd1385) (w 0x17bc46246ad8c82 0x1fe4427c8cf0f2b 0x235e3208665104e 0x1ffc46cc5931009)))))) (q (q (q (q (q (w 0x7fc6d2497591ae 0x25ee1fc89c312ea 0x321c4dbc50d07e6 0x29a60678a68941b) (w 0x7cc0ff8dc1160d 0x1a6400f80170306 0x8c438383bb0e7e 0xbe46898a690a36)) (q (w 0x213c3e04a0d941a 0x1df4427c8511086 0x321c1f983f91386 0x342c5344acf8a1a) (w 0xfec5084c69845e 0xe1c13184889423 0x7c1ac801702fe 0x1c44634861d0d32))) (q (q (w 0x5fa6a8c51b089e 0x322c34c801f002e 0x60c0fb8a109b83 0x1a64656801f002e) (w 0x354463486310c76 0x37040a681550e22 0x1c1c37283bb0dfa 0x2b3c28d844f0462)) (q (w 0x135c25f8767141a 0x113c235846d079a 0x7fc6d64a0d8ef6 0x1e742c9879e959f) (w 0x743588caa8f3b 0x372e00983b09aa3 0x54c6e7c0391be1 0x54c6e784889ba3)))) (q (q (q (w 0x373e35d868d01a2 0x182a6eac3b90ecd 0x280c46b8ddb83fe 0x5541c34de38746) (w 0x1bcc6e88dc10df6 0xedc6d9835d0d86 0x19842d88de28df7 0x38843fc4db38c82)) (q (w 0x60c0988bc104b2 0x8b412f8b07159e 0x1ae430e8df1044a 0x1a6434586970e1a) (w 0x190400e8355016a 0x280c1be8db30172 0x350a5e0c3a5089e 0x7fc30581830b62))) (q (q (w 0x2f043ff856d11b2 0x1bec1d18a03074a 0xd54286844f0906 0x2b3a46cc4c1003a) (w 0x1c3446b861d04c2 0x1864437868491af 0x5544e185850b9a 0x2d365a68a449783)) (q (w 0x197c2bb856d0b5e 0x4c409d82590332 0x8b41318b0702fa 0x1c3446b861d044a) (w 0xd5405a862d1782 0x1a2c35c86970d32 0x1434320801d0142 0x122406883b900c2))))) (q (q (q (q (w 0x1a243be83a1089e 0x236424480a101a2 0x18422783b70982 0xe1a32fc01d0772) (w 0x55464388d786ae 0x140678c8b0912 0x1c6c38f8dcf0e02 0x184227865f0a3e)) (q (w 0xf0a32fc01d0772 0x1dcc46cc50309f6 0x283432f83eb136e 0x375403083b90032) (w 0xfcc2798c868cbf 0x2fc6e749b78972 0x28425c851f0e36 0x113c23489b70912))) (q (q (w 0x135c4db897b141a 0x1434227865f08d2 0x375403083b90032 0x9b40a986988cbf) (w 0x25ee17c8a691bda 0x36b40f481f31b85 0x34456786910d2e 0x746e7873912f6)) (q (w 0x344c17c8a69089e 0x40407d833492f7 0xbe44bd8469136f 0x1dea567ca0d089e) (w 0xee400c8acf0cbe 0x17b41e1465f80c2 0x2b3e2818775118a 0x1e744ba877d0ee6)))) (q (q (q (w 0x27ac26c860692eb 0x53464786d512ea 0x1ae430e8df1045a 0x1a64348868b0e1a) (w 0x1bec1be83a3074a 0x1ce428f84b70982 0x14342278dcf0e36 0x371a1d1c01d0172)) (q (w 0x280c64580070df6 0x120c1d181550706 0x1ada1d1c01d089e 0x41226cc641159e) (w 0x5f409d81a50346 0x1dcc09384d913d6 0x8b41318df100ba 0x130426186890c3a))) (q (q (w 0x1ae428f83b7096e 0x1a2c35a871b0e1a 0x3446e786990d22 0xe8c2448bc10142) (w 0x74233850d089e 0x1ab43cb43a38efa 0x136628183c28987 0x1dcc26188d9109d)) (q (w 0xe8c1f583f31782 0x2aaa1d1c50d0efa 0x1af455e81eb0336 0x256c6e88da3045a) (w 0x1bf46a886b1189a 0x130e00e844f1b9e 0x1c4438188d70e0d 0x113c261800518d2)))))))) (q (q (q (q (q (q (q (w 0x181e241851b0a32 0x8b4356c6bd13d5 0x1bf46268dd11b46 0x373c6a886b10d6f) (w 0x1812427c01d089e 0x1b544f587070b6e 0x19c417e87110e12 0x322c5348c69029a)) (q (w 0x14642278607109e 0x181e50683a30a36 0x19043b588510f35 0xe8c23484d70efa) (w 0x1841dc8a0d0cbe 0x113c0b9864d0032 0x2840688e128747 0x146c1dc8a0d0912))) (q (q (w 0x6423480610746 0x2a6a3cdc44f0c9a 0x1c0c36c870f0c76 0xe1c55e81f70dfa) (w 0x32aa428c0011c32 0x1ade4288dcf0d6e 0x20aa428ce050dc1 0x18c42ee861d04be)) (q (w 0x1c0c508870f0e7e 0xe1c0bf8abd0dfa 0x4009801b1c32 0x2af40cd86d491af) (w 0x37446d1822d0d7a 0x32ac37e8c4d12b6 0x214435b88d71b9e 0x11a426b83a30a36)))) (q (q (q (w 0x197c3cd8483089e 0xee43268019141a 0x283405c817300c2 0x18432680190772) (w 0x27aa35bc3b90ece 0x180c3058331045a 0x5e455781ea8f37 0x3912428c691197a)) (q (w 0xaa40fa81eb033a 0x37c4131861d0c76 0x1acc3488c9310a2 0x7d634586b9000e) (w 0x1b6404880f90355 0x99c0a6817700ee 0x1a5c30e863b0cde 0x4c456582a48123))) (q (q (w 0x5de112826302fa 0x1dc082808f024d 0x604410814d0346 0x24431d82a90306) (w 0x1e6c0fa81770c3a 0xf1c1ab83cf07a2 0x1a6423380b50776 0x1c35986970d22)) (q (w 0x1e6a03bc01d0142 0x1e741dd83c7079e 0x1a9435a870d00ee 0x373c34c86910d2e) (w 0x181c24480a101a2 0x283422786b7003a 0x193432f83b90032 0x1841d1851b0a32))))) (q (q (q (q (w 0x19c44e1407782e6 0x9641128db704ce 0x5f409882a505ce 0xd5c1e788510f36) (w 0x197c22783bb078e 0xe8c28d8519016a 0x37c434b86911b82 0x322c4f4868b0d72)) (q (w 0x283400e807702aa 0x193400c80610772 0x23e1dc876702e6 0x23c048c6e108d1) (w 0x146c03b815513d2 0x1842278a0d0746 0x1de32680190772 0x1872047c22d1c81))) (q (q (w 0x23c39381eb02ee 0x1a643268df1197a 0x23e34586b90d22 0x48465e82070305) (w 0x62c150813b020a 0x98c30e87270552 0x1a64326808f029a 0x1a2c35c80070d66)) (q (w 0x182c0e285e0800f 0xf3c1e880070c06 0xeec24483c706ae 0x144c34c8d510e1a) (w 0x18403b850f0a2a 0x1ce436f8467016a 0x193400c801d1b9e 0x130a003c44f0772)))) (q (q (q (w 0x1c0688489109e 0x193400c83b9089e 0x18403b850f0a26 0x1e5c53e87a2800f) (w 0x416568861c811f 0x1bf4382870f0dde 0x35fc71f8de682ef 0x5340bb838706ae)) (q (w 0x28c6458a690912 0x23c0038005019e 0x6428683b9089e 0x143c28a85130c9a) (w 0x99a003c06100ee 0x16142ef8619039e 0x32f20bbc1551386 0xeec1e3835719f2))) (q (q (w 0x18403b850f0a26 0x1ae46f88dc108ce 0xee464589e90d16 0x193400c801d02aa) (w 0x1dc227883f000e 0x1e03b844f1296 0x1a640918de10775 0xcb46d141ab803a)) (q (w 0x9b41e383570aa6 0x3440a982310912 0x113c6e786fd0356 0x144c32680190772) (w 0x1dc00380610a1e 0x18720f5c01d08ce 0x379a0fac70f0e52 0x7d437e838706ae)))))) (q (q (q (q (q (w 0x28c534848905e6 0x113c0f58005019e 0x1454289864d0032 0x1c03080770a1e) (w 0xce412f861c83d7 0x7d65d48b070e56 0x1dc22781eb107d 0x33140fa8dc083d7)) (q (w 0x112438382310e22 0x11ac236854709ca 0x641dc844f03d6 0x143c28a85130c9a) (w 0x7ae03b800700c2 0x37c41e383a90d11 0x48c35c84690aa6 0x7d6574868b09d2))) (q (q (w 0x11b42728dc10775 0x322c4f481f508d6 0x143c00381eb02aa 0x193400c80770a26) (w 0x1e1dc8061089e 0x534051810514d1 0x1bbc00e8dc10d32 0x3374384823100ef)) (q (w 0x143c28a85130776 0x7ae07c8552820b 0xf3c3bd81f58cb2 0x4142338007078e) (w 0x4161dc8061089e 0x7d61e383cf03e9 0xee408280190d46 0x119c030850f0a26)))) (q (q (q (w 0x81e0d3813a820b 0x4162278105107d 0x15ac30e829f0da5 0x371410386b90d7e) (w 0x6435184c11ab6 0x6344ad8005003a 0x97e22780610772 0x122430e83a51231)) (q (w 0x113c04680a10146 0x1872046c01d0772 0xd7405186f30ad6 0x1a8c260808d1912) (w 0x641dc8061089e 0x36ba046c25f003a 0x18412f808d1c52 0x37c2046c44f003a))) (q (q (w 0x122401d80a3806a 0x97e4ad8c931b46 0x97c71483870911 0x1c6c38f86bb0e02) (w 0xd5c1e788ed0a3e 0x113c04683b5076e 0x119c00c83b900c2 0x9fc3b4408d803a)) (q (w 0x236082808c8543 0x180c2f081ed0c15 0xaa627a8468854b 0x662278019011a) (w 0x8c4244837d0df5 0xee4030844f01a2 0x1f042c987c2811b 0x37140d485b8865b))))) (q (q (q (q (w 0x4b463643a38ca2 0xa94103817c87a3 0x37c41d483a313d6 0x18426083b904c6) (w 0x69c6f54263845a 0x53436c82dd0cae 0x98c2448df31be2 0x1ae4260861d045a)) (q (w 0x1cdc6fe870d0776 0x1a4434586970d12 0x1ce4030808d0d32 0x23622783b91b9e) (w 0x1ddc3a984b107a1 0x27aa131c773065a 0x1741318da5153e 0x1a4434483a11922))) (q (q (w 0x119405c808d031a 0xee4316844f08fe 0x6408280610a1a 0x1c3bd801d08ce) (w 0x1c0412f8076811b 0x1c7c39286bb0e1e 0x1de00e851f0e36 0xf3c03b88ed0ef5)) (q (w 0x2341da83b706ae 0x1c1dc8061089e 0xaa42338019020a 0x66003877b089e) (w 0x194432a82dd0b71 0x1cc4563890d0c22 0x1a64501837b00b2 0x7d41dd88e90dae)))) (q (q (q (w 0x18428785130172 0x113c60a801d09ce 0x4c40f3817c80ef 0x62046c25b0692) (w 0x1de003877b00ee 0xe0c0ab80a30911 0x1dda051c6bb0d1a 0x14343be87691572)) (q (w 0x4b43b9410580c2 0xaf452b808c83eb 0x356c6e28a9f0b6a 0x2d4030851f020a) (w 0x2fc051871b09ea 0xa8422783b90172 0x1222046c1f514ea 0xed41f9818d1c52))) (q (q (w 0x64046876a8147 0x13d423480a300ee 0x113c03083b9017e 0x1a8a046c3b90ece) (w 0x146428d86331afa 0x113c27a8469011a 0xc0a046c3b900c2 0x5dc54f82670ba6)) (q (w 0x270c2c283f90c32 0x1bec28f40a382aa 0x1dc05183f306f6 0x373c39c871b0dd2) (w 0x11a403086991bfa 0x27a41dc8ae909ea 0x23400c81551916 0x66003877b089e))))))) (q (q (q (q (q (q (w 0x265a03bc1e70691 0x1e003877b0032 0x1c6200cc0dd04f5 0x48c16a81ab1726) (w 0x18428785130172 0x305400e800709ce 0x8c4069408d889e 0x11a46e28659079e)) (q (w 0x2e405f84f505aa 0x1c1dc8061089e 0x36b4132817c8147 0x122435c8b07040e) (w 0x31341f9868b0d2e 0x196438d86150a3e 0xb546e78dc50caa 0x2e405f84f5153e))) (q (q (w 0x1c1dc8061089e 0xaa2046c0a3011a 0x113c04680a312f6 0x23600383b900c2) (w 0x265a051c2f70db1 0x8c40d5408d811a 0x11ac23483c70172 0x113c09184e90aa6)) (q (w 0x18428785130772 0x1c0b9808d0cbe 0x18655c8768800f 0x233a046c6e108d9) (w 0x1d92069cce5140e 0x8646b44105800e 0xd3416f887482ef 0x1df40fa831706a2)))) (q (q (q (w 0x31320c6c8650ed6 0x31ac66441ab844e 0x189c32c42318aa6 0x50412fc2bd04ae) (w 0x98e1aa828b176a 0x2d4082844f08d2 0x1d9a152c8350ef6 0x20d415282a98182)) (q (w 0xcb61aa8722854b 0x96a1d1cc4919a9 0xa943b5425f84be 0x97e0a0825e854b) (w 0x20d432680c11c1d 0xf3c30142a5854a 0x382c61588748773 0xd34183887487a3))) (q (q (w 0x21d4524430786a6 0x12c618382e11462 0x2e7a152c2a50ed5 0x15ae46784c3864a) (w 0x21a2303cafb1699 0x41c15d46278b8e 0x8e647581970472 0xce434880d11579)) (q (w 0x1b6215dc2f714d2 0x89c1d146579726 0x1d9c16781ab0176 0x20d400387690ef6) (w 0x2b0c32b43a3889e 0x30c215dc2bb0caf 0x70c19a465f958e 0x196232bc6570676))))) (q (q (q (q (w 0x48c15d46a3859e 0x3374383877b0ed2 0x11a400e850f0a26 0x97c3bd42bb889e) (w 0x113c23480b506aa 0x90212fc105106a 0x97c1d146a58c2a 0x24043bd43a3854a)) (q (w 0x1a0c31886b78ece 0x97c1d186bb8646 0xaea12fc2a50a1a 0x20d42278469014a) (w 0xa0408240a5854a 0x97c61387928577 0x20d405a80070576 0x1aec3be425f814a))) (q (q (w 0x97c05282a50a1a 0x17c648835c814b 0x1be434e8657023e 0xb5434c868b0d2e) (w 0xf3c472425f81a2 0x97a1d1c44f08d2 0x1c1f984890142 0x113c234801d054a)) (q (w 0xb546e2425f906a 0x2943b4825f190e 0x97e15283a3054a 0x1dea1d1c3831be9) (w 0x66c199425f84be 0x57a32bc24119aa 0xb2c36c469d8afa 0x309c08242bf857e)))) (q (q (q (w 0x97c41a80b50d77 0x1afe2cc877484bf 0x321c1f983f90b02 0xa9405286b70c22) (w 0x1d9a052c10504be 0x11a405283cf0d46 0x29612f82a5089e 0xa9405284c10d6d)) (q (w 0x1a9432a40a584be 0x97c47b87a08983 0x30f2052c44f014a 0x29642f785ed09b2) (w 0x256452c425f918a 0x97a26cccab007e 0x48c118425f8c82 0x113c234846b003a))) (q (q (w 0x8c6152850f0a26 0x143435883a309b1 0x113c234846b003a 0x120c3be80a5054a) (w 0xe0c50186888747 0xedc25b825f0eea 0x29428684830746 0x11a4235801d0efa)) (q (w 0x29121d1c773089e 0x171c1e188c50be6 0x190442186630a06 0x13662e283c2876f) (w 0xedc467832514b1 0x1a4438e851f096e 0x14341d1848901a2 0x2e43be8773003a)))))) (q (q (q (q (q (w 0x11a42d287770462 0x1da423580a5020a 0x1ccc2dd4231889e 0x122430181fb01a2) (w 0xfcc1f783f91b4a 0x1ddc05c8231076a 0x11ac234801d0b4a 0x1934152844f0ed2)) (q (w 0x34a118c105014a 0x20d405a8c25127e 0x8cc082877d0c82 0x29428682310576) (w 0x34e1be8488814b 0x73419d80ff0115 0x2e82045c74d0406 0xc9434240ff864a))) (q (q (w 0x294154846a839b 0x173434240a5889e 0xa9607f8a448463 0x20d21d1c0d101a5) (w 0x13a405244b78552 0x15ae2b588428a3f 0x1dea182c1410609 0x1982352c0a509ea)) (q (w 0x15ac3bb86b79516 0x13cc64383ef07f2 0x29425c84d70a1a 0x1a9628f86a50c82) (w 0x1d9a369c31b16b5 0x59c62546a58d4a 0x147e28f87728dbf 0x3722370cc790ef5)))) (q (q (q (w 0x1bee2a18841025a 0x1c063da8a7d0f49 0x326c43186df0d09 0x372236fc7c70646) (w 0x31dc38086df1ba6 0x147a36fc5430df6 0x147e05284f50dc2 0x1e0a37dc5990f81)) (q (w 0x1c063c887811ba6 0x32fa34ec69d0c39 0x7c07a82d70152 0x30443b824308da) (w 0x1a9428f81ab044e 0x2960528007089e 0x2a618f8319032d 0x1df207ac3cd08d9))) (q (q (w 0x84411c40a5814a 0x8e6188834b0412 0x319c60a80b504c5 0x1d9c3b58e3d09ce) (w 0x113c47c8105089e 0x3852131c0a516ca 0x14e4667451f803e 0x4140c687668d4b)) (q (w 0x19920c6c263000e 0x309c3b4470f919e 0x33443587688e33 0x1c6e3b380a51026) (w 0x1da238ec635098d 0x1c6c3b3871f8576 0x33a41e786888e37 0x2fc16a80f30cb2))))) (q (q (q (q (w 0x113c242846b08d2 0x204c06880cf09ea 0x3ce052818d0e36 0x4ac19d82030ea5) (w 0x210c15282bd023a 0x1c8e3bb853310aa 0x1dda392c4d70ad6 0x181e32085330c0e)) (q (w 0x474095808b0ea5 0x3fc46783b68117 0xfac1bd80630116 0x140c12f83c30eea) (w 0x181c2fc872309f6 0x1a4434686a70d3e 0x1c227846b017e 0x1dec39287670a66))) (q (q (w 0x33c066876701e6 0x14cc227848501a2 0x1c6c3b9818d1026 0x232031c263014a) (w 0x138422783750d62 0x23613187728117 0x8ac00f86b11c29 0x113c121824708da)) (q (w 0x147c12240f39b8a 0x266403140ff88da 0x11fc29986de831b 0x11ac26b818d019a) (w 0x204c316844f08ca 0x23408280c1014a 0x22c235418d80c6 0x33c24282a901fe)))) (q (q (q (w 0x63411381ab1026 0x18c11e80a5089e 0xb3c69580f281ff 0x149426c40f3807a) (w 0x1b84046418d8a5e 0x294409848501e6 0x23603180ff089e 0x3fa052c5990ff9)) (q (w 0x18e04680631766 0x2361838a191461 0x1df2079c5d30c11 0x8cc610406380c6) (w 0xbdc0f7833881ff 0x1dac447877a84c7 0x254c07c88a0860f 0xd2a1dbc51509ce))) (q (q (w 0x8d409e88750612 0x1dec173825504b6 0x1d9c3b58865076e 0x18c0828007016a) (w 0x1c621dbc44f1296 0x2ed228fc105016a 0x18c0828a1b016a 0x181e3b389970ed6)) (q (w 0x1a9e3b3800710c9 0x181c0fa83d10ef5 0x621dbc105076e 0xedc3b5460782ca) (w 0xbfc34e43b78ece 0x1a76134826b0cde 0x1c421dbc6a7076d 0x19cc151861d0af6)))))))))) (q (q (w 0x2a444642a38c66 0x12c2353c2eb119e 0x84418446df825a 0xb8443a8a268e33) (w 0x22c234471b85d2 0x1a34381835b070e 0x57c36386cd0dca 0x9b42bf81cb007e)) (w 0x22e22784891056 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66526292647977),(4,109962438246537),(12,855785096552431751),(16,62871669684270893737582734),(22,4685891865225860669488),(37,1035941177416278159),(48,9408924967160811790390),(49,69277353435221),(51,65289853509024612403519621),(54,1080969475564830864),(55,1080987069898621072),(56,1076416940488450089),(59,7121298999747529670705),(66,113260906021007),(69,21103320065377127519980399951817654290),(70,76471679362600695279911062),(71,9335052399378812108852),(72,3136315830585585213446),(81,14905261980171605827628),(82,138549807513702),(84,12819292332),(88,14161494171),(105,391858252457099271),(121,508963388110798895),(122,418881500093194260),(127,8523224525002711048342),(130,92367097618517),(187,1085473625350676640),(198,1148557009107034335),(199,4648863265240792809516),(207,68726725247027),(213,391858251249393671),(214,1139511872942645421),(217,1139531664621707438),(228,30239925592079),(230,140203706269871),(236,9408839382824771846304),(245,436899746759024661),(250,12953329760),(252,18611017558423014092934938014148599854),(259,1315111018065862660),(261,7674633757517434462344),(269,8892199942722308800657),(272,68725181653069),(273,572019280922140745),(280,140202632265839),(284,631424985020559844871157129377),(303,9408979015306290381018),(305,508942495712141344),(328,101712879157288),(329,864792845495894069),(336,106115288703030),(337,1000293939749469428471892009019),(338,1148539962314195094),(340,12080291861),(347,124258908332187),(348,563017031214342189),(349,6826119565518266097749),(351,1819489987679658030),(386,103366375415977),(387,666600918867165236),(388,12953575596),(389,140200686117036),(393,119305065365576),(397,140200551833772),(406,8338666980381257408572),(408,122106193763040056035655730),(435,69826371084375),(454,65289669037080275546341511),(455,8523409192380991725769),(456,8191327264457543311495),(465,391858252457369607),(475,544983389372416052),(476,508967236401733701),(477,224306412503116),(488,9334921797192333467808),(495,139101979844796),(507,38387453479846891496267846),(509,1139548159443738805),(510,972895730300788883),(548,1837521980522930254),(549,9335043410325660934292),(556,14942268070955837972498),(569,66801010733996155004666020),(584,122608969900183),(587,972895731106570390),(597,119305065463880),(600,9334921797192467685536),(603,98962221228117),(606,1646704),(607,52232909922324),(608,563000534983155748),(609,140203907596463),(610,1121520016703504534),(616,549710667369995835210221011076),(620,139104127500494),(655,6678266338072230019093),(656,4649007398023202455628),(678,1035923583082487951),(693,9408979020803647176885),(698,109960826789897),(741,1135039063399170237),(771,855785096552456327),(787,140204712624301),(799,9335137989766662234132),(811,160950945671151469604966121478),(815,88859848212345678522023959),(836,2804229396311381688324),(837,213856219611140),(838,216055242866692),(839,243207025469734916),(840,218254266122244),(841,414377898519330836),(842,213858904293420),(843,222652312633348),(844,224851335888900),(845,959366236768223379),(846,48851704946348715154568486831868002310),(848,1148541615004565708),(849,563009333223759925),(850,17114587340),(851,76471531788648106408878230),(853,3252503),(854,1319616817119240233),(855,3350807),(856,27204041057644087159070738),(859,9335178522157738999888),(861,6752323563882231291989),(862,3252517),(863,1384550),(865,3350821),(866,292763115857453076),(868,3252519),(869,1974344),(871,3350823),(872,216057927548972),(873,77075810226508335091646633),(874,217707194990636),(875,213861052039244),(876,222105241501740),(877,224854020571180),(878,167679415926828),(879,9335065917328413089961),(880,123703514857526),(881,3350833),(882,216060075294796),(883,220458121805900),(885,8191327264458147291268),(887,3350847),(888,8523251547150365327510),(890,3252549),(891,3318085),(893,105564458500160),(895,3252551),(896,77077212111474248343011368),(897,3318087),(899,222657145061452),(900,26643054691),(901,217709342736460),(902,27381252195),(903,1139548159443640494),(904,27112816739),(905,33853465129440271045066768),(907,3318097),(908,106115691323561),(909,9335065917328748642473),(910,4612109407376003186714),(911,6826110525331380805686),(912,3318111),(918,65289853454939626171441202),(919,18135842856281024290144260),(925,14610325770565971460142),(926,18135842856281025699545094),(929,1139548160584810669),(930,9408668240540568223894),(931,972894627433177157),(932,8486403092793753395252),(933,14647138180724011745284),(935,7859137233649826865285),(936,824258248953725061),(943,1080943079768596521),(964,9371909852130196578344),(970,1148557008704356527),(1018,1116981226327769152),(1029,463922444504809545),(1030,463924093772251215),(1031,855785096552554646),(1032,69827377741886),(1033,51682885672982),(1034,67626139820100),(1035,563009333223923780),(1036,69825297276990),(1037,9408812373322977894598),(1038,463909248217432086),(1039,463922444504735766),(1040,2576009637332894140240437096529924),(1041,572024230469492798),(1042,140203706269907),(1043,139105000104156),(1044,139104395952347),(1045,572017629976780822),(1046,51682885394454),(1047,9335065932173967794324),(1048,34088551882774),(1049,140204713017564),(1050,50583374045204),(1051,1013428127551529110),(1052,968391031363379333),(1053,119859049816219),(1054,129757137059964),(1056,1134995625105686592),(1057,140204712886460),(1058,51682885673030),(1059,140204713058524),(1060,8117432152838212812864),(1061,8117324066447155920936),(1062,192970331111500),(1065,990891432280555584),(1066,1148557007965823149),(1067,140200551858348),(1068,1148519072331612310),(1069,1646712),(1070,983112),(1071,101709120978984),(1072,572017632124526614),(1073,1148541612990840974),(1074,101716972797992),(1075,1139528917520589001),(1076,140204713017532),(1078,572024229194113079),(1079,105007051849766),(1080,837769048171552933),(1081,387322213545590788),(1083,30240126828564),(1084,626473224678613065226743316512),(1085,139104395952316),(1086,139104060145843),(1087,3320765255823988736044),(1088,9408979020801700774077),(1089,959366236432547972),(1090,136903627808952),(1091,9334921797192333394068),(1092,1139543211641512124),(1093,972895731106521223),(1094,7010591510958125162646),(1096,67103352950426848959185046),(1097,1139534415481462938),(1098,9335065933273479381197),(1099,68727664771125),(1100,68727664812085),(1101,117110136283270),(1102,972894631594893460),(1103,508942496181854240),(1104,69827377725500),(1105,136901613240372),(1106,571992890495336480),(1107,571992890495352870),(1108,32989040255012),(1109,81917643235364),(1110,563000534983155732),(1111,45633759518740),(1112,572010484829143110),(1113,508960090515644448),(1114,83023128215684),(1115,201766424133708),(1116,33854018585810625662386222),(1117,68723839205408),(1118,1080932636555747369),(1119,572010483352526896),(1120,35737685065760),(1121,34088551882790),(1122,140204713033950),(1123,968379483134885942),(1124,3320765255821304053764),(1125,2140029502323630850052),(1126,3320792278522472734724),(1127,139100905971886),(1128,68725986951200),(1129,100615448477828),(1130,869295895300423853),(1132,139103322218702),(1133,828762948898046100),(1134,68727664771137),(1135,68723839320112),(1136,88517196349520),(1137,869295895434641558),(1139,7121298997547969544253),(1140,3320765255824928448516),(1142,69827377856604),(1143,571992890495377446),(1144,508960090515800137),(1145,122601385640006),(1146,1139534965237235890),(1147,50583239802933),(1148,53332018872373),(1149,1080932634408239145),(1150,69822679752751),(1151,508942496047636512),(1153,508960090381426720),(1154,122601385541654),(1155,4612194960922965778464),(1156,140204578291884),(1157,508942494772543496),(1158,508960089106333704),(1159,30240126844950),(1160,563017031214440493),(1161,38388007008284184792236081),(1162,508960090515308561),(1163,869298094524981415),(1165,201764276387884),(1166,563017029805252677),(1167,4132561614353581309996),(1168,8892344075504718643407),(1169,846777897297813668),(1170,67623992074260),(1171,32989040254996),(1172,562985691240636436),(1173,563003285440167968),(1174,508960089106333764),(1175,495452588020785190),(1176,563009333223923732),(1177,106115557138606),(1178,68725651431484),(1179,563000536661000252),(1180,1121499673590669445),(1181,53332018855968),(1182,900812295524917382),(1183,828761849185280148),(1184,1013430327178879174),(1185,1139548159443697837),(1186,1121500773102297238),(1187,2576098779594782961546606078746642),(1188,436895898602676292),(1190,53332622876704),(1191,4827785482278566801817606686490711),(1192,122606351818844),(1194,14462535618802949210158),(1195,140204713033918),(1198,9335178522163041173659),(1199,972894631594008597),(1200,99516876472454),(1201,47833453846550),(1202,138004615659709),(1203,1148555359906676919),(1204,68723168157716),(1205,69827377766453),(1206,855785096552300595),(1207,1013430876733325513),(1208,999903581619470359),(1209,1126024165952250003),(1211,68725181440053),(1212,1013431976379195542),(1214,508942496047562769),(1215,1017933376647291026),(1216,76169411045734638519992468),(1217,828761849185075333),(1218,138551351550127),(1219,1013431975908450337),(1220,391858252256043027),(1221,8302025743298780012704),(1222,68010194893611054185111712),(1223,130299712094256),(1224,508966136420106257),(1225,972895731307806868),(1226,68727664713788),(1227,68725315903508),(1228,68725315903541),(1229,60480052420678),(1230,495452589698629654),(1231,106115221594257),(1232,136904298913976),(1233,68725181661204),(1234,1013430876934627488),(1235,572024230469492830),(1236,136904298897592),(1237,77077544414117043620905126),(1238,8302007728900404797638),(1239,123315119533106292343693362),(1240,972895730301067411),(1241,118209782145156),(1242,9408979012007084171447),(1243,51131653275669),(1244,896317493198864519),(1245,623989790068521253647528100044),(1246,38387490413869084560539692),(1247,56630419439654),(1248,69521019982603231002017926),(1249,495452588557656105),(1250,4685981958109665878057),(1251,67627347927110),(1252,9335065929974206242976),(1253,69827377872990),(1254,1085473625686343840),(1255,8892344075504450134176),(1256,1013428677844271264),(1257,8892344072205848141984),(1258,972894631594598548),(1259,1071983720074371111),(1260,571985728915503451014106456151),(1261,972894630654935133),(1262,508946894631018513),(1263,7121298997547902492832),(1264,132504104681649),(1265,106115490054289),(1266,8781474434586324025489),(1267,9335137974922451017888),(1269,1783487578738401321),(1270,67103316034402006336290854),(1271,7121289990349184565393),(1272,9408708773487305965734),(1273,139104060407987),(1274,139105000104124),(1275,572025879736934494),(1276,1022420481855627428),(1277,360328106927792145),(1278,1085473625753428145),(1279,7121271975400583848096),(1280,1085473625350774944),(1281,463918595878494230),(1282,495452589698654246),(1283,1076461478293684399),(1284,9408978989464948195503),(1285,828762948898250902),(1287,4685981958109867147281),(1289,55617339886213690410459230),(1290,572019282331623472),(1291,1148555358832672879),(1293,103912372674645),(1294,131951059410985),(1295,1148524020133961878),(1296,4685981958110806876198),(1297,9408978992213794414773),(1298,8855391997672062066729),(1299,1013416031379914924),(1300,14228299911),(1301,1121500773102297223),(1302,131954818285649),(1303,1139534415213011092),(1304,139101174472878),(1305,68725181661237),(1306,8855301925678172479529),(1307,139104999932101),(1308,69827377872958),(1309,1148550411030347948),(1310,9335137989768005722260),(1311,8892199939423304261792),(1312,138004548583588),(1313,1139540462862368932),(1314,140202632134828),(1315,1148541614467588280),(1317,9335065917328413089937),(1318,990909025942659141),(1319,103908211294240),(1320,846777897163571333),(1321,3136320334185749331972),(1322,508960089106317320),(1323,31131979875570177766735876),(1324,140204712902846),(1325,131399223705648),(1326,106115355779217),(1327,69825498669118),(1328,1837530776884428881),(1329,1139540462862303411),(1330,1130522268155822230),(1331,4575283472122610548780),(1332,47832917008403),(1333,968380035106267314),(1334,118210453495989),(1335,53332421550148),(1336,69825498669088),(1337,140204712845502),(1338,106115690905654),(1339,869298094457921700),(1340,1148540514956067020),(1341,139102986404027),(1342,140204712902849),(1343,140204712845505),(1344,108313439215748),(1345,463924642386993193),(1346,140204712763580),(1347,9408812373322977894601),(1348,247725470047715335),(1350,123617351082568498106777646),(1351,869299193969549462),(1352,508960090381459488),(1353,572019282331623504),(1354,4648867771589467684908),(1355,4648867771589669011500),(1356,869298093987987519),(1358,68725651243067),(1359,8389361723),(1360,14429642884),(1361,69827176046639),(1362,69825296998447),(1363,74960485212607560323203220),(1364,869298093988085920),(1365,33852284393686771224117264),(1366,136903760986196),(1368,1040453574143418569),(1369,869298094457921684),(1370,999917329072070806),(1371,140204712902839),(1372,9408924967160811806901),(1373,463909248687333417),(1374,30239858483222),(1375,247725470584791078),(1376,68725651152941),(1377,68725651284027),(1378,1004420927289540672),(1379,56631425687559),(1380,9408974517205159870566),(1382,463924644064911433),(1385,1139516820879220900),(1386,1139543212782264511),(1387,626464157919780223451028258966),(1388,36876001003359885020151812),(1389,69825297104955),(1390,69825297129531),(1391,1148550411634589886),(1392,990910129817288852),(1393,572024229194244175),(1394,4685909891720273322016),(1395,572025876515348512),(1396,22542538678277),(1397,990910129816895557),(1398,8523251546600273789063),(1399,75866884406893704238850142),(1400,999917878962077719),(1401,968378385771675814),(1402,972895727079120967),(1403,972895723387936791),(1404,69826370846779),(1406,855784546460033047),(1407,123314603001751481291939888),(1408,15053047628335000698926),(1409,20771662115917615945649282286008549382),(1410,68725651497020),(1412,571992890025566240),(1413,1148555358832615596),(1414,999917329072046230),(1415,314465183056012789434441646124),(1416,50583642480708),(1417,1148550411030372524),(1418,140203706269889),(1419,1085473625820594321),(1420,571989591960469526),(1421,67103352950408152362049574),(1422,999917878961037335),(1423,138553499295951),(1424,139104395690171),(1425,1148557009375445173),(1426,9335178533707510620334),(1427,1148555358832697527),(1428,68725987065921),(1429,68727664812097),(1430,1824027674583752780),(1431,1783495277937418316),(1432,121502545199136),(1433,1121517267924459668),(1434,1148536114828992693),(1435,1130504673687797908),(1436,999917328870326343),(1437,999917328869679127),(1438,981902929958609095),(1439,562985690770808864),(1440,122602056712224),(1441,7969952822025031950483),(1442,1080995317645164735),(1443,9408979020254428250318),(1444,8523395679932774531204),(1445,1148557009375371469),(1447,436892599463739424),(1448,33853944681730844303654916),(1449,463906499438460975),(1450,463901001544548359),(1451,56631426162767),(1452,7674638256168252850309),(1454,1148538315999994054),(1455,631416522428858306711823810598),(1456,563017030878896181),(1457,1076486768202145926),(1458,53332622876737),(1459,828762947890700311),(1460,8302034751047723458720),(1461,1013428677307343008),(1462,9408965509455546138830),(1463,124255820685381),(1464,569517707998579934010404946054),(1465,508963389319012425),(1466,572019281996005438),(1467,2576145822525718206518734099038252),(1468,990912328840544404),(1469,463922444504735782),(1470,626464158657640977000998150292),(1471,100615448576132),(1472,12282159236),(1473,959367887847833733),(1474,972895731307823254),(1475,1013430876733251732),(1476,69520245219352135872135336),(1477,855785096552300583),(1478,120960709206217),(1479,9408839377876499710124),(1480,1139540463198052540),(1481,563000535318634528),(1482,8892344075504382976160),(1483,990910679573217413),(1484,463901001544704022),(1485,69827377725505),(1486,53332622934081),(1489,8892344075504718635209),(1490,8892344075504718184593),(1491,1148555360108077278),(1493,1148548761964372158),(1494,1148550411231813822),(1495,35737685082132),(1496,46733606690866),(1497,46733606707253),(1499,140203706294462),(1500,140203706147006),(1501,140203907473598),(1502,140204712665261),(1503,2140029502325107499012),(1504,9408839333338694475817),(1505,8302034751047723122833),(1506,1121518367436087446),(1507,139102986543292),(1508,139103322087612),(1509,972894631594926228),(1510,131398552535110),(1511,4686035998007800373303),(1512,4686022496006085025847),(1513,1148541614534819985),(1514,999917878962176135),(1515,999917878962151559),(1516,1121518367436087431),(1517,1040453574143393927),(1518,119859250946183),(1519,4686036006804967137335),(1520,12080816263),(1521,35737819324436),(1522,8191322758109539254407),(1523,139105066508434),(1524,1130525566757953671),(1525,572025879736934462),(1526,1148541614803255456),(1527,35738154827793),(1528,8892402629995650343087),(1529,571992890830938160),(1530,140201759989950),(1531,139104060408019),(1532,1139529467276435661),(1533,571992890495352854),(1534,571992890495377430),(1535,508967235931873297),(1536,999919528296767623),(1537,508967236401635369),(1538,69825297096763),(1539,121502545084448),(1540,1787976332609732614),(1541,122604070223934),(1542,103908211408928),(1543,53330676457520),(1544,53330676531260),(1545,569519521424225367597751271558),(1547,120411020517526),(1548,999919528296767638),(1549,1148518522240155798),(1550,9335065929974743187652),(1551,1148557009039925461),(1553,828762948898160788),(1555,100617462030484),(1556,2089249138005804045390101610545156),(1558,1837528577726980174),(1559,38386715538020300621275180),(1560,88859848212345678522023942),(1561,4612235519709502054470),(1562,563003285440069692),(1563,119859586490514),(1564,123709689569481),(1565,1148557009173799084),(1566,1139548159443722414),(1567,2535603286540910613948541442342918),(1568,563017029805056045),(1569,28110661563314022130049030),(1570,1017926228882333860),(1571,1764713253186827332293595865694212),(1572,563000534513369133),(1573,131957436235919),(1575,12027736547755672788998),(1576,4686036006804967399511),(1577,1139516820879220905),(1578,118211795820692),(1579,1148557009375518910),(1580,490936345016475718),(1581,121502545199184),(1582,140200484135007),(1583,1130525566690705558),(1584,77077802650529023699435670),(1585,1004372544080191591),(1586,563003284634468369),(1589,508960089911697440),(1591,140202632265851),(1592,972894631594336349),(1593,139104395944149),(1594,563012080190726176),(1597,463901001477644326),(1598,495452590436966473),(1599,544757998046121431976292982854),(1600,1148557008368713906),(1601,1139543211641315501),(1602,54432000286740),(1603,4649011904371877331020),(1605,47832447107091),(1606,563017029335531597),(1607,13503584176538181550119),(1610,1747425245675167748),(1611,563003286044188752),(1612,9408852905719624155286),(1614,62127776063527),(1615,1139534415213011140),(1616,140204511600833),(1617,37480869867659605177909324),(1618,10256777048639016419346),(1619,999917878961578119),(1620,8302034716959037333646),(1622,38386900045993434027507756),(1623,123709689569425),(1624,139104999932077),(1625,1022438075987951764),(1626,53332622811168),(1627,119311306784854),(1628,30829305680793252013326340),(1629,463924642588180487),(1630,2656412220204165152772),(1632,17531416839961858464342022),(1633,508967237542551600),(1634,14905261978522136944672),(1635,140204712665269),(1637,495452587550883862),(1638,495452587550908438),(1639,140202699604172),(1640,140204712665279),(1641,999917878961954963),(1642,18135842874295424141901830),(1643,572024230469533775),(1644,572004986935435337),(1645,105565801316527),(1646,1783478785128718412),(1647,13503521126143398363185),(1648,563000536660934709),(1649,68725181481013),(1650,9408965508355497320620),(1651,222854899623056136557652131844),(1653,563003285440184340),(1654,178674532204588),(1655,589329282504680839952236593287),(1656,30830929165428868883472390),(1657,459421593857802316),(1658,463904850171043881),(1659,463901001410486280),(1661,309519165997544756920166334510),(1662,463901001746030614),(1663,495452589698654259),(1664,463918595744276548),(1665,508967237542346769),(1666,8302034738402198470798),(1667,954875284611965077),(1668,1787996129121157170),(1669,4685914399718014181426),(1670,423386199232012307),(1671,572008833883758630),(1672,9335065929974877429893),(1673,4685936913316963606569),(1674,562985691710398512),(1675,33551012259561783922475052),(1676,4685936903971114770473),(1677,179771359150084),(1678,238717171281231877),(1679,3800452665382795665449),(1680,161082346160172),(1681,68726725238869),(1682,140204511600823),(1683,140203706294335),(1684,1004372540053184550),(1686,1035941177416278183),(1687,279808000370424894123485380652),(1688,69827377856572),(1689,67103352950408151153942548),(1690,38387564200843729929953321),(1691,4058747614811375722537),(1692,495452590168531017),(1693,4685981954812607651913),(1694,623989487689483388551901577412),(1695,508942496182009897),(1696,8302034750498370273430),(1698,810742502202318997),(1699,563003286044237904),(1700,68723436593188),(1701,572024229798355023),(1702,68725584339012),(1703,200664764760108),(1705,69826370871355),(1706,549493036112338963),(1707,283753167957860360),(1708,143617668984422448746939432964),(1709,68726725271643),(1710,68726724976693),(1711,14610393325660497461292),(1712,855784546662424726),(1713,27203708975711765798461486),(1714,508967236401504301),(1715,62129789599789),(1717,436895898468458528),(1718,563017031214809165),(1719,52232104517700),(1720,1013431976379195575),(1721,990910679573217301),(1722,1819524072808636460),(1723,572019281995808830),(1724,4685972948712528855103),(1725,119989097577945141587787799),(1726,563017029469773901),(1728,91816603738182),(1729,67627347927078),(1730,572019281996005414),(1731,360328107062009873),(1732,222852783929048802568687697964),(1733,508950742586228783),(1734,2287643992259836583973),(1735,56630687752199),(1736,56631426015279),(1737,19647332235249081842548777),(1738,25994192765705135744663556),(1739,563017030140862524),(1740,414377899861377029),(1741,508950742452011053),(1742,53332018733109),(1743,88253614212431009995194372),(1744,14647097629632178044934),(1746,62128782958640),(1747,15053115172981817532478),(1748,140204712927415),(1749,37936372719621),(1750,35738289045525),(1752,15089828495700107870212),(1754,69521425837986203972141206),(1756,572025878461669447),(1757,807167736690847856388574085126),(1758,9408924968811890999441),(1759,1148557009375518903),(1762,68725584339004),(1765,360328106927628293),(1766,106115154485398),(1769,1148557008100139191),(1771,76473265944723366846775390),(1772,58035117810536893215408182),(1773,508966136890007593),(1774,38387195229924111663145001),(1775,869299194304921649),(1778,572024230267854903),(1781,490917101146767368),(1783,9408979010356272169014),(1784,10773132748769539981316),(1785,2804224892711754342406),(1787,508966136890007569),(1789,16322454104337234301960198),(1792,1139534963693428900),(1794,391853304319385607),(1795,140204712976559),(1796,29140078370836),(1797,9334921797192333525152),(1798,1639378441399410732),(1799,106111328813108),(1800,106115691372716),(1803,314470925933311837236519018500),(1804,26391030702085),(1805,62129655373895),(1806,28412966877248267751669764),(1809,1783494178157273166),(1810,232759024658543927256024277013),(1811,2576009637333004807194080471728132),(1812,243207025671061508),(1813,28412966863737468869582852),(1814,1148538864211968124),(1815,9335070436322008604836),(1816,382836208453361669),(1818,563000536124137532),(1822,69277554573364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6423680130759 0x1c961ac8ce68e47 0x1774236841d1b95 0x1c0c3a0835b070e) (w 0x1b3436786e50d1a 0x15fc0e5815f0d8e 0x19e4687863907ea 0x1c17c886d019e)) (q (w 0x204c2278485007a 0x1aec3b4435b80c6 0x1464003808a8bbb 0x18c17c8a690a36) (w 0x1c9e2d5876c8117 0x113c04887298e4a 0x29a428d8519020a 0x22c03180d105f2))) (q (q (w 0x11b2048c5dd076e 0x22c06880910e52 0x113c2ee82f914d2 0x146c28c8105076e) (w 0x2d44cb409180c6 0x1a9e35383048bbb 0x119400880cb0156 0x146c28c88e88e57)) (q (w 0x1ccc50186be8e67 0x1cce3b4872b089e 0xaec39980cd0d4d 0x177403187690ef6) (w 0x2d42368835079a 0x34439446a7889e 0x1a9c17c808b14d2 0x113c04880b508da)))) (q (q (q (w 0x146c28c8105076e 0x175c33a408b80c6 0x122401a83ac8123 0x184441146a786fa) (w 0xaec07f472998fa 0xdec07fc7690eea 0x113c24280cd020a 0x11b215dc08b1026)) (q (w 0x2c0a399c44f0a3e 0x251a3a6c0a108ce 0x33c42bd861d014e 0xfd43a6883509be) (w 0x20444e58d7d05f6 0x121401e8add0c66 0x18c1db8813089e 0x1aec2d587a68af7))) (q (q (w 0x1dea35dc2bb020a 0x41435d87690e56 0x204c15d857b1c3a 0x15ee38f87330116) (w 0x3fc3b68e170979 0x334082857b0006 0xaec409844f090a 0x147c41a83cd0116)) (q (w 0x22c1ad873300c6 0xaa4236408b876e 0x22c3b340ff889e 0x3fe11e80fe8117) (w 0x69c12042bb8116 0x19d466f833286b7 0x1dec36f876a876f 0x15ee21985648a3f))))) (q (q (q (q (w 0x19c41d786050855 0x40c1998035023e 0x69c0cd81a50912 0x4e439286b101ce) (w 0x2ec4123822b0452 0x22c003844f059a 0x1b9438a84670a2a 0xeec36186e70d66)) (q (w 0x18c28d8519079a 0x7c09c40e786b2 0xb3c3298247034e 0x6962eb86048207) (w 0x1ac62278a330115 0xb34123801f06b9 0x1bcc233808b01ce 0x146428d83cd0dae))) (q (q (w 0x217c28f40e780c6 0x145400380e70ee6 0x39e35882bb00c6 0x22c073823d096d) (w 0x388a073c1050ed2 0x11a405d80c30d22 0x40c18042bb88da 0x1c1c35e86e90546)) (q (w 0x119c26f8e230dca 0xaec0e786331afa 0x121401e89cb07ea 0x30c4654103889e) (w 0x11ac6208c050176 0xf40e781031142 0x204440984851396 0x18c003844f0c66)))) (q (q (q (w 0x11b2081c0e70116 0x22c22788131c4a 0xb3462142a381ce 0x204c2278485007a) (w 0x12de04580e70577 0x1bec14281f50119 0x3342a1837b014a 0x5da046c44f090a)) (q (w 0x1b7c2a188031082 0x2a32052c76b050a 0x36144d383bb038e 0x18c37d8b750702) (w 0x113c24282a3079a 0x1b444aa417781ce 0x2a940d0863b0a3f 0x386c30486730cf2))) (q (q (w 0x284c67883ed07ea 0x13840528177050a 0x121401e84b7011a 0x18c2278813019a) (w 0xa8c1e6810301ce 0x12141bd86be811b 0x8641a540a5889e 0x22345098a310fe6)) (q (w 0xa142cf830f0fe2 0x3343fb87bf0f9e 0xa8c05282bb09d2 0x40c046808b1026) (w 0x2363b4806301ce 0x11ac0738e251025 0x414045808d089e 0x9a436789ae811b)))))) (q (q (q (q (q (w 0x113c241837b0d3a 0xf241d540a5844e 0x1a6439283bb01cf 0x2942448723019e) (w 0x23422781ab000e 0x18c28d85190116 0x18742be8386814b 0x9a4366866f0e06)) (q (w 0x146c241869d04d6 0xf3400f88c88207 0x369a082c46d048a 0x1a6434886d505fe) (w 0x914602801f0346 0x5de23383cd1886 0x122406782a90209 0x146428d80a50206))) (q (q (w 0x89c11e8063000e 0x22c046844f0356 0x33c0bb80fe800f 0x89c00388451026) (w 0x22c031844f0356 0x22c22788f7011a 0x18e4f0834e800f 0x2602045c50d142d)) (q (w 0x15ea046c255119e 0x17ac30740a58a62 0x40e003877881ff 0x298a082c4d71069) (w 0x18120bbc2530b62 0x16a408142a38336 0x96c11a88708577 0x5642c1423584aa)))) (q (q (q (w 0x16cc67d43878ba6 0x12de16a877a88cf 0x1a0a2bec1e7141d 0xfc4302466f862e) (w 0x17b4462469d8c16 0xf8c26485068d63 0x1ace2e383088993 0x1aee167892516c1)) (q (w 0x1a1a366c1ef0349 0x2672368c1191896 0x1ed2373c5cf06f6 0x184463e46fb9766) (w 0x1c8e4dc800e8e3f 0x1cae27884df10fd 0x16e2399c1c7152d 0x36ec2a5474d9a9e))) (q (q (w 0x1e6e18f827c8f23 0x23223cec43d0ad1 0xeaa1c1c3830702 0xe6c2c847a18826) (w 0x28e17980a28f4f 0xf0a3e7c2090365 0x204e2198803887a 0x8e236fc2850dbd)) (q (w 0x8e614284b10c82 0x30f241fc32f0c15 0x296412f879509f6 0x1c641a6425f8c82) (w 0x1e5615e89e28e33 0x4b438d871906a5 0x1c6e09a8e268e33 0x1212420c62d10b9))))) (q (q (q (q (w 0x7540d948459bba 0xdec4228764909f 0x21462d4844f1082 0x2144435c5950ee9) (w 0x150c42d84ae90a3 0x334509487188ca 0x18b44384875890e 0x21c623f82870c5e)) (q (w 0x15d42d08a2d075d 0x12ac2568a4b06f6 0x18bc43588710ee6 0x18b43b28769050e) (w 0x12ae3b588510b52 0x2ef418588f314b1 0x1df4420886b06f6 0x2962255c4ab089e))) (q (q (w 0x12b63208681081a 0xc22255c4ab0ed5 0x7d4705834d035a 0x18bc257854305ce) (w 0xe8423f8767051a 0x6b625584651082 0x1a02255c66b1c79 0x1c61bd864100e2)) (q (w 0x12ba0d6c1ad0ed5 0xb8452e44af8b4e 0xc3c09489ef06a2 0x21c60ef827a90a3) (w 0x2912447ce090e79 0x296419288cf0c4e 0x235e0ef85f48c4f 0xd2a472c12d0ac5)))) (q (q (q (w 0x40a475c66315aa 0x28c41a741ad835a 0x23de174830891e7 0x255a480cb2113c1) (w 0x24666688a310bde 0x3612264c4c910d1 0x304493492582aa 0x252e02a83b2928f)) (q (w 0x1f5a3e7c7cf069d 0x135c31f49538b46 0x5f40548b8a92ab 0x19cc17a89bc92b3) (w 0xc7442b495b8cee 0x25d62d0877890af 0x255a4bdc1230675 0x14c42af49818bea))) (q (q (w 0x75c10e49af885a 0x1bc24dcc09d012a 0x293c33246f18152 0x27be29c83c293d3) (w 0x21aa506c2f919e9 0xf44584a118b9e 0x28ce11582429433 0x902522c2fb0e79)) (q (w 0xbc467a4a498e36 0x2606256898094c7 0x2a2e227880b0ee9 0x32c4546c2ad05d9) (w 0x296408286411086 0x6b41938a8b0a1a 0x1a8625686a0820b 0x16543be82a90209))))))) (q (q (q (q (q (q (w 0x2a2e0b5879a820b 0x15da54dc98f0cc1 0x65c2e38669036a 0x6d654d861f0c8a) (w 0x6d466d898f0cd1 0x20d426b846d06aa 0x1ddc0ff87750b9e 0x165422781ad064e)) (q (w 0x4163b282a9020a 0x330a0d6c0591219 0xafa0dac1ff1422 0xdf4714483583de) (w 0x25d40828840931f 0x28462e88d2e820b 0x60254dc1330481 0x17344b34aa580b2))) (q (q (w 0x2040f187a692cf 0xac54040818106 0x78e251838e8107 0x34421c7c2330e9d) (w 0x4ac6de474f893a 0x2a0629f8b228f4f 0x12c21e8c28b07a1 0x77404044b1850a)) (q (w 0x2abe0ac8c7a8103 0x37ca565c62315dd 0xb6c6714acf8072 0x2a4055827695a3) (w 0x24e412a81430196 0x2b5611982831246 0xa0c50483231711 0x1654082877d0466)))) (q (q (q (w 0x2bbe28686269413 0xc941e188cf1509 0x2c9257dc5410a72 0x14cc3134b03863a) (w 0x2bbe577880a960f 0x189a591c44f0f5e 0x2c8c3ba807115f6 0x2bbc3c540718efa)) (q (w 0x28243be884100e2 0x1c6082844f0b2a 0x300a227c1430151 0x52c51046278826) (w 0x2b5417580a904ea 0x16843bb85950eea 0x8f445184650466 0x16c34c48a38ed2))) (q (q (w 0x107402d88c89413 0x1ddc69a87749193 0x1d9445185a10b2a 0x16a408280711082) (w 0x41646c884680e3 0x1812420c62304f9 0x1c43bc48a38352 0xeac46483ac80e3)) (q (w 0x246e48d85e09193 0x5f2510c4350ac9 0xdcc4a54ad583fe 0x161c01d868e95df) (w 0x233c11a4afb933a 0x13ec2938562846b 0x233c53d81969647 0x2d3630f866494f7))))) (q (q (q (q (w 0x1c25adc6f70145 0x35d419c4071800e 0x313c25d84849717 0x58225dc7030e0e) (w 0x14141e14037806e 0x16543bc416189fa 0x2e86143862e973f 0x23a5d4c3110959)) (q (w 0x26a2047c50d0a2a 0x2ef63e18bb5850e 0x1ec63f987df0f62 0x143428a8dd30ef9) (w 0x30860908752982b 0x2464421485190a2 0xd3c10681b2984b 0x83628a8aca8367))) (q (q (w 0x1d0e32087431065 0x25b2565c69914c1 0xcd44b6c24305e2 0x310657285509857) (w 0x152c3c8845514c1 0x310e112827c8f23 0x199433081bb0de1 0x1454106854f09ae)) (q (w 0x2cc43a1420d8efa 0x315c5d3831b0a1a 0x7fc4604b318c82 0x2cc63b28b310eee) (w 0x1dac091876b041a 0x20641fa8d16841b 0x121c245886108aa 0x313628a8add196a)))) (q (q (q (w 0x48c6268b310ef9 0xa64362820d019a 0x18b43b287670ed6 0x38440b58c42841b) (w 0xaf41748a310486 0x310e0b581969663 0x19dc178827d0b8e 0x19a431186310c8a)) (q (w 0x17ec6eb4c4f8cca 0x313c3be4c678b62 0x30542a784d7184a 0x31a63b3820d1662) (w 0x4843a9830f0435 0x165c3b6421b823a 0x313c26b8d3b18db 0x2cc410d8777182a))) (q (q (w 0x31de5d48160989f 0x1dbc627877d1086 0x31a4627cb3100e2 0x2e7c1068767019a) (w 0x301468b4c698ed2 0x30943be88611032 0x32d42a884d707da 0x301624384550a9e)) (q (w 0x17340f38cc30ed9 0x1ddc2c8834f0b2e 0x86c627827104de 0x301408e856d10a2) (w 0x9141218133057a 0x31a4245882d06e6 0x1d943b4820d182a 0x2c22106cb9f0ece)))))) (q (q (q (q (q (w 0x171c5c8421b83d2 0xcd441a83389613 0x171c37848359aea 0x1f408c46f19722) (w 0xdac2bb4c058a62 0xbc40d94c4f8b8a 0xd34427835298d3 0x18b414c86f086a7)) (q (w 0x1a9e1aa86a68de3 0x1db42e38a430d1e 0x9dc156859705da 0x186c1158131026a) (w 0xaf41218247044a 0x1da43b387650de2 0x1dbc10687730a02 0x2e7c316829900e2))) (q (q (w 0x291437046f1819a 0x7fc244833306fa 0x165c2c9876d0eee 0x1b1432682430c36) (w 0x1d943b3820d0ee6 0x1dac16686f10ed6 0x7d42b246c58ece 0x17c42c8840707fe)) (q (w 0x17140cb83c302d6 0x199432286430b8e 0x1dcc2808b91169a 0x1db2203c0710ede) (w 0x186c447859701a6 0x28c412180cd037e 0x1b1420382bd1662 0x8343b387650ed2)))) (q (q (q (w 0x7560ea819681a7 0x1b62106c1fb1ae9 0xcea203c2c105a2 0x131a106c335041a) (w 0x1b1628c84550c72 0x1b8616282d70db1 0x1a9211cc9190471 0x1bc66128a590a0a)) (q (w 0xafa3dbc7b714ea 0xafe41a820d0312 0x1d4a41ac0dd1515 0x34a427cba5023e) (w 0x63460f40d38b32 0x8a4121418d84be 0x167e2cf876c911f 0x1d9c0698be30ed5))) (q (q (w 0xa5435987ce948b 0x7d415e83530cd2 0x1ace3b3825d124e 0x1aca3e7c9c90785) (w 0x1c43b785430a02 0x11d2359ca4501a6 0x199433486210ade 0x34ec2ce87769663)) (q (w 0xe842598b3109ae 0x1dcc038876f08fe 0x135c1a9459f8b3e 0x108c2a8854b023a) (w 0x278c3a985970eda 0x97428a859f052a 0x1dcc49382bd148a 0x34e06987670d66))))) (q (q (q (q (w 0x1df41a9c3170de1 0x2914038876f01a6 0x9ac01f848a81a7 0x2fe41e1459f81a2) (w 0x7d459189a50ad2 0x34a359c5010a86 0x4ac5d240d38b2a 0x183630689f28de3)) (q (w 0xeb2522c36b0785 0xfd439d4a4d949a 0x1cee24588610e96 0x218424381cf1031) (w 0x4cc623473b8e76 0x7fc1688b8a9663 0x89c598420d841a 0x2e2e2f68a449663))) (q (q (w 0x13525cfc5411189 0xf0c321845d12ba 0x14042b2843f086a 0xdf4526848492bb) (w 0x1c2c34c874b006a 0x149c1e183c50776 0x25741bec50d0a62 0x2dc07d80ef0d8a)) (q (w 0x1ddc3b38223017a 0x34c05a877d0a02 0x474193811f0ea6 0x2576038876f0ee6) (w 0x60c1e781a714cd 0x28742ba89dd1322 0x26463bb83a10ea6 0x1b942e683b91c09)))) (q (q (q (w 0x5ac03d81e50d1a 0x49c51883430d6a 0x26440438a4b0366 0x1b7c2b287650826) (w 0x19344ae876b061e 0x3bc362837d023a 0x88c05e80b701f6 0x1dcc28087770ece)) (q (w 0x2d4038876f0efa 0x7bc65c43b981a6 0x2fcc47780d103fe 0x16643b2495d97fa) (w 0x193421a899113bb 0x1ad41ea86e4949b 0x11ec09385b106aa 0x190c22e80870cc2))) (q (q (w 0xe8452683c3088e 0xdf408e85650826 0x1c43b787730a02 0xf6c5fb847a810f) (w 0x1594043812787ae 0x15e41dc876912ba 0xdf407b80f9023a 0x2dc07d80ef0d8a)) (q (w 0x1ddc3b38223017a 0x1dbc3be87730a02 0x21e06980b500e2 0x230407bc1ff13b9) (w 0x21e3b380870eee 0xee628c8455090d 0x279432185cd0d6d 0xd0c51883c302d6)))))))) (q (q (q (q (q (q (q (w 0x292c0d98435087e 0xdf42b284131322 0x1c43b785010c9a 0xc3c09687770446) (w 0x121a1eac6df0eca 0x146422a8485131e 0x97405e80b707aa 0x29341e143d5816a)) (q (w 0x2e4433283db0c86 0xf5e038876f0a02 0x39402080830125 0x135408c847b01d2) (w 0xf0c03d864308ba 0xe8423f8a4d088e 0xd0c19e8a3105d2 0x4b41be856507ae))) (q (q (w 0x396038876f0a02 0x3942238a5d06a1 0xb840938309149a 0xdf42b283d705d2) (w 0xe84038876f0a02 0x6ac56c40e5825a 0x15e407284550c72 0x1da411387770446)) (q (w 0x1dac1ea80b7017a 0x1d9c06980b5010e 0x1db2043c7730efa 0x34c05a8087170e) (w 0x1c43b787730a02 0x39608e884e810f 0x1d4c0fe859d0ec9 0x49e2808ba501d3)))) (q (q (q (w 0xcec093812b01d1 0x1dbc280837d01ca 0x38ac39d40e580e2 0x2b8a074c51908aa) (w 0xdd466c8c7f0c26 0x1dbc28080e50a36 0x2dc16680e900e2 0x2d42bc825d017a)) (q (w 0x3962fc876701a6 0x90447e817502bd 0x1a3436382cd1b5a 0x3a647782f9044e) (w 0x6c12082bd10f5 0x2ff406880cf01d2 0x15e40728769044e 0x1c43b7850101a6))) (q (q (w 0x20a41e140e58ece 0x4b40528565087a 0x179430740e98a02 0x2e443228a3113c2) (w 0x155c1e185bf0cc2 0x1acc05280e90a4e 0x1404072876b025a 0x1db2072c0710ede)) (q (w 0x21c07280e98b36 0x357a043c7730efa 0x107430586090b6e 0x34ea072c70b13d6) (w 0x31b428a88b301f6 0x34c3be80870eee 0x57e22b8d0c824f 0xf470287471161))))) (q (q (q (q (w 0x2f405b873b0d1e 0x1c43b780b50af2 0xe84259825d0a2a 0x1d94074854308fe) (w 0x17e43b380d30b3a 0x1054362870a8357 0x153c2a580ef0836 0x2f43488a3d09ae)) (q (w 0x2d423f83a10966 0x57c2a180710ede 0x3a411385150b3e 0x21c09381ab0ed2) (w 0x16543b3877d01a6 0x3a60ff8c0e810f 0x49e17f814d1185 0x21c038818d0edd))) (q (q (w 0x1a6422686a6831b 0x13b41dd847708fa 0x154c289850f09ae 0x2f405b81231166) (w 0x1dbc05a82390ed6 0x316a0d5c42100e2 0x3a43b58c25182a 0x108425981ab0eca)) (q (w 0x21c069847f0742 0x34e3b3818d0ee6 0x31b20d5cc771849 0x21c6df877701a6) (w 0xbcc276887e81a7 0x66c289850f0386 0x22cc19d83350aa6 0x89c16681230482)))) (q (q (q (w 0x63463687730842 0x1ddc3b380d30ed2 0x1c41a9876e81a7 0xb341788c108473) (w 0x8e43b580d318ae 0x21c3b3818d0ee6 0x103c02940d38b2a 0x392029c3970b22)) (q (w 0x63624384550e96 0xcc211cc0d11511 0x2be413486770902 0x1c6c34b82fd0c76) (w 0x65a198c2270472 0x1b6c58043539516 0x2dc05e869686fb 0x19141a943d58dc2))) (q (q (w 0x19a433285c70c46 0x13f422e847486a7 0x10fe66884ac87af 0x2232256cc5d16f5) (w 0x374c14289810212 0x210a084c3170962 0x179c51883c309fa 0x1a9434244d58bd2)) (q (w 0x13565a5831709aa 0x19045a586a50d05 0x10bc68087b88aaf 0x6bc30783550826) (w 0xaf449380b508f2 0x17042f38869104a 0xc7427e81970786 0x1a942618557187a)))))) (q (q (q (q (q (w 0x2d2c32084d50f82 0x179627e83c2885f 0x13543d283230aad 0x2d2c352442f885e) (w 0x10be2178641174e 0x183a2abc6170909 0xd2a353c763086e 0x1e7a35ac2190516)) (q (w 0x94a35bc4d5198e 0x361a09ec28b027a 0x108e58b87630846 0x50c239c4730aed) (w 0x16943c984230612 0x27d41bd861f0c46 0xb9c4a985bd10f6 0x188c09e44238f46))) (q (q (w 0xa2c35a88eb0612 0x1ffa09ec2e70432 0x86635b84230b26 0x2c941e1831d1775) (w 0xba418588808847 0x1cee22e862a8d6b 0x1d1e2e081af0c1d 0x179c5cf474b8802)) (q (w 0x19041928c3c8f3f 0x11ec05a863e9053 0x2206206860e909f 0x11ea475c4330af6) (w 0x23aa477c5771a8a 0xd1c0524953825a 0x278407f40a592a6 0x231207fc2e11462)))) (q (q (q (w 0xd1e2f38c3b0e96 0x1d2e28088470ef9 0x2eaa4a9c5410985 0x173469c495d862a) (w 0x31744ce49818a1a 0x25762f9895c931f 0x264628088431462 0x46408b80af01d9)) (q (w 0x5b41cb8590815f 0x334431416d8be2 0x1a142e68c4b133a 0x1db418a877506f6) (w 0x25bc3268e2d04be 0x307c26c845d0a4a 0x188c12943978a02 0xb9c14583fb0282))) (q (q (w 0x2674178823093cb 0x32605580c88463 0x60a51ec6211839 0x20ba526c75f0aea) (w 0xf5a417c4a90a02 0x28f251bc643146e 0x14045c886650ade 0x13645fb8c1c8adf)) (q (w 0x15ba51ec501148a 0x14bc358456f8952 0x2a266418a7a8d63 0x5541bd89bf1089) (w 0x2b661078a30908b 0x2062571c2fd0db1 0x2dec40f880b04ca 0x8662fc82189603))))) (q (q (q (q (w 0x154a5c3c4071989 0x2e9620d8b9f89da 0x2e1c17b81e90671 0x2e9c26a87c0970f) (w 0x1a942b54ba78c82 0x17e435b4bf79696 0x1a9426184228d6f 0x2d2c3208bf709fa)) (q (w 0x2eec4a98b028847 0xdec3d044c38c82 0xd9452287d701fe 0x164c47787ff06aa) (w 0x188432182e905ce 0x211c413887b0c3e 0x16f42fc864d1092 0x33d417886829093))) (q (q (w 0x254e2868641174e 0x14344a984d51bdd 0x1ee468f87c092a7 0xd1c3d285a30d6a) (w 0x254c2c984d50786 0x141427e85bd10d2 0x1e8a424c8490efa 0x1ade42487970d6e)) (q (w 0x8f421182190f91 0xbf452442198d6e 0x108e113823902be 0x10042a8811d015d) (w 0x100607f8413080a 0x1ee45bd8afd103d 0x108c20087a50f82 0x213c2c98365148a)))) (q (q (q (w 0x191431085bd13e6 0xbc443d82bd0c86 0x145441386310cee 0x1d243d044018432) (w 0x168c1aa860f0f32 0xba42c988ef13c2 0x187c43d85bd05ce 0x1dac41386450c42)) (q (w 0x18c433985cd0802 0x100610c8515104e 0x90411c8adb0e35 0x108e113815f0846) (w 0x141427e80ff0785 0x1734480860e81ff 0x3fc4fa86310ce6 0x8207fc5150b7a))) (q (q (w 0x1daa0dcc0990372 0x135c2a5841301fe 0x1d9410c85150802 0x104c0f3860e81ff) (w 0x1d4a10cc5510676 0x1d1c1764401886e 0x173410c81250802 0x29143be85150ce6)) (q (w 0x211c193823d109e 0x191431886210b7a 0x21ec15e88270c86 0x290c128847a824b) (w 0x79c0fe86a684a3 0x94452285eb0676 0x212c3d18a890246 0x211c2de85f90c9a))))))) (q (q (q (q (q (q (w 0xaf441386430c42 0x48c10c440190f6 0x100428a86730b9a 0x21ec31882bd024a) (w 0x1df2092c5bd104e 0x104c30783c30bce 0xaf419d855303ce 0x141427e85bd0246)) (q (w 0x1df210cc12509ae 0x8662de821910d2 0x135c10c85151739 0x3fe3b980ff024a) (w 0x2ee2092c50d0399 0x8210cc3150be6 0x104c3aa8a5d00fe 0x153c2a5811d0242))) (q (q (w 0xba451882190f12 0x11fc3c1816105c2 0x1a1210cc50509ae 0xba4518830b0be6) (w 0x17cc35281cc8617 0xc5614a834a839b 0x10063bb89150ea5 0x4a40d944378a2a)) (q (w 0x173c3bb4437886e 0x1c1a353c0d30eea 0x115450c46b786ce 0x31346ba887f0976) (w 0x253c0b581970332 0xbc42e6878b0f02 0x19dc33989a710da 0x1b3431186310c8a)))) (q (q (q (w 0x319c5728665169a 0x154465a88b309ae 0x1c1a25dcadd0a9e 0x1d1e65a820d14e2) (w 0x11740cd88ab08f5 0x17cc30283c3040a 0xd9437189570b9a 0x1374213878514c2)) (q (w 0x33442a785511166 0x17142d881bf0f06 0xa8c66a45f39066 0x363c2e68241016e) (w 0x1c043428227124e 0x20cc2d885f30a1a 0x24643bf878b0432 0x1e4c51882e719a2))) (q (q (w 0xaf4326878d0f06 0xa8e07f87768433 0x249c11c80bd0d31 0x1da42f9c15f044e) (w 0x18142e68c3b14c2 0x16c43a18551057a 0x1b8e2a784dd1066 0x21fa2f9c5f314c1)) (q (w 0x1362176c2ed0536 0x1da45858ba90a72 0x20cc3a1864105da 0x1b8c2f981ed03ee) (w 0x154420c8cb5057a 0x383a371c54f09ba 0x6e2380c7970c9a 0x1b8c38047498252))))) (q (q (q (q (w 0x1e943528b0a8dc7 0x193442986e28e03 0x2c5417646e38efa 0x13b42e681c503ee) (w 0xbb62a986030c16 0x8e405e80b71595 0x1d223aac227124e 0x1a14625874994ba)) (q (w 0x29d43db875705c2 0x104c21387550f4a 0x143c28982bd05da 0xbb628686411616) (w 0x1d5e4e184831995 0x1d5a047c2ed011d 0x4943e085cd02aa 0xb8c6f781971c0e))) (q (q (w 0x16c42e2808f05ce 0x1df428687431066 0x3fc10c82a30dc6 0x154c15e8754811f) (w 0xf0a092c54f0a1e 0x1b8e6f782ed8616 0x1e5c1e181cd119d 0x1b8c09282ed0eab)) (q (w 0x1d22092c54f0a1a 0xf0c3b182e100fa 0x104c21381250f92 0x135c27e85050aa6) (w 0x3fc10c82a3011e 0x33d46c886d8811f 0x131c3c886110c7a 0x152c21085f308aa)))) (q (q (q (w 0x4cc49380ef01f6 0x1a3437e86990d2e 0x8e4120813502be 0x298c3424125844e) (w 0x182c2e681c50bc2 0x144c2a4873f0c06 0x2dc09286970a1a 0x90409a8239124e)) (q (w 0x20cc2d882bd044e 0x2c2c5d489ee824b 0x1c043a186410ed2 0x17143a18641024a) (w 0x1df43268e3d1066 0x5842a0830a824b 0xc2e0d7821c8433 0xc2c0dc84031189))) (q (q (w 0x4843ac86a500fa 0x8f410c8cdb0786 0x141427e811d01fe 0x1d5466782ec8373) (w 0x1df428284fd0372 0x1d94151808f024a 0x18140f38314811f 0x49618b86850b9a)) (q (w 0x153c286823d0c5a 0x143458587770ed6 0xf0a0dcc6410a9e 0x49210cc7c3087e) (w 0x171c2d88ccf1616 0x199427e88690b8a 0xc745fa41258c82 0x8740cb807d0042)))))) (q (q (q (q (q (w 0xf0c09081cd0eb2 0x6e408e8219024a 0x16c407f862d047a 0x135c43485c50b8e) (w 0x23c320866509fa 0x23e3be864d1c7a 0x2dd44d382a70601 0x90409a8e28824b)) (q (w 0x18543088ac70486 0x21c3ba867310c2 0xaf428a866b0d4e 0xaf428a842305ce) (w 0x23c17387650ece 0x184c43a41b981fe 0x6e43b541cd934e 0x269c309880a8373))) (q (q (w 0x19dc17884368433 0x153c26b86650c62 0x6e4047851501fe 0xbb60b78274854f) (w 0x2a62185c3091bbd 0x18c4305867703ce 0x135c33486650b62 0xc5628a84211a76)) (q (w 0x199431889a70ee9 0x29843778124863b 0x2dd41b381c702aa 0x152c3ba86a71b0a) (w 0x19ac043831d09ae 0x5b41e141258a2a 0x5b606280c7001e 0x14544928c6d0ee9)))) (q (q (q (w 0x49461089e30542 0x3fc3bb8765062a 0xa9c08e81b9011e 0x23fc3b2408f8ed6) (w 0x48c15182bd011e 0x31742a740ff811e 0x19942d884d70c0a 0x63a092c64110d2)) (q (w 0x4943be41b9839e 0x48c0ff833905e2 0xa8c07f808f0eca 0x48c28a84ba824b) (w 0x29ec321816c854f 0x5b62b686650896 0x14542a884190e8d 0xa8c09282a70246))) (q (q (w 0x23e3b9808f01fe 0x28a07fc5cf1999 0x49619d833503f6 0x91a151c41f173d) (w 0x36c2153c0fd01f6 0x20b42cf431582be 0xc560af8699062a 0xc7620f84ed0a95)) (q (w 0x108e16881f30675 0x16ba21bc26510c1 0x16c409885770ada 0x27ec305818306aa) (w 0x8061d0820100ba 0x112e21d84310785 0x122a25dc543011d 0x202c1bd86170cbe))))) (q (q (q (q (w 0x143c26e854e898f 0x297c40c8b7689db 0x3f407d89268a93 0x153c26e8a608b3f) (w 0x23f40d244dd8aa2 0x249c09b86e114ce 0x1c1c18a80bd10ee 0x32d46208a7109ba)) (q (w 0x1b246a5870a826f 0x202c263861308aa 0xcd40e181f8862b 0x131e53882cd1182) (w 0x1c1c0928263080d 0xb3405e892689bb 0x15260cc85488bc3 0xc2440c819916ed))) (q (q (w 0x20a434245f385e2 0xeac00b835e8c7b 0x323c135465f875e 0x328c32f848306f6) (w 0x337437286f50e72 0x108428785130a2a 0x197c37a8cdc8d4b 0x1a3422b89888d4f)) (q (w 0xebc00b805f0d3e 0x17e1bd8d8f0756 0x164234fc0b7124d 0xa8c26e46c98c3e) (w 0x10be21787768dc7 0x22cc1138ba50d49 0x12cc21780710c9a 0x150c23f862d0742)))) (q (q (q (w 0x48402f87748d4b 0x12cc21784210d4a 0x150c316847f0742 0x8f406984bb02e6) (w 0x1ddc26a876a885f 0x1a41058a308d4b 0x1dac3a988430252 0x153c209842709ae)) (q (w 0x16c441e46ef8aa2 0x1c062a9860309ae 0x4a410b80690135 0x1c0420984270ea6) (w 0x143458a85cd1896 0x19343b6876b0dde 0x8f4069866b0976 0x1a9635285f9085e))) (q (q (w 0xf0c04184fd16f1 0x2d421d84310126 0x28c4493820b00f6 0x1a41a782bd05d2) (w 0x1db46108317042e 0x10bc352811d0ed6 0x19ac3268e3d0976 0x66c6c788ca80d3)) (q (w 0x1dd405b82f705e6 0xb3449383350482 0x89c09188c10bc2 0x20e034823d01a6) (w 0x1064105c4ed0dc5 0x153c26b8bf70eee 0x20c3b380690aa2 0x15ac26185e4885f))))))))) (q (q (q (q (q (q (q (q (w 0x82c3bb443b9696 0x10bc28685130876 0x48c04180690ece 0x16943bb406980d2) (w 0x145425d864d026e 0xd22041c0690efa 0x100409482170be6 0x2194538813d0eee)) (q (w 0x32d4041876705ce 0x14543b584bb02e6 0x2dd2041c0690efa 0x1ddc6c285cf086e) (w 0x1dd4580876d0b5a 0x145425d823d010e 0xc2209bc0690efa 0x85c1a482f10a92))) (q (q (w 0x4f43bb8c21063a 0x4dc3b382e710ca 0x20c08e84bb02e6 0x1a43be85150ed6) (w 0x12142bf86be8107 0xbe468788190cf2 0x1a425d877d0a2a 0x135408440698106)) (q (w 0x20e3b584bb0356 0x1dd42d281cd0eed 0x1dac60a823d010e 0x5cc42f80830efa) (w 0x20e03487690976 0x12ec3b58c530ecd 0x20e04180690ed2 0x2a341e1853914b1)))) (q (q (q (w 0x2d2c4218743068e 0x2f41c18afa810f 0x1b641148243016e 0x1c1c2ff81fb03de) (w 0x106427688c1059a 0x1a43b480870eee 0x8f40698775064e 0x153c26b8551196a)) (q (w 0x131c2a840878106 0x42656e8c41196a 0x42415f85cf0d6d 0x21c3be8c41062a) (w 0x8f40698775196a 0x20c03484bb02e6 0xbac36988ce810f 0x12ec18282330502))) (q (q (w 0xc52084c0690ed2 0x220c11a4137996a 0xa0413d888d02ca 0x181c469413d871e) (w 0x4f61c78281027a 0x7e44de82d1066d 0x20342ed8551196a 0xbc452f88190cf2)) (q (w 0x5cc56e8137027a 0x1a43b484bb0106 0x21c3b381090efa 0x4dc2ce8774826f) (w 0x1c9a09bc4bb0eee 0x1df409b86bf0432 0x12ec04387670212 0x1da42868ab6810f))))) (q (q (q (q (w 0x21c28a877d00d2 0x161a034c0830246 0x2a4303408386e6 0x4260698774810f) (w 0x1db43ba88450ec9 0x18844b7874b0ece 0x23c28085bd0cc2 0x29452288ee826f)) (q (w 0x4dc3d282e9014b 0x1884321861f1722 0x23c28085bd0cc2 0x4f6173876a826f) (w 0x23c2de8b91026e 0x23ac4018564826f 0x2fcc43681e70a1a 0xaf417c8335023a))) (q (q (w 0x198432186311722 0x1d2c3b485010b7a 0x902047c137011e 0x185c22b8ac71bf6) (w 0x4de405881f0c36 0x10ac1af81fd1a39 0x1b9438587150dea 0x14641d683af078e)) (q (w 0x1a43b941ab8a36 0x7e634b8406839b 0x187c31086430149 0x16f443d882705d2) (w 0x2960e685010ed6 0x1404052813d10f5 0x4ac2ba40a5839a 0x14340d58a450af6)))) (q (q (q (w 0x1dd409b884f06f6 0x1a403887670eda 0x188443d82bd0bf2 0x1d9428088270c86) (w 0x734047825d0e96 0x74c3074069814a 0x2a2405488410bd6 0x29142198c831702)) (q (w 0x1884321825106de 0x1a42de887b104e 0x168c0e68501011e 0x1592034c62d0b5e) (w 0x1734693408f8256 0x16c415e86050666 0x14043be8c1f1086 0xa40a440a583fe))) (q (q (w 0xf5c4d78a3c8053 0x734253850106ca 0x37413e406980d2 0x18442418580826f) (w 0x1dac4c88396827b 0x5262d281cd0efa 0x173466a81fb0c09 0x1ddc299863d016e)) (q (w 0x210c2d882bd124e 0x363c1138501183e 0x171435086828357 0x1da2105c641183e) (w 0x171c0d5820b0636 0x5240e6877d183e 0x52603485a502e6 0x6ae4ce82650b0d)))))) (q (q (q (q (q (w 0x129c0d5837b0ed9 0x1dac3bb85cf0d66 0x1a40e685a50292 0x217c38c876a8417) (w 0x1a40e681730416 0x31f4253876c8417 0x173c33a86110d66 0x1694105876b0eee)) (q (w 0x82e0a48069039a 0x2ff4411813d16e9 0x285209ec5cf05f2 0x1b1c0fd86e50b6e) (w 0x161c01d815d1982 0xd9c1bd8223133a 0x208c17d82f50b9e 0x16ac3b68c7d0c22))) (q (q (w 0x16943bb85cf027a 0x52403481730416 0x173c17c8728827b 0x104c0478a2c8293) (w 0x14cc34285cd0c06 0x29ec3bb83a1064a 0x1df460f88550b62 0x524047c7670a02)) (q (w 0x21c00741498eee 0xc1414080c505d6 0x5243b48c27071e 0x27943b585ab0eda) (w 0x73428085a50ece 0x1a63ba8069027a 0x1dda043cb811515 0x4da052c765014a)))) (q (q (q (w 0x1b1443f413782de 0x3c416882c1083a 0x1b345f9860b01fa 0x5260698068827b) (w 0x60c0a6805b03f1 0x2a9a0aecbf302fa 0x171c0b641f996fa 0x1dac17386690b8a)) (q (w 0x1a40e681490a02 0x82e1b7857682db 0x23c3bb81ff17e5 0x5b40a4823d0eca) (w 0x1a415e8593039a 0x97414b81f9011f 0xc9c0a485010c5a 0x45a0fcc1cd02da))) (q (q (w 0x63423d850d0162 0x374007801106de 0x20454580cd01ae 0xccc08e82f105ea) (w 0x7fc11182330676 0x11fc3bb80a50ed2 0x164c0a487650ada 0x5b403481cd0a02)) (q (w 0x233c17182bd03f2 0x51c10540818292 0x1e0411980868163 0x63641a800e810f) (w 0x2e044b98aed001d 0x8cc0cb86450632 0x1a42b68781010e 0x1a3404f818c810f))))) (q (q (q (q (w 0x15e40df80370d8e 0x15c433340378ed2 0x16401b81970c8a 0x8cc0c1817d00b6) (w 0x1a43bb876903fe 0x21c098850110f6 0x2a9c0a48143028e 0x52431681f90102)) (q (w 0xde0e6816d064e 0xce409881770279 0xcc0ff822302ba 0x29a43b2800f0eee) (w 0x23c43d80a505f2 0x1404316825d052e 0x52401b80c7018a 0x2060e6816d064e))) (q (q (w 0x3c0b58a0719dd 0x92412688cf0ed2 0x31c06280690ada 0x3741a940878292) (w 0x31c0628769001e 0x52401b8081010e 0x1db40e6850100d2 0x1a42cb80690b32)) (q (w 0x1a620485f4806f 0x210424d81df0b1e 0x20634186850c42 0x21e29584a30925) (w 0x124a047cd2d04f5 0x302a052c45b093a 0x4f613d889105e2 0x11d20a4c1ff0c09)))) (q (q (q (w 0x38413b415d948a 0x5de226849a82db 0x11aa0c6c28711c5 0x7fc4bd41cd915e) (w 0x7e600a817c83bf 0x1c2a11ac14d1ab1 0x16e2124c69109c6 0xfbc2ab4251879e)) (q (w 0x27f4513431596ae 0x277a18eca3f139a 0x31cc22341db83b6 0x13ec4b783bf0782) (w 0x224c0838c18864b 0xc9219bc4fb0ac6 0x111a192c7e108ba 0xcdc3f64347904e))) (q (q (w 0x4ac2af832500e2 0xd1a192c4fb0ac6 0x190c27d83bf0782 0x4ac2af83250b4e) (w 0x27a2192c4fb0ac6 0xd1c22087df0406 0x1c401b87bb0eb6 0x13ec32183bf0782)) (q (w 0xd4e4be87ea866f 0x110460c87bd0eba 0x4ac08e8325066e 0x4b408382bd0abe) (w 0x190c27d86650ac6 0x4ac1df83c1068e 0x190c27d855f0ac6 0x1d744138352820f))))))) (q (q (q (q (q (q (w 0xaf408388930f7a 0xc9419b86430cca 0x158c095811d025a 0x1992083c4fb0abe) (w 0xdc3b743258c86 0x1dba1a3c771066f 0xd1e0838347093a 0x58c0ee8d050531)) (q (w 0xd4e18f827d04ee 0x23ca1cbc05104f9 0x9f2200c07b14ba 0x100422380850c1a) (w 0x3ac18780e10232 0x128c44983bf0782 0x148c27d8565020e 0x149459340eb825a))) (q (q (w 0xd1e29383468857 0x1f2a075c0eb0ee1 0x1d6c3d88a25141e 0x1f9452589e70b4e) (w 0xc9c2a187e10fba 0x2002217c07104ba 0x279c1a887610afa 0x1fec4048e111496)) (q (w 0x10bc4d484a70faa 0x10ce4b886e6885f 0x14342b284470802 0x1f5441388010432) (w 0x1f843fd8809094e 0xf042178287067a 0xb84096842b077e 0x34c038866505d2)))) (q (q (q (w 0x3ac32184fb07f6 0x1e3a19ec12d1646 0x12c43c344018962 0x1004143862f0952) (w 0x3ac038812d067a 0x3ae0758071068e 0xb9c0a18e110699 0x10ca19ecad304fe)) (q (w 0x8642868565080a 0x1f543fd88011012 0x2ea44d284a70952 0x198417484d91c22) (w 0xdc28088270cca 0x3ac19e80d30ede 0x291447585ae868f 0x27fc47782870686))) (q (q (w 0x3ac1748a310cba 0xcf4311861f0962 0xd0e310850112de 0x6cc1a7857d0ec1) (w 0x20243ea88011c22 0x15bc43d85c70ff6 0x14044b783430cd2 0x34c3208621006e)) (q (w 0x4b41a3876f067a 0x87c48b827481a7 0x50c708834b1202 0x292c569823305ce) (w 0xe2c249433d84fe 0x290c17480288687 0xd8c2e283e90cd2 0xa1c4d040298872))))) (q (q (q (q (w 0x28f429486ea868f 0x1dc422d849d0e9e 0x34e069876f01d6 0x183a1b1cd830ce9) (w 0x1c43b843e98812 0xd0a202c0d30803 0x16421a1c5290946 0x28c2217c56d1886)) (q (w 0x45456b883b06a6 0x14b4096830f01c2 0xcf4202834701d6 0xcf43b343538dbe) (w 0xb5c09c44338dbe 0x10ee2c98774886f 0x7b40e287770b06 0x164370814f0302))) (q (q (w 0x114452982430e0e 0x11ac1ab861b0c2e 0xfac349813508de 0x10cc3b2876d0786) (w 0xd4c26b85030552 0x34c36f80eb067a 0xa6281802881a7 0x53e251852916d1)) (q (w 0x34c36f833d0051 0x15dc2d88a148053 0x1ddc50e83b3004a 0x165c2d183690eea) (w 0x334c312800f025e 0xe2c1a1814f0722 0xa41e18529085a 0x34c251877d0eca)))) (q (q (q (w 0x3ac36f8405136a 0xa61ff83c2804b 0x41a069c5291785 0xb7454b40eb8a46) (w 0x175433c42a985aa 0x12341cf433d8a2e 0xd4e2da8cd48687 0x32b21b4c1f3167d)) (q (w 0x1b521c5c2d30586 0x29621c8cb931586 0x65410f439f8a56 0x13fc23a44058326) (w 0x2a6a216c3c3148a 0x136c1dd443385b2 0x8ec06d80b2888f 0x1c3de40b388c6))) (q (q (w 0x12ee21282008963 0x130e36d87370b75 0x119a263c5150431 0x13bc54f86550c6a) (w 0x1526508860289ab 0x155e22a85191015 0x15ae03880370fb5 0x161a2b8c53b14f1)) (q (w 0x1212256c37b095a 0x39a2bdc4550972 0x213428e40e7879a 0x15fe29588c48afb) (w 0x15da2c7c2f91055 0x19044fa459d8b8a 0x2ec0618d948b5b 0x103c63045af844e)))))) (q (q (q (q (q (w 0x3682207c1190816 0xdfc2c345b78176 0x114c235415b82b6 0x23422f0c0bb0b77) (w 0xffc1ce45f38842 0x2fac5b3899c8bff 0x24d423546078b9e 0x18965968d748c1b)) (q (w 0x2be2102c6dd0409 0x16cc40b463d85fa 0xcb449b465d86ae 0x19e62958978865b) (w 0x158a350c12d13a1 0x13e42b146a587b2 0x1ade27a860c8d67 0x18cc17c891317e5))) (q (q (w 0x1b360968bec8d8f 0x1b4e070830f04f9 0x1972221c4431315 0x127423a465d89e2) (w 0x1b7e05a89da8dbb 0x1212373ca07085d 0x152a375c4551ab6 0x2f52377c4210a1e)) (q (w 0x184c24447018a46 0x18ac26983c28e2b 0x172a38cc56d0726 0x2c413f8aa70b26) (w 0x309c1198983028e 0x25942bb47278ada 0x117c15b47298496 0x191c39d473f8d36)))) (q (q (q (w 0x105c4c5876c8e77 0x834601811d0826 0x1384279870b0baa 0x135c00387710ed6) (w 0xb74329420d8ee6 0x27c23a1c6db08ce 0x8cc13f8a1f009a 0x1d2630886548e8f)) (q (w 0x22a23a5c15515a9 0x7fc68a4755859e 0x102420684988eaf 0x1d6e1c989ac8eb3) (w 0x13fc3aec4f90785 0x1d8e27f879c8ec3 0x1b3e61886cf1859 0x1dfe0d481a10675))) (q (q (w 0x2d0a3c0c2f11061 0x16d432c478388be 0xfbc214478585ba 0x3192214c5530a9e) (w 0xb545f747878242 0x1d2626b87488f13 0x11b4235835512a9 0x1e362918c188f17)) (q (w 0x11da3c7c5371489 0x91a22fc45f018a 0x154a0cdc19d0336 0x1952110c4e70442) (w 0x2ac62a479181e2 0xf0c28284748f27 0xc8c5394797948a 0x1e7606c800e8f33))))) (q (q (q (q (w 0x204a3d0caa11691 0x15a62b185690a46 0x181e2c3814b0c0d 0x15a44e987630eb9) (w 0x1d760968569893a 0x1e3a3d1c22d0469 0x3840c6478f8a7a 0x7de0fb860a831b)) (q (w 0x83e1078a311201 0x1ec65ae8c010739 0x126a3dbc1231819 0x80c3c447d581c2) (w 0x1fb61ec85088fbf 0x100c1ff88251035 0x200637a865e8ff7 0xf0a404cac716a9))) (q (q (w 0x9cc24d480d8a7a 0x2a1c0b042738c52 0x2312409c45b171a 0x20b62f388178a76) (w 0x4ec1ac801b08d9 0x20ee1ab8948906b 0x105433983f50755 0xe41c443f58a2e)) (q (w 0x152a1c4c3ab0762 0x9e241ec517082a 0x2f1211dc23b01b6 0xf0a422cbd9116a) (w 0x1bd41af484989fe 0x21363238b6c9097 0x2312427c36f15c1 0x19043418c3d03c2)))) (q (q (q (w 0x2e5c4228b3290a7 0x2f9242ac45b0942 0x173c1b1486181be 0x21a60f085f686c7) (w 0xae01583e106e1 0x1964308880906a5 0x89c49380b70caa 0xfb418a435385b6)) (q (w 0xab40d781d4862b 0x115422b88c8835f 0x244430a843283ab 0x1d9425d8776855b) (w 0xdcc6c08af287c3 0x38424a84990c52 0x7860f0827c87db 0x17242e2831b0c95))) (q (q (w 0x15da436c3bf056a 0x93c059444f889e 0x21d62c98776849f 0x1672441c46111e9) (w 0x16760a383c306da 0x1a4434b820d1621 0x16c02c88c90efa 0xeac20b84210eca)) (q (w 0xd543bc876d075a 0x32042e2844f013e 0x118c1e1827f04fa 0x1674007823b01b6) (w 0x165c119856d1106 0x16341b985990b2a 0x27e43a83930732 0x8362d886530ef5)))))))) (q (q (q (q (q (q (w 0x1dec1d6c2d50ed5 0xdb43188577041a 0x123c007862b028e 0x9d413e827f01b6) (w 0xe642c682330ada 0xf843a9420d813e 0x172405443e18eda 0xdb42bb444f841a)) (q (w 0x9bc60d448f828e 0xad4325823b0466 0x123c00784630c56 0x1634119856d089e) (w 0x83404f83bf0732 0xbc2e58576841b 0x1c8c0a3898314a2 0x164c119856d0476))) (q (q (w 0xcd43b5423b8b1a 0xeac3b6444f823a 0xaf422785650826 0x9bc24a84b505e2) (w 0x132c2678af304fe 0xd54017862b04b2 0x51c1e1857708c2 0x16542cb82330ada)) (q (w 0x8ec1c9858d06e6 0x15da017c09f041a 0xdc42318719049e 0x8cc2b6802f001e) (w 0x83411d83990b2e 0x13d4328402f813e 0x118431586310ef6 0x83401785b10786)))) (q (q (q (w 0x27c1c982330ada 0xc3c13a402f8ede 0x1dc204fc23304fe 0x8ee3bc820d800e) (w 0xbe3b7802f0b2a 0x2a413e804f11a5 0x93e11981470286 0x11f408b812b0965)) (q (w 0xdbc3938e2f01da 0x79403680d7001e 0xe6c1de83c10816 0x9341258491009e) (w 0x65418f827504fa 0x16542cb82330ada 0xbc04f85890b32 0x234a036c5930b1a))) (q (q (w 0x13c1cd83bd0e4e 0x8cc13a827d049a 0x163401785950b2e 0x1d92036c06d119e) (w 0x1b4178833303fe 0x1b643a8599057a 0x26e207bc0f710e9 0x293423d855d00ea)) (q (w 0x15cc0a1893d0966 0x9644ea87270262 0x226c22683bd07fe 0x33402784890736) (w 0x27c1b985950466 0xbc0368765006e 0x165c2cc85930b1a 0xbc425b833280db))))) (q (q (q (q (w 0x8cc01b806d04fa 0x1de407b802f0b1a 0x15da036c7710b2a 0x1b43b540f7849e) (w 0xf0a036c58d013e 0x213c05884cb07c6 0xdac43680f6813f 0x36c34d827d0e32)) (q (w 0x226c315809f001e 0x1b41cc839308b6 0x8cc2b6858d005e 0x141429f864a805f) (w 0x134c22d836b08f6 0x1cfc24d84d3101a 0x18ac01780db0d36 0x1b62b6823308b6))) (q (q (w 0x96432d83e30b95 0x27e42781470162 0x9f4206867b10d1 0x38c0b7849b0b22) (w 0x27e063809e81b7 0x27c00780c500d9 0x15b422d862b01b6 0x1b601785930466)) (q (w 0x27e0a182eb04b1 0x65c217816b03c1 0x2ee206dc02f0466 0x15dc52283230bda) (w 0x27c12c864b0376 0x1cfc26980db0286 0x25cc06282330d36 0x1b9c49940f78ada)))) (q (q (q (w 0x9fc559893f05be 0x65a0f0c02f0466 0x3da0f2c2b10dce 0x19244d540f781ae) (w 0x192c1e085f6849f 0xc7c3238b8a863f 0x2c4007816f0b22 0x50c12c81bb0e52)) (q (w 0x8cc2b681910326 0x6ee07b802f0b26 0x192c1df872716fd 0x8cc31580f701b6) (w 0x2dfa18fc5950ada 0x96413e8371828e 0x93c18f82b1056a 0x8cc31580f7005e))) (q (q (w 0x258412c424f8ada 0x162c0b7842f0562 0x3dc01781bb049e 0x6ee2b682330c56) (w 0x29141e1850508f5 0x27c21781970be2 0xbc0dd86430c8a 0x6ee2b682330c56)) (q (w 0x6ec49f81e504a9 0xbc119856d0c56 0xbbc62783c28377 0x9620f2c45d0496) (w 0x281c2f881e506e2 0x15b421780db032e 0x6ec07b802f0466 0x1d94485877683cb)))))) (q (q (q (q (q (w 0x1f1c69887c88497 0x4540a585330496 0x11741de859d04fa 0x96415782bd0b62) (w 0xc4004812b00aa 0x12cc2cc814707ce 0x11f403685950b2e 0x4dc00780b107c6)) (q (w 0x164c0dd80f70466 0x1daa004c36b0ada 0x50c622403183c2 0x17dc18d81368377) (w 0x8cc0b785910497 0x6541de802f0b26 0x15b41b581bb03ca 0x5243bb424f83c2))) (q (q (w 0x164401885cd0eca 0x16c4054800904e2 0x93c00780b11306 0x166411981e103ca) (w 0x6ec07b802f0b26 0x92a004c56d06d6 0x36a018c233032a 0x5bc2c8803101ba)) (q (w 0x164c00480c7001e 0x6ec1de80f7005e 0x21a2004c56d06d6 0x50c53b40318636) (w 0xf0a0a4ce111266 0x4da0cac5ed0e76 0xdc3bd8a3905e2 0x16543bc87710efa)))) (q (q (q (w 0x16440ca85cd00da 0x8cc004802f02de 0xb8c0f2406d8ada 0x1c9c0f082590b8e) (w 0x3c06381470162 0x8cc2b6800900da 0x522004c0f70b2a 0x8cc13f82ed140e)) (q (w 0xbc2b6816f0b22 0x24cc17286e680db 0x2ac0078a5105be 0x9fc0f0806d1b9a) (w 0x192a036c02f0466 0x12d415b84d31932 0x118c4d880b30c56 0x35c00382330ee2))) (q (q (w 0xbc2ca85970ada 0x38411d40ab8012 0x13d419640b18b2a 0x15b412c82bd0ef6) (w 0xc413e40b38466 0x1540a580530b22 0x50c0c1817d001e 0x8cc2b68131028e)) (q (w 0x2c4059802f0b26 0x277443a81ff0156 0x1832018c0090ede 0x2d43bd84f505aa) (w 0x1dac01880090ede 0xc62ca877900da 0x384029c4010edd 0x6ea055c0310012))))) (q (q (q (w 0x36c1e182eb07be 0x126c25a86450a52 0x220c23189b10c56 0xbc00480ab00a6) (w 0x8cc01885970b2a 0x21a413e40b18ada 0x1674007816f0b22 0x2405580531106)) (q (w 0x8cc0188593005e 0x3802059c0b10ada 0x171c05440db8286 0x17c413e88cf0cc6) (w 0x126c31082330b16 0x2ac02980b30a52 0x3de01780090062 0x15d40c0875f1469))) (q (q (w 0x1f421a8096826f 0x25c09b8764812f 0x96410e80270046 0x3c33181470b8e) (w 0x52c0b5816f119e 0x126c31080f70b22 0x1b405580530a52 0x164c2cc802f0012)) (w 0x15b411980310b2e 0x13c0b30162 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(4,127007888695477),(12,855785096552431751),(16,62871669684270893737582734),(18,139103321989303),(19,1144041314046107829),(20,119860794851527),(21,116561655931021),(22,4685891865225860669488),(23,127006949171381),(24,138553968746677),(27,139102516093015),(37,1035941177416278159),(41,16980295892),(47,31133049948873632766033936),(48,9408924967160811790390),(49,8892199942722309013664),(51,65289853509024612403519621),(52,1080995317645107374),(55,1080987069898621072),(56,16979255381),(59,7121298999747529670705),(64,77077876437505318000713878),(65,109408789782566),(66,113260906021007),(67,9408852905719624179910),(69,1148555356684542047),(70,58035486826500206619902100),(71,569514685130579030131716055190),(72,572024230469156911),(79,1139510223473844372),(81,1819489987813892140),(82,1013431976379195590),(84,12819292332),(85,127005875413143),(87,8191336257911895883918),(88,127005875413139),(89,1144041312771039413),(100,98966181159044),(105,8302007728900203085969),(109,1139534963693494445),(114,980486898678163469707078221865),(115,51132458672198),(116,508960088569323561),(117,1139534415481471191),(121,508963388110798895),(122,418881500093194260),(127,4685981958108659130390),(129,16643711061),(130,1148557009375469774),(131,1139534415682822360),(132,139100301344855),(146,14905478154053365456928),(147,571987392802971689),(158,534855083523314634201018392686),(164,869299743725363374),(167,1013428127551529120),(173,495452588758982663),(174,8117549295912521187534),(175,51682885427219),(176,139103053717710),(182,968378385838825650),(187,999917328065019987),(198,1121514517668749490),(199,4648863265240792809516),(205,29140346839060),(207,68726725247027),(210,572019282331172911),(213,4058747614811174461495),(214,4169401049959085973511),(215,12819341489),(217,76472675527316921807798417),(218,75260318252965477457862697),(220,4649079440771954163756),(221,1017926228882399405),(228,30239925592079),(230,414377898989232148),(234,2292127711867563191954186176897030),(236,9408839382824771846304),(237,869295894897680544),(239,508960088569380905),(241,1040455223679312073),(245,436899746759024661),(250,12953329760),(251,508966136889843753),(252,216195324652363781),(256,614090801233340453610114588689),(258,19344953156848290564997136),(259,1315111018065862660),(261,1062973771168907397),(262,14362288213),(263,139104395731121),(268,4685981958111276752969),(269,571992889958408224),(272,563003285440143392),(273,572019280922140745),(280,77077211818719932001542166),(282,17531453724441157293981700),(284,391843407506776071),(292,37782363308677425270931460),(296,1639371844329447468),(303,1148557008704381150),(305,508942495712141344),(313,8191322751510859112615),(328,101712879157288),(329,864792845495894069),(336,106115288703030),(337,62128917159968),(338,1148539962314195094),(339,51130847756321),(340,567522276753776686),(342,4612194960922965811241),(347,124258908332187),(348,563017031214342189),(349,11342110805),(351,14905541230836763238432),(386,103366375415977),(387,666600918867165236),(388,12953575596),(389,869298093719552049),(393,119305065365576),(394,56630687965263),(397,140200551833772),(398,8892344059559383834784),(402,139102986657980),(408,2576145820408806596963043438116868),(411,139096341798996),(414,572019281593229374),(417,8486479664990051819654),(419,1121520016703365303),(425,37783101291039162913693736),(429,490925348289396781),(433,572019281995743270),(435,69826371084375),(436,562985690569449504),(446,33854018585804027250196524),(449,31133160660864922755940356),(451,508963389318815791),(452,98531217821736868141146180),(453,314474552415622775944287592494),(454,65289669037080275546341511),(455,959367338091946117),(456,14610384306913283522592),(459,7342659925882862485639),(463,1148557008301646014),(465,391858252457369607),(470,12885925949),(475,7423676388582859890083266424193084),(476,69825095983126),(477,224306412503116),(488,1139516820744904864),(490,274748717414916102),(491,1139531116745236676),(496,1117024662406365328),(500,8892393607403165769904),(502,67103352950430147493609575),(506,4686022487208381456452),(507,38387453479846891496267846),(509,1139548159443738805),(510,972895730300788883),(512,16980295765),(514,1080966726785761424),(515,222105711386670),(519,77077212323189069018562710),(529,35737148137504),(532,831929559901807477600748306448),(533,9408965501208470495415),(534,8302016736649616703694),(537,562979093835259945),(539,10773173287763390537732),(541,1974374),(543,140204712779969),(545,8302025743298309914769),(547,15053106167432971141196),(548,1837521980522930254),(549,119860794826897),(556,14942268070955837972498),(559,990910679572979859),(563,37783101318059662709833774),(569,584376011005927966967250436260),(587,972895731106570390),(597,140196054564916),(598,9408695218151759618086),(599,1121519467081941204),(600,963875881494421568),(603,16911966269),(605,74962256009929254121054225),(606,1646704),(607,52232909922324),(608,563000534983155748),(609,4575283464424686731308),(610,1121520016703504534),(611,4685981958111478079561),(612,77078356061862833830920380),(616,549710667369995835210221011076),(618,37783101318063511000547374),(620,139104127500494),(622,34155475169369098644021280),(630,53332421566496),(655,2361467000100808409132),(656,4649007398023202455628),(676,279807093676060184251115978796),(678,1035923583082487951),(683,572013783632502857),(692,1085491219684565152),(693,1139533859148005463),(695,1139547610023633084),(696,140202699579596),(698,109960826789897),(701,51133398310982),(702,3542202753600629358668),(703,1148557009174143191),(711,572017630178107414),(718,9335070434673412186245),(719,51130982113313),(726,140204713058492),(727,25995041347460474903633926),(731,1787975784867209222),(733,50583239294995),(750,81922005590101),(752,50583239565331),(754,1139532216055480524),(761,563012082338439200),(767,1035942826683719814),(771,3732416491514292774937048946237510),(774,563000536660934676),(786,38386973868998526354579500),(787,941314451909910569),(798,69826370822199),(799,9335137989766662234132),(811,160950945671151469604966121478),(814,563012081533165641),(815,11953868506118054551622),(823,140204511576257),(828,1148541614467752086),(836,2804229396311381688324),(837,213856219611140),(838,216055242866692),(839,243207025469734916),(840,218254266122244),(841,414377898519330836),(842,213858904293420),(843,222652312633348),(844,224851335888900),(846,62129655373872),(847,32989040254995),(848,1013428677844271297),(849,563009333223759925),(850,8302034751047857709216),(851,240189082819691435953056456774),(853,3252503),(854,1319616817119240233),(855,3350807),(856,1148557008704381135),(857,8302034752697594978464),(858,1148557009375207613),(859,68725181480980),(861,563009331411722260),(862,3252517),(863,1384550),(865,3350821),(866,572007736318550042),(867,4686036006802416959543),(868,1130534363857469606),(869,1974344),(870,1148541614803255489),(871,18112820773423618009964136053772451846),(872,631424986754742959875395158166),(873,968380035039117478),(874,217707194990636),(875,213861052039244),(876,222105241501740),(877,224854020571180),(878,8302025743299115630788),(879,972894630654484501),(880,222105442885678),(881,34155733477830425617817632),(882,216060075294796),(885,563009333156831302),(887,4169401060405856100425),(888,1085491220154384529),(890,3252549),(891,3318085),(893,9297978736457221152821),(895,3252551),(896,8302021240249378291847),(897,3318087),(899,222657145061452),(900,26643054691),(901,217709342736460),(902,27381252195),(903,1139548159443640494),(904,27112816739),(905,33853465129440271045066768),(906,67625804152854),(907,3318097),(909,314454301432251563378183651334),(910,4612109407376003186714),(911,554003234219024457),(912,3318111),(914,27203967239142594794635270),(917,37782363340203724858834988),(918,65289853454939626171441202),(919,18135842856281024290144260),(921,4648867771589668995111),(926,18135842856281025699545094),(929,1012672735568818532255474860078),(930,9408668240540568223894),(931,1148524020133961863),(932,121504424288316),(933,4169428067157797052452),(934,4132561606655657492524),(935,1139534415213011077),(936,824258248953725061),(938,562985691240636452),(939,4612194960923569856553),(940,1076479072627450006),(941,8523409190731657134287),(942,1085491219684565185),(944,123709890928846),(945,8892344072205713907872),(959,59927746158624),(960,105007051874326),(961,972894630655205523),(962,68727060791341),(963,68725986893841),(964,68723839205393),(965,9335137915541976948756),(966,1013430327178879126),(967,122609976647877),(968,563017029804892187),(969,968391031363133587),(970,106115221299261),(971,9335034404777351594190),(972,140204712845495),(973,824256600089084054),(974,118207634522244),(975,140204713058511),(976,1040453574210543748),(977,16624611785777595736539140),(979,1148550411231920273),(984,631418941461512557183219908808),(987,103910358917182),(999,76472860107361944447033504),(1002,999917328870719671),(1007,68727060570129),(1014,1135030266232520913),(1018,1116981226327769152),(1021,9408839395470833492175),(1024,14647093140879649087558),(1025,1085491219885859022),(1028,463924641380319239),(1029,463922444504809545),(1031,855785096552554646),(1032,69827377741886),(1033,9408979007059282010313),(1034,67626139820100),(1035,1148557009174061263),(1036,69825297276990),(1037,9408812373322977894598),(1038,463909248217432086),(1039,463922444504735766),(1040,2576009637332894140240437096529924),(1041,572024230469492798),(1042,140203706269907),(1043,139105000104156),(1044,140204712886463),(1045,572017629976780822),(1046,1148557009375387855),(1047,1139547610023633044),(1048,34088551882774),(1049,140204713017564),(1050,88254721147695765486141477),(1051,1013428127551529110),(1052,968391031363379333),(1053,436895898602676297),(1054,572010485164662857),(1055,4169450593402942365729),(1056,1130507972356915350),(1057,140204712886460),(1058,9187478466036428349572),(1059,140204713058524),(1060,1013431426824708302),(1061,1787975236655292420),(1062,9408920467961177399502),(1063,990910129816895621),(1064,9334921797192467095585),(1065,140204712902876),(1066,1121518367771648213),(1067,17114325164),(1068,1148519072331612310),(1069,1646712),(1070,983112),(1071,101709120978984),(1072,999917328870793351),(1073,1148541612990840974),(1074,101716972797992),(1075,1139528917520589001),(1077,2039910),(1079,105007051849766),(1080,8818399452329718177942),(1081,387322213545590788),(1083,30240126828564),(1084,626473224678613065226743316512),(1085,139104395952316),(1086,139104060145843),(1087,3320765255823988736044),(1088,8892393615649570152624),(1089,1139534965237276850),(1090,136903627808952),(1091,9334921797192333394068),(1092,1139543211641512124),(1093,972895731106521223),(1095,32989308690452),(1097,1139534415481462938),(1098,9335065933273479381197),(1099,68727664771125),(1100,68727664812085),(1101,117110136283270),(1102,972894631594893460),(1103,508942496181854240),(1104,69827377725500),(1105,508967235126427693),(1106,571992890495336480),(1107,571992890495352870),(1108,32989040255012),(1110,563000534983155732),(1112,572010484829143110),(1113,508960090515644448),(1115,201766424133708),(1116,33854018585810625662386222),(1117,68723839205408),(1118,1080932636555747369),(1119,572010483352526896),(1121,34088551882790),(1122,140204713033950),(1123,968379483134885942),(1125,2140029502323630850052),(1126,3320792278522472734724),(1127,139100905971886),(1128,68725986951200),(1129,100615448477828),(1130,869295895300423853),(1131,1080995317645164711),(1132,139103322218702),(1133,828762948898046100),(1134,68727664771137),(1135,68723839320112),(1136,88517196349520),(1138,1013431976714764481),(1139,7121298997547969544253),(1140,3320765255824928448516),(1142,69827377856604),(1144,508960090515800137),(1147,139101174489277),(1148,53332018872373),(1149,1080932634408239145),(1151,508942496047636512),(1153,508960090381426720),(1154,122601385541654),(1155,4612194960922965778464),(1156,140204578291884),(1157,508942494772543496),(1158,508960089106333704),(1159,30240126844950),(1160,563017031214440493),(1164,1148557008704118973),(1165,38085258954455229361668140),(1166,563017029805252677),(1167,4132561614353581309996),(1168,8892344075504718643407),(1169,846777897297813668),(1170,4685981958111276490793),(1171,32989040254996),(1172,562985691240636436),(1173,563003285440167968),(1174,508960089106333764),(1175,495452588020785190),(1176,563009333223923732),(1177,106115557138606),(1178,68725651431484),(1180,1121499673590669445),(1181,53332018855968),(1183,828761849185280148),(1184,1013430327178879174),(1185,1139548159443697837),(1186,1121500773102297238),(1187,46733271162933),(1189,7969930299079227113481),(1190,53332622876704),(1192,122606351818844),(1196,55617339985305522233745444),(1197,314473646016437503046470606892),(1198,1148541613930717359),(1199,972894631594008597),(1201,47833453846550),(1203,1148555358832615535),(1204,68723168157716),(1205,69827377766453),(1206,55617339886178502481190932),(1207,1013430876733325513),(1210,1974392),(1211,68725181440053),(1212,1013431976379195542),(1213,53330676514864),(1215,1017933376647291026),(1216,1076482913400971337),(1218,138551351550127),(1219,1013431975908450337),(1222,68010194893611054185111712),(1223,77076031227103613777657878),(1225,972895731307806868),(1226,68727664713788),(1227,68725315903508),(1228,68725315903541),(1229,60480052420678),(1230,495452589698629654),(1231,106115221594257),(1232,136904298913976),(1233,68725181661204),(1234,1013430876934627488),(1236,136904298897592),(1241,118209782145156),(1243,51131653275669),(1245,623989790068521253647528100044),(1246,38387490413869084560539692),(1247,56630419439654),(1248,69521019982603231002017926),(1249,495452588557656105),(1250,4685981958109665878057),(1251,67627347927110),(1252,9335065929974206242976),(1253,69827377872990),(1254,1085473625686343840),(1255,8892344075504450134176),(1256,1013428677844271264),(1257,8892344072205848141984),(1259,1071983720074371111),(1260,571985728915503451014106456151),(1262,1892392),(1265,106115490054289),(1266,1139531664957284521),(1267,9335137974922451017888),(1269,1783487578738401321),(1270,67103316034402006336290854),(1271,140202699505868),(1272,9408708773487305965734),(1274,139105000104124),(1275,572025879736934494),(1276,1022420481855627428),(1277,360328106927792145),(1280,1085473625350774944),(1281,463918595878494230),(1282,495452589698654246),(1283,1076461478293684399),(1284,15089765437608407670790),(1285,828762948898250902),(1286,4685936901221664596009),(1288,34156250045217882449068076),(1289,55617339886213690410459230),(1290,572019282331623472),(1291,1148555358832672879),(1293,103912372674645),(1294,131951059410985),(1295,1148524020133961878),(1296,8302034753246746378385),(1297,9408978992213794414773),(1299,1013416031379914924),(1300,14228299911),(1301,1121500773102297223),(1302,131954818285649),(1303,1139534415213011092),(1304,139101174472878),(1305,32988905766931),(1307,1139531666702401749),(1308,69827377872958),(1309,1148550411030347948),(1310,9335065931074456166606),(1312,138004548583588),(1314,119861063303365),(1315,1148541614467588280),(1319,103908211294240),(1320,846777897163571333),(1322,508960089106317320),(1323,31131979875570177766735876),(1324,140204712902846),(1325,131399223705648),(1326,106115355779217),(1327,69825498669118),(1330,1130522268155822230),(1331,4575283472122610548780),(1332,47832917008403),(1333,968380035106267314),(1334,118210453495989),(1335,53332421550148),(1336,69825498669088),(1337,140204712845502),(1338,106115690905654),(1340,1148540514956067020),(1342,140204712902849),(1343,140204712845505),(1344,1148557009375387829),(1345,463924642386993193),(1346,140204712763580),(1347,9408812373322977894601),(1351,869299193969549462),(1352,508960090381459488),(1353,572019282331623504),(1354,4648867771589467684908),(1355,4648867771589669011500),(1356,869298093987987519),(1358,68725651243067),(1359,8389361723),(1361,69827176046639),(1362,328789163828887559),(1364,869298093988085920),(1365,33852284393686771224117264),(1366,136903760986196),(1367,56628540219439),(1368,1040453574143418569),(1370,999917329072070806),(1371,140204712902839),(1372,9408924967160811806901),(1373,463909248687333417),(1374,30239858483222),(1375,247725470584791078),(1376,68725651152941),(1377,68725651284027),(1378,1004420927289540672),(1380,9408974517205159870566),(1382,463924644064911433),(1383,342312608973602825),(1384,8389304373),(1388,1139543209829441713),(1391,1148550411634589886),(1392,990910129817288852),(1393,14905541203348301398060),(1395,572025876515348512),(1396,22542538678277),(1397,990910129816895557),(1399,7969930299079091871753),(1400,999917878962077719),(1401,968378385771675814),(1402,972895727079120967),(1403,972895723387936791),(1407,123314603001751481291939888),(1410,68725651497020),(1411,140204712927413),(1412,1139534415078588589),(1414,999917329072046230),(1415,314465183056012789434441646124),(1417,1148550411030372524),(1419,1085473625820594321),(1420,571989591960469526),(1421,67103352950408152362049574),(1422,999917878961037335),(1423,138553499295951),(1424,139104395690171),(1425,1139534415481471136),(1426,9335178533707510620334),(1427,1148555358832697527),(1428,68725987065921),(1429,68727664812097),(1430,1824027674583752780),(1431,1783495277937418316),(1432,1764713253186938012756388855562244),(1433,1121517267924459668),(1434,1148536114828992693),(1435,1130504673687797908),(1436,999917328870326343),(1437,999917328869679127),(1438,981902929958609095),(1440,122602056712224),(1442,1080995317645164735),(1443,9408979020254428250318),(1445,1148557009375371469),(1447,436892599463739424),(1448,33853944681730844303654916),(1449,463906499438460975),(1452,7674638256168252850309),(1453,1463705617251622956),(1455,631416522428858306711823810598),(1456,563017030878896181),(1457,1076486768202145926),(1458,53332622876737),(1461,1013428677307343008),(1462,9408965509455546138830),(1463,124255820685381),(1464,569517707998579934010404946054),(1465,508963389319012425),(1466,572019281996005438),(1472,12282159236),(1473,959367887847833733),(1474,972895731307823254),(1475,1819489987276906528),(1476,69520245219352135872135336),(1478,120960709206217),(1479,9408839377876499710124),(1480,1139540463198052540),(1481,563000535318634528),(1482,8892344075504382976160),(1483,990910679573217413),(1484,463901001544704022),(1485,69827377725505),(1488,136903694753975),(1489,8892344075504718635209),(1490,53331481927712),(1493,1148548761964372158),(1494,1148550411231813822),(1495,35737685082132),(1496,46733606690866),(1497,46733606707253),(1498,1121520016569147575),(1499,140203706294462),(1502,75264487721593073138794560),(1503,2140029502325107499012),(1504,9408839333338694475817),(1507,139102986543292),(1508,139103322087612),(1509,972894631594926228),(1510,131398552535110),(1511,4686035998007800373303),(1512,4686022496006085025847),(1513,1148541614534819985),(1514,999917878962176135),(1515,999917878962151559),(1516,1121518367436087431),(1517,1040453574143393927),(1518,119859250946183),(1519,4686036006804967137335),(1520,12080816263),(1521,35737819324436),(1523,139105066508434),(1524,1130525566757953671),(1525,572025879736934462),(1528,8892402629995650343087),(1529,571992890830938160),(1533,571992890495352854),(1535,508967235931873297),(1537,508967236401635369),(1538,8301967182756507205777),(1539,121502545084448),(1540,1787976332609732614),(1542,103908211408928),(1544,53330676531260),(1545,569519521424225367597751271558),(1547,120411020517526),(1552,9664471073),(1553,828762948898160788),(1554,1148557008704340161),(1556,2089249138005804045390101610545156),(1557,455617248347583299525170954260),(1559,38386715538020300621275180),(1561,4612235519709502054470),(1562,563003285440069692),(1563,119859586490514),(1564,123709689569481),(1566,1139548159443722414),(1567,2535603286540910613948541442342918),(1572,563000534513369133),(1573,131957436235919),(1575,1139534964834541732),(1576,4686036006804967399511),(1578,118211795820692),(1579,1148557009375518910),(1580,490936345016475718),(1583,1130525566690705558),(1584,77077802650529023699435670),(1585,1004372544080191591),(1588,76472675527315820416999487),(1589,508960089911697440),(1590,1892424),(1591,140202632265851),(1592,972894631594336349),(1594,563012080190726176),(1599,544757998046121431976292982854),(1602,54432000286740),(1603,4649011904371877331020),(1605,47832447107091),(1606,563017029335531597),(1610,1747425245675167748),(1611,563003286044188752),(1612,9408852905719624155286),(1614,62127776063527),(1615,1139534415213011140),(1616,140204511600833),(1617,37480869867659605177909324),(1618,10256777048639016419346),(1619,999917878961578119),(1620,8302034716959037333646),(1622,38386900045993434027507756),(1623,123709689569425),(1625,1022438075987951764),(1627,119311306784854),(1629,463924642588180487),(1630,2656412220204165152772),(1632,17531416839961858464342022),(1633,508967237542551600),(1635,140204712665269),(1638,495452587550908438),(1643,572024230469533775),(1648,563000536660934709),(1650,9408965508355497320620),(1653,563003285440184340),(1654,178674532204588),(1657,459421593857802316),(1658,463904850171043881),(1659,463901001410486280),(1662,463901001746030614),(1663,495452589698654259),(1664,463918595744276548),(1665,508967237542346769),(1667,954875284611965077),(1668,1787996129121157170),(1669,4685914399718014181426),(1673,4685936913316963606569),(1676,4685936903971114770473),(1677,179771359150084),(1679,3800452665382795665449),(1680,161082346160172),(1681,68726725238869),(1682,140204511600823),(1684,1004372540053184550),(1686,1035941177416278183),(1688,69827377856572),(1689,67103352950408151153942548),(1690,38387564200843729929953321),(1691,4058747614811375722537),(1692,495452590168531017),(1694,623989487689483388551901577412),(1695,508942496182009897),(1696,8302034750498370273430),(1699,563003286044237904),(1700,68723436593188),(1701,572024229798355023),(1702,68725584339012),(1705,69826370871355),(1706,549493036112338963),(1707,283753167957860360),(1709,68726725271643),(1710,68726724976693),(1712,855784546662424726),(1713,27203708975711765798461486),(1714,508967236401504301),(1715,62129789599789),(1717,436895898468458528),(1718,563017031214809165),(1719,52232104517700),(1720,1013431976379195575),(1721,990910679573217301),(1722,1819524072808636460),(1723,572019281995808830),(1724,4685972948712528855103),(1725,119989097577945141587787799),(1729,67627347927078),(1730,572019281996005414),(1732,222852783929048802568687697964),(1733,508950742586228783),(1734,2287643992259836583973),(1735,56630687752199),(1736,56631426015279),(1737,19647332235249081842548777),(1739,563017030140862524),(1740,414377899861377029),(1741,508950742452011053),(1742,53332018733109),(1743,88253614212431009995194372),(1746,62128782958640),(1748,140204712927415),(1749,37936372719621),(1750,35738289045525),(1754,69521425837986203972141206),(1756,572025878461669447),(1762,68725584339004),(1769,1148557008100139191),(1772,58035117810536893215408182),(1773,508966136890007593),(1778,572024230267854903),(1781,490917101146767368),(1784,10773132748769539981316),(1787,508966136890007569),(1794,391853304319385607),(1796,29140078370836),(1798,1639378441399410732),(1800,106115691372716),(1804,26391030702085),(1812,243207025671061508),(1816,382836208453361669),(1818,563000536124137532),(1822,69277554573364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16440b585070e1d 0x9c25a8a650eb2 0x14c44180b3077a 0x165401780090156) (w 0x15b411980310b2e 0x164433e827c804f 0x14ec2ce800f02de 0x2405580531106)) (q (w 0x15b41198031005e 0x27a036c0270162 0x1ac418d859d0196 0x1b424c84b5073e) (w 0x14c44180b1004e 0xbc00480310156 0x15b411985970b2a 0xfe425c88b88013))) (q (q (w 0x19dc33a81c50bfa 0x18cc5b083d30666 0x1e22013c2cf1142 0xf2c43f402f83fa) (w 0xcec19a86590386 0x34a018cb931586 0x75c057406d825e 0x229a04bc405043e)) (q (w 0xf4c45b40ab8c2a 0x18cc4508653076e 0xfe431986550972 0xe8a057ca391022) (w 0x2f3434340b18c36 0x194a059c6310c22 0x32e16983330342 0x39c47683cb18b1)))) (q (q (q (w 0x3de0e789ca81a7 0x13c1a141379022 0x65614689a082d7 0x30120e1c52d1ae1) (w 0x191c21541d78256 0x796230870083c3 0x1fea10ec12b0885 0xc340a4421f8a76)) (q (w 0x8ee27e8a368293 0x12ea125c541081d 0x1c43bd424f82e6 0xabe679861c84e3) (w 0xb6469881a71151 0xeec3198742856b 0x18d425c865485bf 0xbb620d8d6a85d7))) (q (q (w 0xbbe13f8e1104e9 0x2e005800d00d5 0xdf2006cabf02f9 0x26f40e785fb07e2) (w 0xc3640889cb0a96 0xa7e14f829d04d1 0xc6e2de8a4113e9 0x274218fc52b17a9)) (q (w 0x15f2196c52d0d4a 0x10e41ce4343897e 0xef42af8be90926 0xfcc6dc436b8c42) (w 0xe6607d88a086e3 0xfbc4e5439b81f2 0x73c2c343a387e2 0x149c35943b7838e))))) (q (q (q (q (w 0xf8e10f856687bf 0xf9e2b183d90acd 0x24221f8c1fd1149 0x2ac33a44058bde) (w 0x10360aa881c8157 0x103e22e84f912dd 0x10ae32385390d05 0x1d9a217c1350d31)) (q (w 0xf5443b40098012 0x114c39244399152 0x110e237846b08a2 0x1f8a227c23304f1) (w 0x164c3fe445d89d2 0x30bc3578ca488c3 0x186c22884530776 0x153c07888a088f7))) (q (q (w 0x3c628a84db0d8a 0x182223ec515026d 0x160a045c54b0116 0x9a2247c5d302a2) (w 0x281c5c4449192c6 0x12ee09188d08967 0x1a1a265c4150aa1 0x348a267c5f51212)) (q (w 0x134e39b83bb0b72 0x202282c77f1a61 0xac0de408181c2 0x38429f8ab48a4f) (w 0x162618a83ba8ae7 0x13bc16a80310aa5 0x7040e285868063 0x19422c5c3b70672)))) (q (q (q (w 0x1636275854b0796 0x27da2c8c6db09a5 0x2cec2c245998a1a 0x186c226861704d6) (w 0x172e17b86948b3b 0x17be25f801d06b9 0x18ec17e822d0555 0x17c62da81f68557)) (q (w 0x152a2fbc51108cd 0xc2315c4190a26 0x2c7413640318246 0x192e17c81551a32) (w 0x194a32dc4a30d41 0x19ee20e85b3107e 0x81233ec3c11099 0x81630186090342))) (q (q (w 0xaba34dc2d50d8d 0x102c02546a1845a 0x360a6800c8097 0x1fa2205c9330ecd) (w 0xb9c3b346a598ae 0x1abe1e6891c85cf 0x2ae17c81550155 0x1ac61728213069d)) (q (w 0x8e2359c6470d05 0xac40cb40b18162 0x1b1611787a28563 0x11ba363c5350cf9) (w 0x16843bb46e784a2 0x56455781d08e03 0x72617f81c90bb6 0x2d420e8c2c71539)))))) (q (q (q (q (q (w 0x1b2434343cf879e 0x1c3e1f785528d93 0x1d9a38cc53d0fa9 0x10c1d9427f84fe) (w 0x13c1d9405180a2 0x1c9616d8d308e47 0x1dba220c4410cb5 0x28043b3465b841a)) (q (w 0x10c020827a8e4f 0x1ca62918ba28087 0x1d9a39dcab90ecd 0x2c943b3473f94da) (w 0x34c40d382468e87 0x1634186475f85b2 0xb7416480f111da 0x3c627786331142))) (q (q (w 0xb263f380070fb5 0x1f9a186c023001d 0x147c408456b8ad6 0x1e2627786588eff) (w 0x1dca3d1c4a501d5 0x149435947e3894a 0x1fee16a88fe8d67 0x1daa406cb2d057d)) (q (w 0xb6c3c4483f850e 0x116c25084748f13 0x21363198b2a88eb 0x2282434c53f0f41) (w 0xb3c17c8927136e 0x99c01d85ae90db 0x246a2d7c22704d2 0x9b243ac2f905ee)))) (q (q (q (w 0x2eaa441c2690d8a 0x89c6c9488d8bda 0x2296568877a9123 0x1ef225dc4210975) (w 0x18e42be47bd85aa 0x205e2f688169157 0x67a457c50f1a8d 0x22d613488830b6a)) (q (w 0x309245bc5d508cd 0x4b419648b982c2 0x23061ab8c2e865b 0xd6e16c835b0ca5) (w 0x19fc1de84031375 0x1d9a201c67d16da 0x36424a428f851e 0xbcc2e5446388c6))) (q (q (w 0xa3614687668b97 0x19f2464c2910c5d 0x1822292c5950a4a 0x16cc32f48e39546) (w 0x23be3c7885491d7 0x23ce0b08a4508e9 0x231247acb730885 0x14ee29d881b0812)) (q (w 0x362a40dc36f1325 0x29443b348fd957a 0x244e31084789203 0x24561a88ad90699) (w 0x152a432c8650ecd 0x158248bc3a30a2e 0x158620784a71872 0x35b428d82ff05bd))))) (q (q (q (q (w 0xd9c4e58a390c7a 0x2d6403543678c66 0x14146ba406b8136 0x225621e88948a0b) (w 0x24762f48bf10d01 0x1d9a499c2cf1159 0x14d43d84937928a 0x8dc3b347b18782)) (q (w 0xd6e30d835a846f 0x24e08b81af0125 0x238a0d7c9390ecd 0x2f1c1e148e38bae) (w 0x24f60d38a149273 0x2516357841d0761 0x75415780a70911 0xe9c1d48691076e))) (q (q (w 0x24447180e51ada 0x16411186330bae 0x13dc16f41d580b6 0x88c0ea846711da) (w 0x1a5c0538d0883ab 0xe9c2f886d90daa 0x121410c8137090e 0x18cc0ea84550a32)) (q (w 0x1d9a09bc05b00b2 0x95c3b341d584a6 0x94e40787668433 0x1d9a12ac2550ecd) (w 0xb943b342578506 0x96612c87668507 0x1d9a12dc25b0ecd 0x9343b340c5818a)))) (q (q (q (w 0x31e0638766849b 0x1d9a145c28b0ecd 0xa043b3413f827e 0x8ce11987668503) (w 0x1d9a171c2e30ecd 0x50c3b341418282 0x51e0a387668287 0xa5214cc23d0531)) (q (w 0x248c3b34295847a 0x203e46d876685cb 0x1d9a46dca1f0ecd 0x233c3b34923927e) (w 0x24fe5118766919f 0x1d9a4a4ca0b0ecd 0x221c3b3494f93f2 0x254e5478766910f))) (q (q (w 0x1d9a4aaca810ecd 0x28ac3b34957933e 0x258e59a876692c3 0x1d9a1fdc3fb0ecd) (w 0x308c3b348399072 0x226e44d876692cb 0x1d9a1c7c38f0ecd 0x35843b3496f998e)) (q (w 0x25ce6ec876692e3 0x1d9a150c2a10ecd 0x2343b3406180c2 0xc161828766811b) (w 0x1d9a1e8c3d10ecd 0x27943b3497d960e 0x11ce23987669307 0x1d9a084c23d0211))))))) (q (q (q (q (q (q (w 0x8f4064431d863a 0x117e22f87668193 0x1d9a0cac1950ecd 0x1d1c3b347838f06) (w 0x5260a487668e8f 0x1d9a0ddc1bb0ecd 0x8f45f0409f813e 0x26265c18766847b)) (q (w 0x1d9a06dc0db0ecd 0x113c3b342ef85de 0x262e59b8766889f 0x1d9a3a8c7510ecd) (w 0x23543b346b18d62 0x6dc11b82588ecf 0xcfc1848c370132 0x2660eb807d1952))) (q (q (w 0x15f20dbc2bd128d 0x18cc33a881107f2 0x17e4316824e83af 0x6044eb83ae91ab) (w 0x267e09982469323 0x269e3f589030f99 0x356c14e8aa31ac5 0x28e46988cd70c0a)) (q (w 0x26ae3198d6d1396 0x2e5461c81e30cf9 0x5720f1c52b0ace 0x1a5a0aec49d08b6) (w 0x81a33ec235154a 0x2a1a103c5b51a42 0x35d24d6c45b093e 0x48c3838c110846)))) (q (q (q (w 0x26c616d88ac935f 0x13e41e18793106d 0xc323c9cb8d09fe 0xd9444e83b3194e) (w 0x30e459e852908b6 0x13fc27c84a30786 0x225a186c793171a 0x14d433f44ff8c66)) (q (w 0x68469845358c8e 0x68609982d902fa 0xf743118d0704b1 0x21ec4fa85a30636) (w 0x943b4479385ce 0xf0a44ec773112f 0x128c0a789c9020e 0x1dac44e877a820f))) (q (q (w 0x29120a7c2fb05fe 0x127464f84970f1a 0x14ac1f1478d88b6 0x22760998dea87c7) (w 0x27324dac3d30b71 0x33f247bc91511ee 0x173c6014915819a 0x79c66149b78842)) (q (w 0x72c0e788c29373 0x312431b8bbe8397 0x72c30449bb8caa 0x8bc06a49c983da) (w 0x2aec453826d007a 0x1b541be86ab02aa 0x26d46ae437d85f2 0x4b418e49b58316))))) (q (q (q (q (w 0x26c627789b0863b 0x4d430c848f0e5d 0x273612382430266 0xe32079c1ed01e5) (w 0x13c1cb438d8862 0x10ae21583c2872f 0x23fa032c0650719 0x9fc13d438d857a)) (q (w 0x26cc4a944318292 0x20e4062800e93ab 0x17ec4e3483998aa 0x12124ebc6590caa) (w 0x144c2e883811336 0x3c628a80f09337 0x1a62282c5050669 0x3dc52f49db8072))) (q (q (w 0x1cd448f8695165a 0x193c2dc883d0e62 0xfbc59440f78352 0x195431a85530062) (w 0x23ca4efc4ef0063 0x29a432b453b8a76 0x9040d386048caf 0x3302479c2cb03f6)) (q (w 0x6a4199403f807e 0x3da0fdc1fb0c0a 0x139c476858d053a 0x3de31988111b2e) (w 0x2c122c6c4f511b9 0x325a4f0c87f0e56 0xfbc26949e58842 0x27ce20b860293d3)))) (q (q (q (w 0xc9c12e885f04f5 0x27f62298d5493f3 0x12944a081e50739 0x238c64e8d8283cb) (w 0x106c1d549418b9e 0x3040e649ff86ae 0x2ec430d878a9403 0xdac014478b8182)) (q (w 0xdae31084930abe 0x247c3a683f91aa5 0x2a8c0e08d82940f 0xfbc6b28da48383) (w 0x283e4cc82709417 0x7962ca83c103c9 0x20c250cc5db1471 0x369250fc8c30076))) (q (q (w 0x10542dc854b03de 0x1b0c34a86d70e6e 0x20ec35181390d72 0x184c31a86370982) (w 0x24cc06182cf1b2e 0x7bc30a8c4883df 0x7320f7c2cf1b2e 0x30c68d46a3859a)) (q (w 0x29541c484530072 0xd5c41d89ff08de 0x16dc22140398842 0x20ee6ba8c108daf) (w 0xf0a4ffc0b504b1 0x140c27d844307d6 0x14345104a2389ae 0x190c2e286770786)))))) (q (q (q (q (q (w 0x4bc1fd86690c62 0xa424d45c585ce 0x1594310864307b6 0x11ac26b83fb0cd2) (w 0x9b413380cd0c36 0xf6e17380250ed2 0x1ab2083c52d020d 0xf6c5528df105fa)) (q (w 0x943b4815300b2 0x288c63485c48d5b 0x1ddc12787530d5a 0x18a2e2c2e70c5a) (w 0x1e4c59081430612 0x14b423282e70b8a 0x1d4a031c1070eda 0x1ddc12789470f2a))) (q (q (w 0xd64031829511ee 0x1da40fa81070eda 0x18b401285430eca 0x1716281888880c7) (w 0x7d45918b6b0f9d 0x1ab62a18053094e 0x150c35681f5020d 0x1ab60648498820f)) (q (w 0x12a44d283450add 0x1ab23cac5011352 0x12742af847707fe 0x1dc4294874f08b6) (w 0x14043ca8779006e 0xba452e80968d5b 0x23dc1a6835105c2 0x11b21a6c2f103ea)))) (q (q (q (w 0x18e22680c100c6 0x33d43ba83930935 0xd3441880cd00c6 0x14a43b783c10a86) (w 0xa543b286ad00a6 0x1df2031c25d0c5a 0x21fa031c063087e 0x422184e109e6)) (q (w 0xb5c34a86b90272 0x3044a38877058a 0x5cc1f582270392 0x1dbc21f877d00c6) (w 0x1afc083876d0d5a 0x28740c0406380c6 0x16543ba81550b42 0x41c252806d0aea))) (q (q (w 0x14c3bc89a10522 0x18e03186ad064e 0x116c24e80eb0859 0xd36060876e8523) (w 0xdc3b880630521 0x1de42548a3c8523 0xefe1488063077e 0xf7a148c2910ef1)) (q (w 0xa444d484a9068a 0xefc1e186430cca 0xf0a148c50100c6 0x6dc5e4432d865a) (w 0xc921a2c2910ede 0x6dc1a283c309f6 0x18e14880630ede 0x6de03182e71611))))) (q (q (q (q (w 0x6cc04b853109b1 0x2e440db8309069e 0x14041fd864305ce 0x21ec031812d07a2) (w 0x1dbc280806305ce 0x14a43ad836a8367 0xb9c49c41b78c42 0xfec0db8063064b)) (q (w 0xf0a0dbc0eb00c6 0x140c075812d13a6 0x93c3a94345836e 0xf821dfc76d0eee) (w 0x18c0ca812d07a2 0xd141e1806d020e 0x1b60db850301d6 0x18c1e8855d1305))) (q (q (w 0x173420841b780da 0x8403f8196868b 0x149c06d4021877a 0x191452e80210286) (w 0x1fe17386630c3e 0x2c02080ed1951 0x1b62035c09b00d6 0x296c208409b8cfa)) (q (w 0x26403f848d0b62 0x83c3bb809700fa 0x13ec08382f1069e 0x221c0db855b0aaa) (w 0x1194036855d016a 0x3b603182e70366 0x33424683451055 0xcfc04b807d0132)))) (q (q (q (w 0x156c2aa84fb041e 0x10fc3be8199036e 0x1b42ae80b5110e 0x3b4554806305ce) (w 0x18c173806d0aba 0x54c55240978332 0x135c04b84430133 0x6dc3b281b307d6)) (q (w 0x110c0a983da812f 0x15542ae84d700c6 0x6dc3b281b300da 0x1b42ae830a81db) (w 0xc2e0cc806305ce 0x1600280b90885 0xa6c2e38a5d0041 0x5f42ba823500fe))) (q (q (w 0x26434540218306 0x25c010813b0d72 0x1b42ad855d08ca 0xfac0db8765000a) (w 0x6cc083806309ae 0x15404e85748043 0x4c40a3817f00ea 0x99c1128259013e)) (q (w 0x1c340bb861c80eb 0x1dd434c863b0726 0x5540a982350d8a 0x33405a877d00ea) (w 0xd3c17880ed1106 0x140c01081e70616 0x1b42ad85550aba 0x1d9400282e7087e)))))))) (q (q (q (q (q (q (q (w 0x18c26b83eb036e 0x110a002c1b3020e 0x135c0028001017e 0x41c3b681b307d6) (w 0x1628184fb0786 0x141fd86430649 0x10d41df402180c6 0x41c2de812d0aca)) (q (w 0x141738669032a 0x14a40db876500c6 0x10040d940058042 0xa3c4d44005800a) (w 0x1dea010c0530ef2 0x18e3b58777120e 0x1b60b9862d0401 0x35b46a982fb1959))) (q (q (w 0x24442e78beb13ee 0x243ba40758c66 0x1dac3be807500ff 0x266503895a812f) (w 0x27e38587131001 0xe8c2ec851b07ed 0x141408f809e81db 0x15ec27780ed0e0e)) (q (w 0xdec06982d51142 0x1dac23285a30eda 0x1dec00487750eee 0x5de003876e820f) (w 0x1df43bd8097020e 0x25c01b8052812f 0x101c41d409788fe 0x38c0b4879a820f)))) (q (q (q (w 0x1dbc4f2876c82d3 0xc3c46e876a8307 0xf4c48f41958c66 0x65425c83ad1a62) (w 0x204451c80cb0bb2 0x18cc187876b05e2 0x2be16a80ae832b 0xc3c17881950ed6)) (q (w 0x173c013807e832b 0x1dac17881951472 0x26cc4bc407f861e 0x6ce4af8654832b) (w 0x1df20dbc3050ec9 0x32ea03fc07f0646 0x8ac09a89cd14ae 0x90c12386190452))) (q (q (w 0x9bc41284948403 0x96625289a10a56 0x96413787591689 0x9662ca84a51342) (w 0xec41d5801313b5 0x84c484808a84df 0x1d4c50e8d028427 0x139c498428f8eee)) (q (w 0x9e17c80268537 0xad617f82b515c5 0x1d92182c4ef08b9 0xf0428341418282) (w 0x4a41a8430b877a 0x234c49b432594ba 0x10946fb433f92c2 0xeb60a489d48747))))) (q (q (q (q (w 0x1b621d8cc8d0b21 0x2e434b8a9f0f0a 0xf4648b847a877f 0x9521edc4e90f95) (w 0x16a43b242558c46 0x196431584d487c3 0x13dc64343eb89de 0x173c1bd860687ef)) (q (w 0x6ce0d9892687f7 0x2420dec2150379 0xf2c2614401829e 0x10462d98a928797) (w 0x10b605a86b70ef5 0x95c5db82bb0965 0xc8c11980070ef2 0x24044c28b88889b))) (q (q (w 0x32bc5e9445d8466 0xfda246c3df08f7 0x185c22a8935159a 0x129c3b68a03103e) (w 0x11343b7848d0ee6 0x1dc416a811f0ea6 0x19ac08e80cd01c2 0x1dcc6d4877b0eea)) (q (w 0x36d413e43f78246 0x14cc19183f712e2 0x48c3b9811d0466 0x113603d854c87ef) (w 0xfda246c1230ee5 0x25c3b843f78012 0x70c5148922812f 0xfdc1938233012e)))) (q (q (q (w 0x28a2259c0a9091a 0x12cc3bc880f1352 0x37412980dd091a 0x233c0a182e48967) (w 0x94c054807f0ef6 0xc9c04b80e11292 0x16a44e042e587ee 0x13162ca80e1098a)) (q (w 0x226c0b882bb0edd 0x8cc40782791292 0x17743b742798b2a 0x841c787510ef6) (w 0x8c04940218ee2 0x43c085810d00e6 0x11744c280a9011a 0x240401089a900a6))) (q (q (w 0x1dc413c80d7001e 0x8cc08f8753098a 0x12cc246811d064e 0x8617287790b2a) (w 0x38413e844d0231 0x30dc00580948047 0x20dc03581130362 0x2e21a852d00fa)) (q (w 0x8cc011c0090045 0x25c2968281023a 0xfdc01082570ef2 0x47c3a9848d064e) (w 0x13ec00583c280d7 0x369443f400b8a06 0x184c22888190802 0xb04237846b06ae)))))) (q (q (q (q (q (w 0x7fc69f8dad01fa 0x1bc410e87770eda 0x2a418c81990016 0x474326806b05e2) (w 0x1df409182810eca 0x47c3a9852d01c2 0xfdc04b81c30ede 0x95c3bc848d064e)) (q (w 0x1fc011400b8042 0x47c3a9800b0ef6 0x12343bc80970a5a 0xfdc08e83270466) (w 0x2e01082570502 0x862d78a1f0885 0x2f5a011c6b50b59 0x128c0f1406b8a7a))) (q (q (w 0x2362ca8b6c80e7 0x702049c23305dd 0x175c45b4095838a 0x2a61c080ec812f) (w 0x952076c1351661 0x3f631189230562 0x1d92085c2110ec9 0x85c3b2410d8412)) (q (w 0x44e2d28764821f 0x1d9208fc5ab0ec9 0xa143b241b18512 0x71614587648383) (w 0x1d9209fc13f0ec9 0x6143b241e38502 0x58e0b18764830b 0x1d920b3c1670ec9)))) (q (q (q (w 0x61c3b2416582ca 0x5c60b98170830f 0xa62104c173052d 0x5cc14a421182e6) (w 0x5ce0b98292842f 0x1b210ec5f9049d 0x4c44ff406d8bf2 0x9560a48952849f)) (q (w 0x9e616c889d1a61 0x19d2140c53f1619 0x27e2142c5db1b22 0x238c43f428982ce) (w 0x13ac28b85450517 0x116c36e42938c66 0xa5e03c8170852b 0x1a0a14cc5d113e5))) (q (q (w 0x119a158c685080a 0xaee39288a109c6 0x15da172c9bf1405 0xcdc3bd42ef9966) (w 0xaee16d82ba8633 0xcde0b280e304f5 0x116c5c28497011d 0xe0622d853a811f)) (q (w 0x1a1a1c7c8ff0fe5 0x2a0c2e6861910de 0x2e121fbc1551386 0xc444ea440596e2) (w 0x11365cb80c8886b 0x2f6222ec28d0c5d 0x52c58d44b38b32 0x173c509813d0a1a))))) (q (q (q (q (w 0x12640258118827b 0x2dd457a8d76898b 0x13ce694864a89c3 0x4f210cc1410431) (w 0x116c202413d81c2 0x86611b8218880b 0x23fa11bc3c9190d 0x7cc4ac43c9823a)) (q (w 0x259227dc1990266 0x287c32b45058282 0x141e17b82271122 0x21da105c20b001d) (w 0x223a00fc01f003a 0x10bc1dd451b858e 0x10be23385b31a92 0x149e2f8891b0c05))) (q (q (w 0x1c2c000884b1c09 0x2862217c5b3085e 0x164c3f8453b85f6 0x2a1453c454d8fe6) (w 0x15ac48c881714fa 0x156e53f856a8aab 0x126a1f4c3ff07d1 0x58c04943ff9102)) (q (w 0x15aa049c2830816 0x24720b1c7f712aa 0x2a1433088cf07b2 0x1f6a1ecc6410b7e) (w 0x102e423878b09fa 0xf0c5a5878b0fb5 0x58c2b5882d0816 0x214a0b1c7f70f7e)))) (q (q (q (w 0x20b45a5816114f2 0x1f6c3c587be8817 0x102e3fb856b0816 0x233c1e185e90a69) (w 0x1eea29ac82d07b2 0x135c27e856b9402 0x14d435a8847057a 0x2d2c2b545918b5a)) (q (w 0xaf426b85910786 0x14d435a882d108e 0x70419b45358b5a 0xed41c243378622) (w 0x295c34486fd0b0a 0x11bc2dd868d0c2e 0xb14349813511f2 0x15ae06081cd05ae))) (q (q (w 0xdec5e0850d1a3d 0x166648a84048b23 0x22e21ffc3e907fd 0x2ecc4be45a5902e) (w 0x16ae0aa892e8b53 0x2482082c82d0209 0x943d445bf8a52 0x304a2e3c7bb000a)) (q (w 0x1ac22eec52b063e 0xdb45204607825e 0x19fa0a2c5c9028a 0x102444d895d01fa) (w 0x127405285dd063e 0x177207ec52b08b6 0x127405286850812 0x32621b6c52b08b6))))))) (q (q (q (q (q (q (w 0xdcc2e680cd104a 0x5545e085ab04da 0x34dc3b6463b8a56 0x2b443b746458eea) (w 0x1ec14b46578ef6 0x24e04981b6852f 0x14c61ef85310785 0x159c2b184f91871)) (q (w 0x1b42330c533094e 0x113a331c53f0646 0x38e0f1816501c6 0x1c27381ef0f99) (w 0x12c625887ba83df 0x269a332c93f036d 0x20233fc00709ce 0x1da4040c53f0646))) (q (q (w 0x5dc0f787d88d13 0xb2425880530ef6 0x78c33241ef8d12 0xdec0a582e48ccb) (w 0x1f743ec8275019a 0x19fc19188590f96 0x1dec258800b0592 0x78c11986650d12)) (q (w 0x366a0f7c76903de 0x5040c342c9833a 0x19a41798c0c830f 0x282c30185b10986) (w 0x12e426b852107f2 0xbb445982630aa6 0x19ac3bd8421000e 0x7be3bb848d03de)))) (q (q (q (w 0xcac34186311b2d 0x12342a942e585e2 0x1ddc27384b18842 0x130a0f7c76d03de) (w 0x17343018d6707a6 0xbc417982f70d0e 0x7bc3b7467f8a1a 0x2d8c24941ef8ed6)) (q (w 0x1a0c342862117d2 0x7be0f787728927 0xc616784e70061 0x1d320f7c11303dd) (w 0x36a43bd469986ae 0x2b445d981ef0ed2 0xa643278c848d5b 0x1ab43b546b196e6))) (q (q (w 0x19942d487688d5b 0x7be35681ef0ef6 0x6dc28282bd0859 0x17446c4442d83c6) (w 0x2ffc19985b5039e 0xefa0e7c2030746 0x18543088b531012 0x1adc2c685a9817e)) (q (w 0x1dd4216876909ea 0x1ab416a864d0eee 0x7be3b7876b03de 0xc54643815f0491) (w 0x15ec07381cf00be 0x22a4283801b1376 0x16d45ad401b924e 0x57e21283a311d6))))) (q (q (q (q (w 0x20b42e088d90cd1 0x65c1598892839f 0x17140e785e90786 0x73e1cf857f105a) (w 0x7ba159cbad0855 0x29fc3bd41ef8226 0xc5c29f84928857 0x18b4283c4b5085b)) (q (w 0x225c3bd457f83de 0xe7c04087b48b83 0x1716568866b14ea 0x24e2e280930ed1) (w 0x31ba2e2c0050ef5 0x17a615e8655062e 0x17144bb81c5148d 0x44c0f7857f0126))) (q (q (w 0x330c4848a168127 0xd240f3810b021a 0x54009887683df 0x1522009c01f14aa) (w 0x152626d84eb0c9e 0x1dbc10680930edd 0xe1c40488ca8127 0x185c16b82c5003e)) (q (w 0x23e44a385bb08de 0x1f043e180c109d2 0x14d43e3401f844e 0x24e08f8092870f) (w 0x35322bfcd9d0fcd 0xfbc37a887f0bde 0x153c63a85530722 0x139c561826318d6)))) (q (q (q (w 0xe46089877684c7 0x163416a85a90d6d 0x48c276458d89ea 0x1b1c54283c289db) (w 0x1c3f345a9887e 0x193e56887f68bdf 0x21dc28d82d9177d 0x1a7c3484665924e)) (q (w 0x1a7e43f870b058a 0x1dc2049c9dd0125 0x243b446ad84e2 0x2d9438784dc8d6b) (w 0x97a35fcc6b09d2 0x144c2a8425f8a56 0x13b415184dd0832 0x21c467244198246))) (q (q (w 0x9ca0c8c1910642 0x9ec13b868700d2 0x38429f80698322 0x84403441918646) (w 0x1eb4108819080d3 0xc9c049862d1b3a 0x646038857f0c82 0x1d5c3f48d91031d)) (q (w 0x1c3f54321800e 0x4cc30886370642 0x139c16784c10caa 0x24c33586890ef6) (w 0x2042f741918322 0x6465d981910f5a 0x3341b98c5f0d05 0x33d467e8bc105e2)))))) (q (q (q (q (q (w 0x6b61bf81ac8643 0x231c3d2832300d1 0x6443168a7f0a7e 0x1dc400f80930c82) (w 0x1dc453f819100e2 0xa5c042401f80e2 0x198c12581191082 0x7c452406981c2)) (q (w 0x18841b983f6803f 0x21ca042c4950932 0x92e67e81ad0026 0x644327855b0f7d) (w 0xc8c034401f803e 0x1dec2958ab680d3 0xc84568801f0ed2 0x646049801f0a56))) (q (q (w 0xa5e67e80cd0109 0x85c5d98a470f81 0x18b40c880810f5e 0x5c200fc01f0126) (w 0x7c106419183ba 0x7762db872e803f 0x105c02c8379075d 0x13b61648a9686f3)) (q (w 0xb1c2adc6371b2d 0x15562aa87be8aff 0x1daa2f7cbb30d11 0x17be3bd85ef14fe) (w 0x32f2018c2e50061 0x330c0c08427006a 0x2a540e581ed1392 0x14fc461890f0062)))) (q (q (q (w 0x15fc21985e1046a 0x89c33585ef09ce 0xc604986891c62 0xc43278bb30aa9) (w 0xc63bb801f0d12 0x1dec018825f003d 0x7e003877115a2 0x9b466682f1142d)) (q (w 0x6fc261403182aa 0x16c4333830b0bea 0xbc434385cd0c0a 0x108c19c82bd0582) (w 0x7fc09182a311fe 0x14fc3b986410126 0x7c3358e3d0ef6 0xb962108c6c837f))) (q (q (w 0x6fc47f82bd10f2 0x1234320809303fe 0x1dcc00f866b1c7a 0x93c25f41bf8ef6) (w 0x14840c781c702fa 0x1084341862304c6 0xaf4178850d07de 0x23fc19c854f0aa6)) (q (w 0x11fc3358c750442 0x48c2738ac303fe 0x93e049801f037e 0x98e3b482a112c5) (w 0x33dc050803d1979 0x17ec3008ccd1386 0x11a457488e91a46 0x139c0aa859d19d6))))) (q (q (q (q (w 0x1dd4213841f0842 0x98c2a7855307de 0x1daa185c4e70ed6 0x98e00f824f04c6) (w 0x33ac18b80f916bd 0x139c3ba81550b3a 0x24c185876b04c6 0x14fc12781bf003e)) (q (w 0x98e00487a4849f 0xc2e6a68b6f1a45 0xfe46b78b6f0c05 0x21a40a3830b0a42) (w 0x18b41d0865d096a 0x31b42b6847f0cd6 0x139c00f824f0a96 0x1dcc12782e5037e))) (q (q (w 0xdcc3108086837f 0xc6295840d0062 0x21e11a805902fd 0x14ac04280cd0061) (w 0xf9c1f183c28063 0x93e18b82b0810b 0x1dec3b5800b0ff5 0x1a404942b18ed2)) (q (w 0x1ad43b481bf0a56 0x29743a942e5803e 0xd3c10e86490617 0x1db431d82f10d06) (w 0x18b4049852b0eea 0xf8c27a85e887c7 0xe7c178863a87c7 0x1dd43b5858d0ef6)))) (q (q (q (w 0x19ac1f18e3c87cf 0x24c1f383270a56 0x1cc0df82e5003e 0xc5c30343e3837e) (w 0x2e405f809a87cf 0xb5469f86b705ee 0x13d43c28a9f03fe 0x93e1f3824e8aab)) (q (w 0x23543a985550ed6 0x24c295876d0ef6 0x6fc1f182e504be 0x7e0df8073003e) (w 0xce4178839f096d 0x4743b581ff11fe 0x4b404981bf003e 0x7e3bb801f037e))) (q (q (w 0x832018c4a30061 0x38646cc401f803e 0x4b62758a9080e7 0x77a00fc01f0edd) (w 0x3421c41bf859e 0x4d465e41df844e 0x126024819084bf 0x1a7432c8237090d)) (q (w 0x16d430986351bb6 0x6460ff82d31222 0x35ea0fcc1f90301 0x13941ae423784ca) (w 0x2ec22985e108da 0x1a943bd40038006 0xaf4264884285a7 0x1dec0918a590676))))))))) (q (q (q (q (q (q (q (q (w 0x7a172c2f10ee6 0xd7625586570a6a 0x9c417283e38ee2 0xf3a1f3cad105cb) (w 0x29bc69180150752 0x71c290817d0302 0x8842a7818f07de 0x1da400585531726)) (q (w 0x7c2fc866b1586 0xf9c23f84e70126 0x22ea1f7c20d05ca 0xf9c1f787ad0016) (w 0x254439343ef85ca 0x1dac21cc01f0e76 0xfbc1f384ab8ed2 0xb963b982e509ce))) (q (q (w 0xe942a883f91385 0xc23684490752 0x1bcc22985e10656 0x1b6c614887303ba) (w 0x5f409985cb0daa 0x33dc67e8155006a 0x89c71882f705e6 0x77653987fc8007)) (q (w 0xc0ee8c570df5 0x974178801f0126 0x29e21d2c47f05ca 0xea652c882d07b2) (w 0x7c1d283d98ef6 0x172c64a43a585e2 0x30d4128865887cf 0x27a42a9425189ce)))) (q (q (q (w 0x94419582210a9e 0xbcc2e586db0e62 0x2e4a195c4e705ee 0xcae273832b0246) (w 0x7c2fc82e5074a 0xf9c0d1897a874b 0x5540be80150006 0x7c13882d319ee)) (q (w 0xe94172809305e2 0x7c2fc82e50656 0x29cc21587c68007 0xc17882710ee2) (w 0x38c401a887285a7 0x8d448781810bc2 0x89c2bf85e10866 0x32195c4e71c62))) (q (q (w 0xf3c34a86c3106a 0x185431b87310e6e 0x94432c89351c32 0x139c3068655186a) (w 0x139c373829a874b 0x88402b84288537 0x2e407c868b0cfa 0x1b0c38b87370536)) (q (w 0x60409d86b90d82 0xa74273873302fa 0x38642374057874a 0x284135429b9b56) (w 0xcac02b422f845e 0x1a3202bc4e70536 0x54c18186e90172 0x183432c81a702fa))))) (q (q (q (q (w 0x6240c584e70536 0x19ac23f805705ba 0xb94049801f0bf2 0xe10682d30006) (w 0x195432984f10e99 0xe001877280af 0xbc40a9c39f0ef5 0x1c3b88003034f)) (q (w 0xcec4c38654853b 0x2e8c3d3857485a7 0x1cdc2dc865109ae 0x60400a813b0d86) (w 0xb0c0c781c702fa 0x17e433582d3059e 0xf14318829d0126 0x1a0c32383c3087a))) (q (q (w 0xc1788bad0a56 0x1ef416942dd803e 0xacc692843d0c62 0x7c00382f10a66) (w 0xb743d583270006 0x6f214ec007053a 0x195c030402b8056 0x186295801f0ed6)) (q (w 0x1c3b882f1073e 0x7520dec003053a 0x18b410481d58286 0x97416982bd059e) (w 0xf0c3bd843d064e 0x1a0c31186310c8e 0x2eb41cf852b1476 0xbc43b88093003e)))) (q (q (q (w 0x82419081d4853b 0xaa0eac25d0f82 0x168c2e181bb0286 0x8541a582170057) (w 0x18b44ca82bd03aa 0x188c30f809304ba 0xf0c34285e30c62 0x28ec5d686830c8e)) (q (w 0x7c00387710a56 0x1dc41cf877b0377 0xc00381bd053a 0x14ac51d41bd85e2) (w 0x1c0de81990ee2 0xe00f82f10006 0x2a0ccc1230671 0x7c0cc87ad0816))) (q (q (w 0xccc16a8339064e 0x8c1c341bd8006 0x7560de876a8047 0x139c56884390ed1) (w 0x6f41ae81d50ee6 0xea467a81dc837b 0x75600f877b18ae 0x31820eec0930006)) (q (w 0x9b42e68373019a 0x8260aa85ab1576 0xc19982d503b9 0x2b2434241dd837a) (w 0x24a10aca590412 0x178411a41d583aa 0xa7627388c30afe 0x187c323802b0785)))))) (q (q (q (q (q (w 0x17a434286830bce 0x164c00f87c11626 0x1534273829b053a 0x24c00f85f90412) (w 0xc0de81dd03aa 0x16b400f402b8a7e 0x6f60018333057a 0x6f40eec3230f69)) (q (w 0xc443e341bd8056 0x6f400f80230f6a 0xc8c3d240238056 0x237c0dec66b14ea) (w 0x8e01580030046 0x58a0ccc0030331 0xccc00f832705aa 0x1f1a0ccc1990006))) (q (q (w 0xa6e00f8535062e 0x18546468acf08d1 0x99c2ce89a30172 0x139c67b81551576) (w 0x164c18b87c0853b 0xa6c00f829d0567 0x2b1214ec0930006 0xac335829d062e)) (q (w 0x1dc43b981990046 0x1c1f14023800e 0x139c16c84c08057 0xa7604981330056) (w 0x52c0be81a316bd 0x231c56287c112e6 0x19ac3b4843904c6 0xac14e84e70126)))) (q (q (q (w 0x66400387710ee6 0xae0cc81bd0046 0x1c3b8829b03a9 0x6f611384328347) (w 0x6a632a81a90ca1 0xacc3b8853f0d05 0x1854318826702aa 0xc0d184e70352)) (q (w 0x1c00f81990046 0x8e3b9802b0126 0xccc15e81cf03b9 0x8c001801f02a6) (w 0xc46f80070ee2 0x73c31d84608057 0x24c0158333057a 0xb54011801f0006))) (q (q (w 0xae10680030666 0x1c3b8810500c1 0x8c015801f00c3 0x14ac0dd821482a7) (w 0x7c04980070ee2 0x54c049863b0566 0x1c01587710006 0x1d32001c01f0046)) (q (w 0x58a011c19f191a 0x2b4400f83271b3a 0x16b2015c01f07b2 0xbc419187b50f6e) (w 0xc9c00f81630056 0x10a420a84d28057 0x94419782210aa6 0x1a5436d87170e62))))) (q (q (q (q (w 0x54e2738ac30db2 0x17e40f481f30ee6 0xc04981fd003e 0x2b44255402b8056) (w 0x1dcc015835d09ce 0x1dea015c0070ee2 0x83400f8bb312aa 0x168c28341638056)) (q (w 0x1dc431685350f8e 0x58e0b1801f000e 0x2b040fe81e902a5 0x7c2fc800309ce) (w 0x8b401141538126 0x156a011c6150c36 0x8c1338a95152e 0x139c5608155155e))) (q (q (w 0x17e433581530eea 0x1dcc0498003003e 0x99a011c02b02c6 0x164c011402b833e) (w 0x41400f4023803e 0x1c3b8877b0046 0xb54318805682a7 0x1fc34184f5153e)) (q (w 0x14ac0f981e90bf2 0x7c00181530ed2 0x2d7a02bc0930046 0xbcc19483770e56) (w 0x55431d8bc105e2 0x14ac0f981e90eea 0xc049805702a6 0xc43b640038046)))) (q (q (q (w 0x8c02b80030eea 0x83400f85930126 0x7c01180610007 0x18ec17881ba8063) (w 0x24c01881530eea 0x8c00380030ee2 0xc2c9801e8007 0x3343c040038ede)) (q (w 0xc22d8493092a 0x16c414c86e28047 0x19fc19a82bd0cd2 0x22cc2a984d70972) (w 0x123421086410c9a 0xc63b487750eee 0xc43bd848d0be5 0x1bdc32f40318eee))) (q (q (w 0x1dcc018876c80af 0x127c40940318ed6 0x2d4494889a80c3 0x116c5ea8b6d1226) (w 0xc3b4877b0a7e 0x1b1c1e18361093e 0x1dac00189ad00c2 0x214a018c0810062)) (q (w 0x2065a5882d0bca 0x126a049c2d513bd 0x6ca0a9cd2d009a 0x20c417886870c62) (w 0x127422d82cf0ed2 0x2942048679019a 0x1024462877b0006 0x19520b1c003014a))))))) (q (q (q (q (q (q (w 0x1fc16780b318e2 0x58c4d987750ef6 0xdcc24e867908b6 0xc0528409118a) (w 0x127422d85dd0ed6 0xb544eb41638006 0x1db43bb87750756 0xd5423b84d70ef6)) (q (w 0x116c18f889b1326 0x58c3b58003093a 0x2942048373118a 0x116c018849d0bba) (w 0x2d1c3bd41638006 0x66421f877a8333 0x146c2a4419982c6 0x2d4570419f924e))) (q (q (w 0x2cc1aa82b9033e 0x135c2108003125a 0x67c4708118833f 0xdcc025839d009e) (w 0x13e3b684210eea 0x2d44dd84d715c1 0x13b433288a906de 0x243c418800f02b2)) (q (w 0x33406f81a381b2 0x108418b804f0502 0x1dcc3ba82270026 0x19ac3b4876d0eee) (w 0x6640b183270006 0x29040c281ee809f 0x19542d8811d057a 0x1a1c1aa86510aa6)))) (q (q (q (w 0x102449680b3033e 0x61618b842106e6 0x61414080cd0345 0x1dd4009842110c2) (w 0x89c3b687770ee6 0x19ac0cc804f0ed2 0x58c193800308b6 0x12740118768809f)) (q (w 0x1f52011c003009e 0x58c19b845b073a 0x34f2027c0030046 0xd54311827702d6) (w 0xdcc204892d0d0e 0x1f541e083bd08b6 0xc4422d8773009e 0x374c3bb876d0382))) (q (q (w 0xdb4001802302c6 0x58c00180230622 0x43418b84ce8047 0x1140c3404f8216) (w 0x61a022c39d1a5a 0x11424d81530082 0x4fc4c58b6c808b 0x11444d8219001e)) (q (w 0x714001845b009e 0x330c0378344808b 0x1040c381e7021e 0xe5424d804d008e) (w 0x1060e2800308b6 0x8640078b1f109d 0x1dcc02280411136 0x1db40e2896f0006))))) (q (q (q (q (w 0x3f40b180230eee 0xc0b18023038a 0x226c575892c8047 0x13bc1a9404186e6) (w 0x10ac3bb87690eea 0x1dcc001830d0062 0x15cc0118003061a 0x2f5441c80030046)) (q (w 0xc22d8023093e 0xb3438181248047 0xd542468b4f0712 0x11fc5f180b515c2) (w 0x24a018c7730842 0x11e3b580458246 0x2774011404d8ee6 0xbc40a586c88047))) (q (q (w 0x126c0668831121e 0xc22d85ed0726 0xe745ee811a809f 0x1dea037c04b02d6) (w 0x247c6ae40818102 0x44c01140938316 0x33f459d83f68047 0x1dec32087690eea)) (q (w 0x3f6011800308b6 0x8c3bb81bf0ed5 0x1eb419087f08217 0x42e07e80230216) (w 0x8bc4e484ed0e79 0x55467a81ad0842 0x1ddc3ba876d0496 0x19ac23f8769037a)))) (q (q (q (w 0x42c3b983270046 0xa5c3ba40fd81fa 0xc07e849f0ed2 0xc43b540fd8046) (w 0x3f402781610af2 0x1da43bd876d0006 0xc607e80031562 0xc01885a50ef5)) (q (w 0x1a5a018c77701fa 0x135405b86d906f2 0x13bc4d88789153e 0x4c21089c905b6) (w 0xc43b68023037a 0x3f40018ab10ed2 0x300a018c7730eee 0x1dac320842112ce))) (q (q (w 0xc4011877b0eda 0x13c6e9877a809f 0x1dea027c7770062 0x1dca030c00300c2) (w 0x1482027c061009e 0x16cc31a817b1b4a 0x1e2432a84c10a96 0xdcc48682db09de)) (q (w 0x19ac3b684210faa 0x8c001847f08b6 0x15cc3bb8031009e 0xc63b980310006) (w 0x10ea027c0030102 0xc401187690642 0x13e023804e80c3 0x2c4c0c9806f0fa9)))))) (q (q (q (q (q (w 0x2b7c2498b270c8e 0x13c18886850bce 0x184001803108b6 0xc63b980310b46) (w 0x7fc246838d10f1 0x19043bb8e3d0842 0x8c018866b0ef6 0x13e3b680030102)) (q (w 0x18624f8bd51071 0xc4001845b009e 0x822023c047009f 0x13bc54f8a95062e) (w 0x17c4193866b01e6 0x84a037c4210046 0x1541f2809d03ce 0x133448685090fda))) (q (q (w 0x46408a837300f6 0x20618b84210936 0x4445a88fd1529 0x4606680d9001e) (w 0x4424d80810081 0x4742778a9f17b6 0x17c403787750be6 0x1ddc21088d50ea6)) (q (w 0xc22d866b0ed2 0xc9c011804f0c9a 0x463b68031008e 0xc5c58b87870ea5) (w 0xc40238b130506 0x463b68011009e 0x10d2020c45b00c1 0x8cc023827f1312)))) (q (q (q (w 0xc01880410022 0x69c41840118ee6 0x4433c80cd0ed2 0x1d846b940318006) (w 0x1dd43b5875b1252 0xc008849d08b6 0x1acc446832c8083 0x20c4178804106da)) (q (w 0xc340188769052e 0x4433c80cd093a 0x1dd2018c0230006 0xf0c3ad87691782) (w 0x226c23b8bcb09f2 0x116c18f80230062 0x440528373093a 0x4400181c30006))) (q (q (w 0x291457040118a7e 0xc659688b28047 0x1dba020c4e90fc9 0x443be404789d2) (w 0x1a4c21b81cc809f 0x151436b80010182 0x1c1c59786c11276 0x13c288851705da)) (q (w 0x63b6876f129a 0x82030c0770c11 0x1be41e811d1532 0x186178867100c1) (w 0x38425a80c11a65 0x1da428685430c5a 0x1dda03bc0010a8e 0x1084452876b13ce))))) (q (q (q (q (w 0x217c3b484e90a96 0x1dc000811d0246 0x48c00040778eda 0x42cf80768103) (w 0x114416b88c0813b 0x23e44a3802108de 0x863dc883d0182 0x249c08782bd00dd)) (q (w 0x843b680c11842 0x423f804f013a 0x63b7808100ee 0x1ffc64281ad11e9) (w 0x1f5c02080c1100a 0xb141ab828a8043 0x11bc41e861308a2 0x13a470488f9039a))) (q (q (w 0x10601084210182 0xb141ab828510fd 0x11bc642861308a2 0x382447c883d039a) (w 0x1043fc84e90182 0x55c2c140418042 0x15ac2e7804f8c2e 0xf6c3e987d111f2)) (q (w 0x423f80210082 0x6e43ab40218022 0xb1414540419806 0x73430984510072) (w 0x30470488f9107a 0x1df42bc842109d2 0x44000847f0042 0x271a000c76d0eee)))) (q (q (q (w 0x866a585d906ee 0xe602c815702fd 0x4c415e831b1149 0x11bc34981cd06aa) (w 0x600084e90182 0x1be2eb81ed1985 0x247c37b835f07e9 0x26d46a48735026a)) (q (w 0x13ac319818b1aba 0x14fc429407789b6 0x8f45c684048103 0x2ccc5cb809d8192) (w 0x11c052c45b0942 0x32626b87790b2a 0x3f626b88ef08e9 0x292085c9f70eed))) (q (q (w 0x1ca40f240a58b2a 0xdac046410d9006 0x1494295855f043e 0x496313855e8237) (w 0x46a034c53f00d1 0x1dba08dc4a50b2a 0x16841c7413f814a 0x3846154153859a)) (q (w 0x1eb40d889270f5a 0x12341668153124e 0x5a461e41538182 0x188431485ff072e) (w 0x157c24a84991872 0x12942ca852d01c2 0x1dec4d081730f46 0x54c19384d702af)))))))) (q (q (q (q (q (q (q (w 0x157c490810c82a7 0x436252852b0236 0x4fc1f084f502a5 0x3263bc80c909ae) (w 0x225407585bf0785 0x46e226847681d7 0x3f63b980fd008d 0x182209fc2d9133d)) (q (w 0x235c340415383e2 0x58e13b827b0c46 0x1de20b4cc4b0d09 0x943d940fd81fa) (w 0x1fd44c64025800a 0x46c11e849909a2 0x150c26b8b9708ee 0x1f8424e830d08b6))) (q (q (w 0x1f14012880709ea 0x57208dc0fd0192 0x135c0aec5230a52 0x9440384f50fc2) (w 0x3f408d80c90f8a 0x46e1bb851c804b 0x1dba0b5c3e10049 0x1294472417b89ea)) (q (w 0x14b407e802509ae 0x13d43dd418581fa 0x6140ab84d7014a 0x3f401280c902d6) (w 0x36424d402589ae 0xb1c16c86d4814b 0x11441ab891e8193 0x3f6235846f0ca2)))) (q (q (q (w 0x1f54314804904f9 0x57407540498096 0x1e5a025c49d0a02 0x3ae22d8497182e) (w 0x1dda024c0490231 0x1f6a0abc76d1206 0x12341a681570d46 0x5ae1f0877882af)) (q (w 0xbc415e89b9069d 0x6162e78cf5128e 0x6143b4883f10a1 0x1dac2ca8775023a) (w 0x55e3b7890302ae 0x21fa0c2c4a1094a 0x108445682c701e6 0x14443198d4b0822))) (q (q (w 0x10844fb8a930b6a 0x6b42db41878eea 0x27dc2088b2f030e 0x1dd40c2877b030f) (w 0x12843b785950842 0x1260708048830b 0x6020c2c1850ed9 0x1dda04ac151012a)) (q (w 0x5ac3be87e3030a 0x28020a8c779004a 0x1daa0c2c5a9057a 0x129453f87770962) (w 0x11fc4528aac8327 0x35467e41938326 0x242c02c868d0d52 0x1dcc0c9876c8333))))) (q (q (q (q (w 0x1de401284a502a2 0xc3c070808e82a3 0x64e40d800e811f 0x15c424b8bd90f39) (w 0x206c23c8bcb148a 0x1dec22d8933016a 0x9ac06680ea833f 0xe020d1c22702aa)) (q (w 0xa1c04741a78f62 0x2e840d18768811f 0x3aa0d1c5950eea 0x1dac506876901c2) (w 0x3ae2ca87750346 0x165407581a70ef9 0x1dd4259859881d7 0x165404741a38b2a))) (q (q (w 0x42c3128bea811f 0x68c3b4808f0ed6 0x1df42088a930b6a 0x1ddc21085950eea) (w 0x1daa047c0eb0ef6 0x16543d8819f085a 0x55a047c0eb011e 0x3ae04787770a86)) (q (w 0x18bc3cc818502e5 0x1dbc2ca80eb0efa 0x61c3ba40eb811e 0x1654216410b8842) (w 0x2ec061819882af 0x5540ab876b1266 0x42c3be877508fe 0x47403440c38b2a)))) (q (q (q (w 0x30c3b48ba100c6 0x3ac3bd810b0efa 0x5ac3bb808f0ede 0x5443bc8595004a) (w 0x70c3b440698eda 0x14040ae8844811f 0x21240ae40c38e9e 0x13fc3bd40eb8a52)) (q (w 0x1dcc07588550a02 0x943b9877d03ca 0x1312085c77900d2 0xbc40fa852d122a) (w 0x1dcc5d0876919ea 0x159a0abc5950eea 0x38424c80290792 0x14b40928503059a))) (q (q (w 0x1da42e7877303ca 0x1a40ab876b141a 0x16543ba816b02a2 0x3382014c7770ef2) (w 0x1dac014877b059e 0x42c3be876f02ae 0x5ac0348151004a 0x1a43b940258ef2)) (q (w 0x5cc1a080848053 0x14ac24989a104b2 0x9401485950f62 0x169c3bc815102d6) (w 0x118c00740258ef2 0x173c63183ec8053 0x1de42d0802480d3 0x21624186a6804b)))))) (q (q (q (q (q (w 0x912085c8d10ef5 0x1db2092c24107aa 0x1ee20a8c777098e 0x55e3e187c1098e) (w 0x1df42ca81510ee9 0x1dcc3bc80250ee2 0x55e0ab87c882a3 0x2d042108c0710a5)) (q (w 0x5ce0a887770842 0x15040b084d91065 0x14c3b5866f0a72 0x190401281730246) (w 0x5ce3b9876d02a2 0x2120c2c0250ee1 0x266432c88f10b66 0xb6c27783e11732))) (q (q (w 0x1dd421082270ef6 0x5cc0c287790b2a 0x42a042c7690eee 0x14340ec410b8842) (w 0x20fc277831111e2 0x474091877b0ed6 0x1de40a887770216 0x275a042c173010a)) (q (w 0x2143b6410b8706 0x7b40d240858ee6 0x216c042415194ce 0x5ce3098652810b) (w 0x1dac3bd82910b81 0x1dec3b880710b8e 0x12a44644071804a 0xc5c0b441858ef2)))) (q (q (q (w 0x5a606688630a66 0x6144e2877d19fa 0x1dc43b6837b0b2a 0x6163bc886b004a) (w 0x6140c3c9990edd 0x1c401287710ed2 0x6ac5f54071810a 0x1c43b541858b9e)) (q (w 0x17045da818680e3 0x1ddc038876b04ba 0x2143bc80250ee2 0x28f41e489a480e3) (w 0xf8425485010476 0xb343bd82710ede 0x61e3bc80250ee2 0x4fc27b8cad13ed))) (q (q (w 0xbd417d8399115a 0x6661668beb11fe 0xbc0cfc47b0ea5 0x664254877d0a4a) (w 0x21ac01287710ef2 0x943b88a0f0ede 0x2140c3816b0ef2 0x9642d877700e2)) (q (w 0x1961eb80650785 0x1eba038c1391151 0x2162ca87c1176a 0x231442985e70bc9) (w 0x273c1e141399696 0x12a43b183df0a62 0x165404287f0830f 0x1de42d08024810b))))) (q (q (q (q (w 0x4e43cf89ee804b 0x8c424841399696 0x68e4ee87748333 0xc2080c10103d5) (w 0x2abc6614031974a 0x67445141a58396 0x1af40098d9e833b 0x4c03881010daa)) (q (w 0x10846b386d50d7a 0x1df42e781a50c7a 0x1c60d187770ee6 0x4062ea85170ce5) (w 0x145c38183cd0711 0x20c13941a5901a 0x284c13d850d0296 0x173c1878a6b01c2))) (q (q (w 0x276407087708107 0x217c3b5830f0512 0x1da40b3877d0ee6 0x14540d2416780e2) (w 0x108445982bf0aa6 0x1dd40b38123034b 0x59e3be87730eee 0x1da442f80830ed5)) (q (w 0x1b6409180308107 0x1dc46b380831aa6 0x59c26385cf1282 0x1ddc3b9877d0842) (w 0xc24192403180e2 0x1c64f182e105d2 0x250c57080ad17cd 0x20e518819706aa)))) (q (q (q (w 0x2b60f68d570121 0x18450f82a30d3d 0xb2403687530252 0x14440378927057a) (w 0x85c45984210a2e 0x943b480130c5a 0x3940668b188027 0xe241b986ff0936)) (q (w 0x2d45708355125a 0x4243b8845b0026 0x1dac28b85110a1a 0x10842a984d7034a) (w 0x4e3b482271166 0x601280010edd 0x1a4437080b51465 0x16c5978b2d15c2))) (q (q (w 0xebc073835500b2 0x4c3ea8373125a 0x22cc2a9850d09ae 0x422d806f0842) (w 0x1dec08487710742 0xe246c68afe8027 0x1c0c36d851100c2 0xb143b588f1107a)) (q (w 0x1bc074859f0dc2 0x4c08e877b0212 0xaf443b862d042e 0x10843b489270592) (w 0x342c50f406d804a 0x1b6c38d84590e1a 0xaac09985110db2 0x2dc07788a911e2))))))) (q (q (q (q (w 0x89c03780f901f6 0x1dc4000846500da 0x4c3bd83a10212 0x584041406d8ed2) (w 0xe4c03d82b7125a 0x126c08c811506e6 0x313a03dc56d08b6 0x23c41e182a70262)) (q (w 0x1ec28685370a7a 0x1dac187811d0ada 0x43bb80e91842 0x1dcc3bd80e10742) (w 0x1dc4009806d0062 0x1dcc3be877b0212 0x25ac3ba87770062 0x249a009c7730efa))) (q (q (w 0xbc4117812911ce 0x85c67a81550496 0x1dac263862d0ed2 0x173c66181e7136e) (w 0x5d4153406d804a 0x14346c288f10aa2 0x15e421081290092 0xe8426387711986)) (q (w 0x173c147806d061e 0x1df400989b70ed6 0x4e3bb80310ee6 0xc61c4826f0e09) (w 0x1b628d86df03a1 0x207a03dc455190d 0x22a041c37b131e 0x13bc1f5863103da)))) (q (q (q (w 0x1bba045c2db1132 0xdd432f40e589b6 0x1dac18b808a81d3 0x443b884210632) (w 0x68c022802508ca 0x119418c87730eee 0x4c0088771003e 0x5c46640ef804a)) (q (w 0x17c6604017875e 0x2242c2803b02f2 0x184438a85d31582 0x30cc0e886030c16) (w 0x5c27585b3025a 0x266c1bd8d01075e 0x108418c80e501de 0x11943bb87730ee2))) (w 0x94009801f0022 0x27 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,968390481539768373),(1,17114497145),(2,139103321989175),(3,8120885333),(4,15503646772),(5,100609676443681),(6,247725470450524196),(8,17114521721),(9,131956428316725),(12,855785096552431751),(13,772471299024201095109483857302126140590890810104785207302),(16,572013784035090505),(17,8117549295362765340820),(18,983093),(19,4686036000755102965813),(20,999917878961553540),(21,4612172457768839995430),(22,4685891865225860669488),(23,68723839148049),(24,252565762871169663307878670354),(27,139102516093015),(28,463910896545333255),(31,21460573363691889757585447),(32,20937876514611511250264157367522656297),(33,855785096552194183),(34,8389402689),(35,14227873885),(36,569519521387264314459261501481),(37,1139543211977138389),(38,15033958525),(39,495452589429956615),(40,7969930299079092658311),(41,16980295892),(43,14942241046059001913414),(47,31133049948873632766033936),(48,3914970574576034927200992120930367),(49,9298239982616856305696),(50,626462949731893429312716677255),(51,65289853509024612403519621),(52,534855083744675541643177107559),(53,118761685901447),(54,7969952814323684827189),(55,4685981954811332255785),(56,139101174431889),(57,3394583755666279964677),(58,4686036006804967317569),(59,21104030011613884623674507038061666345),(61,38084705520612770163834956),(63,12819292285),(64,140204712886487),(65,9408695218151759618070),(66,9187437871509522612278),(67,1480759518735482562907052374548484),(69,5172484903929205666625828793262121),(70,9408965514404019552462),(71,123709488275510),(72,572024230469156911),(73,37783064338996525166714933),(74,572013780679335944),(75,38388006967750691788636218),(76,21103969164388700815083983805457219628),(77,1480759518735630159382039777918980),(78,569518916961315561928605597749),(79,2271867587300460226150969687719952),(81,1819489987813892140),(82,999917328870719635),(84,572025879065714767),(85,4685968447310448222249),(86,4686022496002326732808),(87,4686036006255144214590),(88,391853303446970375),(89,9408839381171007447110),(97,9335174021313736646805),(98,117107988783156),(99,117107988668468),(100,1783494176009527342),(101,563017027993190445),(105,572025877320769606),(109,1139534963693428788),(113,968374534258720808),(114,4612194978517702336585),(115,51132458672198),(116,97926201500600143079637065),(117,1013432526336352469),(118,215419098289421144135301373970),(120,69827377766487),(121,508963388110790697),(122,418881500093194260),(123,38388006963239394573197385),(126,2535603291679361968748515425615892),(127,4685981958108659130390),(128,572024230469443663),(129,16643711061),(130,1148557009375469783),(131,14905541222040670158892),(132,139095066730549),(133,170159960895225691015783673259096065327108),(134,1148554809278431447),(135,106114751537192),(137,1974312),(141,866589160881824022731264958535),(143,1646632),(146,238718271128633350),(147,571987392802971689),(155,314474553079705560948094083081),(156,140204713058517),(158,65289927187904615815192679),(159,562979093499682836),(160,11073388584),(161,11611185204),(162,138002468020357),(163,11074052148),(164,106115691372596),(167,572025328839942191),(168,2576173062948980087518573332103209),(169,508967236401487889),(171,628946083992553156790731857984),(173,495452588758982663),(174,1013432526470570197),(175,2535581000295473050765220148338705),(176,139103053717710),(177,631421964071150937844621959318),(178,100616522227752),(180,9408920467961378512919),(181,983080),(182,968378385838825650),(184,1035923583015108649),(185,68726725173308),(187,14228070487),(189,14228103261),(193,7822320275905384816734),(194,38388006967746292265566263),(195,1121528813467639968),(198,1121514517668749490),(199,4648863265240792809516),(200,2555893129225628389310409591824406),(201,7969961830870332620934),(202,8302034750498370150532),(204,77077211818719932001476630),(205,29140346839060),(206,62129789444141),(207,1148541614669103120),(208,4686035973815725793318),(209,835624),(211,631425893781149060877191389384),(212,68727664771117),(214,4169428084751191056391),(215,1121499673590276148),(217,534854480019374285745644036149),(218,75260318252965477457862697),(219,103366374359080),(222,562980193548214313),(225,123709488275639),(226,106115287646248),(228,572013781216280623),(229,61026586763311),(232,68725651234869),(235,38388006891177951707627582),(237,869295894897680544),(239,247727119315271686),(240,1148541614736023735),(241,101717106917416),(242,1121520016971981000),(250,12953329760),(251,508966136889843753),(252,26391030841349),(253,508967235394977837),(256,279805581411845898707698786324),(258,279807697290302658488111005712),(259,309519165997400627436425879556),(261,8707881133415689502854),(262,14362288213),(263,139104395731121),(264,1116998273119723561),(267,1116994424627699753),(269,571992889958408224),(270,1116954834894135313),(272,563003285440143392),(273,572019280922140745),(279,30239120072723),(281,12282388532),(282,17531453724441157293981700),(283,119989097613977787367235607),(284,391843407506776071),(292,37782363308677425270931460),(294,103916265185332),(295,77077544409626638602608692),(297,855785096552300596),(298,106115154231348),(299,136901614297140),(301,846777896022474804),(303,178279385437004310549113151494),(312,8322211925),(316,4686035973815725793288),(326,136902151184436),(327,1080943082788888617),(329,2576175538829316989266697464004652),(330,1013430876867567812),(335,33539064520726),(336,106115287662644),(338,1148539962314195094),(340,567522276753776686),(342,4612194960922965811241),(343,36876001039406278252265522),(344,9298023766404100423721),(346,14905541237433698803765),(348,563017031214342189),(349,38388006967732546423922734),(367,314474553079719074496963362862),(369,139100906020916),(371,139101174472756),(373,68725852823612),(375,8707854111820072910996),(386,138552692973661),(387,666600918867165236),(388,12953575596),(389,106115355779088),(393,119305065365576),(394,56630687965263),(396,68177841807444),(398,1085491218207932468),(408,2576145820408806596963043438116868),(414,572019281593229374),(415,1121500773101895732),(417,29017724939481407440912404),(419,1121520016703365303),(422,14227513365),(429,563017029201076269),(433,572019281995743270),(435,4686036006805437079607),(436,562985690569449504),(440,69827377619015),(444,508950193501446151),(446,172882053839338143530159276793478911459369),(453,314474552415622775944287592494),(456,917544),(461,69827377242133),(465,508966136420245521),(470,968380035038740532),(472,2535603291679103700820683603165228),(475,56629546967087),(476,69825095983126),(477,224306412503116),(479,309519165370332922820027269124),(485,4575283467173465800748),(488,21104029974474172029588672571012210732),(491,1139531116745236676),(496,2039848),(500,1085497266461532336),(504,4685765758937326682129),(509,455617247499303317252587839561),(510,972895730300788883),(511,596758433491956377602642804886),(512,4686031508153813434415),(513,5172638446277694988786426493731028),(515,222105711386670),(518,463909248217456662),(519,123709756711113),(524,508960090045816887),(529,35737148137504),(535,1393950400650569285392232411904550659040813074),(536,869295344537747508),(537,562979093835259945),(541,1974374),(544,1085491219684466881),(545,3394583758416736583686),(547,15053106167432971141196),(549,119860794826897),(551,828762947891413044),(558,136903694753844),(559,990910679572701236),(561,122060287959187),(563,37783101318059662709833774),(569,584376011005927966967048994868),(574,572025878663061551),(582,15032918049),(583,508963389318750249),(585,77077507502624395243356350),(587,972895731106570390),(598,9408695218151759618086),(599,1121519467081941204),(605,563012082338439233),(606,1646704),(607,52232909922324),(609,4575283464424686731308),(610,569519521424225362099119063190),(611,4685981958111478079561),(613,436900846203641888),(622,34155475169369098644021280),(624,65289927034751441219412030),(633,4381532826992848619902537696616486),(637,55617339886179601522991145),(642,828762946682650664),(653,68723436593172),(655,2361467000100808409132),(658,1148554810285105371),(659,20937876514619975096159613612529664041),(669,572025879065534511),(683,572013783632502857),(688,8302034753247149367456),(692,1085491219684565152),(693,2089328377352210491402600675876870),(695,1139547610023633084),(698,109960826789897),(701,51133398310982),(702,3542202753600629358668),(708,15053007084392475664460),(709,463909248888594464),(711,572017630178107414),(712,9408303396187145691177),(725,495452588020785193),(727,3173222820734921252885),(731,1787975784867209222),(733,50583239294995),(736,123708011151414),(738,123708011151415),(760,563012081197359145),(763,2576175538829759720132764454305838),(789,508960090381541455),(798,69826370822199),(799,9335137989766662234132),(802,8486403054310846292009),(805,549710667369639997507639894057),(811,16913170485),(813,14363033721),(814,563012081533165641),(815,11953868506118054551622),(816,1148541614333436064),(829,37783433377460240830177313),(838,216055242866692),(839,243207025469734916),(842,213858904293420),(843,222652312633348),(844,277331515164784973462880239660),(845,572025879736623159),(848,302088200514816231442559230007),(851,240189082819691435953056456774),(853,3252503),(854,14362312789),(855,68727664648261),(856,309519165776161310587069374484),(861,563009331411722260),(862,3252517),(863,34155733477834273908514848),(869,1974344),(870,1148541614803255489),(871,18112820773423618009964136053772451846),(873,968380035039117478),(874,217707194990636),(876,222105241501740),(877,224854020571180),(882,216060075294796),(885,563009333156831302),(888,1085491220154384529),(891,3318085),(896,2039920),(899,222657145061452),(900,26643054691),(901,217709342736460),(902,27381252195),(904,27112816739),(906,67625804152854),(908,968389382498730167),(910,4612109407376003186714),(911,554003234219024457),(912,3318111),(913,65289669010055925983150215),(915,1085473625350602804),(918,65289853454939626171441202),(927,118210453495860),(929,9335178533707510562868),(930,9408668240540568223894),(931,1148524020133584948),(932,121504424288316),(933,4169428067157797052452),(934,4132561606655657492524),(935,1139534415213011077),(938,562985691240636452),(939,4612194960923569856553),(941,8523409190731657134287),(942,1085491219684565185),(943,572025875709927444),(944,123709890928846),(947,869295895099056180),(959,314474552378625695109095997484),(961,972894630654926900),(962,68727060791341),(963,68725986893841),(964,68726725287989),(965,1139543202580668469),(966,1139534415213011094),(967,122609976647877),(968,563017029804892187),(969,9335137985368415305780),(976,1040453574210543748),(1007,68727060570129),(1029,463922444504809545),(1031,828762946817654836),(1032,69827377741886),(1034,67626139820100),(1037,972895731307413637),(1038,463909248217432086),(1039,463922444504735766),(1040,2576009637332894140240437096529924),(1041,572024230469492798),(1043,139105000104156),(1044,140204712886463),(1047,1139547610023633044),(1052,968391031362994228),(1053,14905541222040670273580),(1054,572010485164662857),(1056,1130507972356915350),(1062,69827377766465),(1067,17114325164),(1068,1148519072331612310),(1070,983112),(1071,101709120978984),(1074,101709120962600),(1075,1139528917520589001),(1077,2039910),(1078,572025876515315765),(1081,387322213545590788),(1082,274853519207739438184538759212),(1083,30240126828564),(1085,139104395952316),(1086,139104060145843),(1087,3320765255823988736044),(1090,136903627808952),(1093,972895731106521223),(1100,68727664812085),(1101,117107988676660),(1103,508942496181854240),(1104,69827377725500),(1107,571992890495352870),(1108,32989040255012),(1109,38387933104204405648506956),(1111,563003285842878544),(1112,572010484829143110),(1118,1080932636555747369),(1119,572010483352526896),(1127,139100905914420),(1129,100615448477828),(1130,544997682218082321),(1132,139103322218702),(1133,1148524020133707828),(1141,802222928558244474498941788230),(1142,69827377856604),(1144,508960090515800137),(1145,4169459592355054501933),(1148,53332018872373),(1149,1080932634408239145),(1151,508942496047636512),(1153,508960090381426720),(1154,122601385541654),(1160,563017031214440493),(1167,4132561614353581309996),(1170,4685981958111276490793),(1171,32989040254996),(1172,562985691240636436),(1173,563003285440167968),(1174,508960089106333764),(1178,68725651431484),(1182,4685981958108189401125),(1184,572019281995890735),(1186,4612235519709502054408),(1188,828762948495392820),(1189,7969930299079227113481),(1190,53332622876704),(1191,1022420481855488052),(1195,106115221299252),(1200,1121500773101920308),(1204,68723168157716),(1205,69827377766453),(1206,55617339886178502481190932),(1210,1974392),(1214,140204712927284),(1215,1017933376647291026),(1216,1076482913400971337),(1220,959367887646138420),(1224,589329282504212405109125357576),(1227,68725315903508),(1229,508963389251969103),(1230,495452589698629654),(1236,136904298897592),(1237,572025879736991852),(1239,314466089750377500406322790441),(1240,68725986730004),(1241,118209782145156),(1242,13429792697192867651637),(1243,38387564200849227488174121),(1246,38387490413869084560539692),(1249,495452588557656105),(1253,69827377872990),(1256,1013428677844271264),(1259,37783101291039164658663484),(1262,1892392),(1264,309510702373046261654355296300),(1269,1783487578738401321),(1270,67103316034402006336290854),(1272,9408708773487305965734),(1274,139105000104124),(1275,572025879736934494),(1277,360328106927792145),(1278,549493036313665555),(1281,463918595878494230),(1282,495452589698654246),(1284,15089765437608407670790),(1286,4685936901221664596009),(1288,34156250045217882449068076),(1290,572019282331623472),(1293,103912372674645),(1294,131951059410985),(1299,1013416031379914924),(1300,14228299911),(1302,131954818285649),(1303,1139534415213011092),(1308,69827377872958),(1312,138004548583588),(1314,119861063303365),(1319,103908211294240),(1327,69825498669118),(1336,69825498669088),(1345,463924642386993193),(1354,4648867771589467684908),(1359,8389361723),(1362,328789163828887559),(1365,33852284393686771224117264),(1366,136903760986196),(1367,56628540219439),(1373,463909248687333417),(1392,990910129817288852),(1395,572025876515348512),(1396,22542538678277),(1399,7969930299079091871753),(1400,999917878962077719),(1401,968378385771675814),(1403,972895723387936791),(1415,314465183056012789434441646124),(1419,1085473625820594321),(1424,139104395690171),(1427,1148555358832697527),(1430,1824027674583752780),(1436,999917328870326343),(1438,981902929958609095),(1449,463906499438460975),(1456,563017030878896181),(1466,572019281996005438),(1472,12282159236),(1475,1819489987276906528),(1478,120960709206217),(1479,9408839377876499710124),(1483,990910679573217413),(1485,69827377725505),(1488,136903694753975),(1490,53331481927712),(1495,35737685082132),(1499,140203706294462),(1502,75264487721593073138794560),(1511,4686035998007800373303),(1512,4686022496006085025847),(1514,999917878962176135),(1516,1121518367436087431),(1517,1040453574143393927),(1519,4686036006804967137335),(1524,1130525566757953671),(1525,572025879736934462),(1529,571992890830938160),(1533,571992890495352854),(1535,508967235931873297),(1537,508967236401635369),(1539,121502545084448),(1540,1787976332609732614),(1552,9664471073),(1559,38386715538020300621275180),(1561,4612235519709502054470),(1564,123709689569481),(1567,2535603286540910613948541442342918),(1576,4686036006804967399511),(1578,118211795820692),(1590,1892424),(1599,544757998046121431976292982854),(1603,4649011904371877331020),(1605,47832447107091),(1606,563017029335531597),(1616,140204511600833),(1617,37480869867659605177909324),(1618,10256777048639016419346),(1622,38386900045993434027507756),(1623,123709689569425),(1627,119311306784854),(1630,2656412220204165152772),(1633,508967237542551600),(1638,495452587550908438),(1654,178674532204588),(1658,463904850171043881),(1659,463901001410486280),(1662,463901001746030614),(1663,495452589698654259),(1664,463918595744276548),(1673,4685936913316963606569),(1676,4685936903971114770473),(1679,3800452665382795665449),(1688,69827377856572),(1690,38387564200843729929953321),(1692,495452590168531017),(1695,508942496182009897),(1696,8302034750498370273430),(1700,68723436593188),(1701,572024229798355023),(1705,69826370871355),(1709,68726725271643),(1710,68726724976693),(1715,62129789599789),(1718,563017031214809165),(1719,52232104517700),(1721,990910679573217301),(1723,572019281995808830),(1724,4685972948712528855103),(1735,56630687752199),(1750,35738289045525),(1762,68725584339004),(1773,508966136890007593),(1778,572024230267854903),(1794,391853304319385607),(1796,29140078370836),(1798,1639378441399410732),(1804,26391030702085),(1812,243207025671061508),(1816,382836208453361669),(1818,563000536124137532),(1822,69277554573364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2dd200bc15110fd 0x100420b841d1156 0x91a00fc941029e 0x46a01dc19b127a) (w 0xbe46f28d770c72 0xfc2c140898b9e 0x67401d403f8b02 0xbac243403b8b9e)) (q (w 0xc5c5db40ef88aa 0x4565ed800e81f3 0x28e200cc16f0031 0x1d7c4de887f076e) (w 0xdec054855701a6 0x17142e041198a36 0x127422d81b28237 0x1c84044412d85b6))) (q (q (w 0xbe447986d916ea 0x354c2a1822716a6 0x173c009811b0ed6 0x943b880110efa) (w 0x1e32044c1a30eee 0xfa0a7c74f1366 0x173c30a86190802 0x354c2a1803b175e)) (q (w 0x1df42e7811b0ed6 0x3043bb80250022 0x2243b4814f0ede 0x68c3b880130ef6) (w 0x1df4319812c8077 0x249a01fc0250022 0x1dbc2db83430d62 0x18f40ad86d5007e)))) (q (q (q (w 0x4c2a182270392 0x18cc15c89f71ada 0x1dc4008877d0b9e 0x195a01fc777004a) (w 0x193401f87690386 0x68c3b880130076 0x1da442f83fa8077 0xc641bd818500ea)) (q (w 0x940d18777000e 0x5a404140898076 0x3062bc8013062e 0x3043b582cf0035) (w 0x4c2a182271b1e 0x1ddc003831906f6 0x1df401d80250346 0x14bc593401b8112))) (q (q (w 0x33413b81630c46 0x4c3b5885f0106 0x1c18c807f0af2 0x1da401d80250346) (w 0x33fa060c0890efa 0x4b628d82431422 0x267400e80351c51 0x105c2e88d6f075e)) (q (w 0x31fa00ec37b190e 0x7600e8d390bf6 0x135c2bd812d016a 0xae45b08c330caa) (w 0x30416785330166 0x150c00d876900fe 0xc643b7837b0026 0x940d18777000e))))) (q (q (q (q (w 0x6e044877d0076 0x1d846b989690235 0x1e3201ac45b0eb6 0x9c5fd877b019a) (w 0x1dd411380350ed6 0x127401280110efa 0x1df41668bf2804f 0x1dac0ff80250022)) (q (w 0x1ddc00d80130236 0xee4b68d3e806b 0x38400d8777059a 0x18b400d8211069a) (w 0x4c3b581c3004a 0x4c08d80350ed2 0x11441bc8c2e806b 0x27f430e8821194a))) (q (q (w 0x146c06486ab0e12 0x18cc15c892710ee 0x38c432e8127044e 0x5fc11f89e08113) (w 0x1a5c11a805906f2 0x2ec2d782b505fa 0x1dbc32e8e310112 0xae40098127004e)) (q (w 0xd4008877d0c66 0x1ddc012801b0ee2 0x5745cb8194804f 0x127422d875b0ec2) (w 0x193401387690cae 0x1dd40098771006a 0xd61dc82ae804f 0x4d41988457019e)))) (q (q (q (w 0x89c69888a90b66 0x22611182db0c66 0x2354324830b06a1 0x2243be83171942) (w 0x1ddc3168769042e 0x1dec01280130036 0x1dfa044c0270212 0x4dc4a280ad195a)) (q (w 0xd205dc6330572 0x38141248e2908ae 0x16cc2b6857706aa 0x74409881350b62) (w 0x8a428d8d491aba 0x1ddc11186330176 0x4243bd87750036 0x22412e8327004e))) (q (q (w 0xd6009854303ea 0x17b465787610d99 0xd43be80f903c2 0x7d404488d50ea6) (w 0x1dd400d87770a86 0x4c01380070ede 0xbd415d4035804a 0x3b2044c22305f6)) (q (w 0x24a417982f7016e 0x4c410540bb8eaa 0xec12385b101ae 0x122a01dc2cf0d76) (w 0xe9c714848900f6 0x10740e38181154a 0xab4020818f082e 0x1060ff8e190eae)))))) (q (q (q (q (q (w 0xec02080fb03a1 0x22405d87690032 0x18c3ab82f10ada 0x18b401a876b0422) (w 0x1dd400d87770a86 0x1c3b781090ef6 0x660128013004e 0x7c07084fb0985)) (q (w 0x285431682110a86 0x354c506876903fe 0x1df42e78c03083a 0x1dac00c87710022) (w 0x9400d80130236 0x1c18c401f8eee 0x7e012801f004f 0x14343a9812b0091))) (q (q (w 0x1df403f89f711aa 0x1dc401f80110ed2 0x6c3bb83a10026 0x7c01280190af2) (w 0x202c16d8c3e806b 0x322c2e886110c2e 0x2c40aa86451506 0x15e400d83a1044e)) (q (w 0xd41bd8777003e 0x284217403b8032 0x2fac4d5899d076e 0x88c2ab81190b9e) (w 0xfe1bd8025000e 0x2d426b857b0039 0xb6c10086550ca6 0x14cc05982b91866)))) (q (q (q (w 0x1dbc1bd80130a86 0xfc3be807f000e 0x6c00c801f006a 0xec3b480250eee) (w 0x1d3c280809c8027 0x2abc54a4019893a 0x12200dccf519ee 0x132c383401d8a5a)) (q (w 0x7e5d28a71165a 0x1dd401ac5930025 0xfe091801e8077 0x2bca020c1130025) (w 0x308400f4049844a 0xb3401f883a80f7 0x6600c8a2e8113 0x2763b7878b0025))) (q (q (w 0x2c3c43f854715cd 0x2863198d4b09b6 0x262059c1c30ee5 0x284059876f1b8a) (w 0x2d841e9886d0ed2 0x38d41d540999142 0x22c2050c41b09d6 0x1b62059c63306b6)) (q (w 0x85c17e807100f6 0x18b412e8cf5024e 0x9402080110efa 0x1c6203dc7710076) (w 0x8a05dc45b07d2 0x18fa011c8270c86 0x8c32180b5148a 0x1da405d8161104e))))) (q (q (q (q (w 0x4c2de820f00f6 0x1dcc3b883a10002 0x1df2011c77b0236 0x1ee01280110112) (w 0x1ec3b980190139 0x8c3b5803b0af2 0x74200cc7710ef6 0x25ac00c402380ee)) (q (w 0x943b880110efa 0x1dcc0fa856880ef 0x1dac3b8801300ee 0x1de00c864d0cae) (w 0x1dc167853b0131 0x18cc01d80130bf2 0x1dc4008877d0032 0x14344f64019804a))) (q (q (w 0xc0436986770296 0x1bb43b4876b01c2 0x89430a86190d2e 0x77c09280bd016e) (w 0xe40c4818b1c12 0x443be80190266 0x94020800108b6 0x46c3b987710742)) (q (w 0x601a87750ed6 0x904178814b0091 0xb2c3b4833302fa 0x443be8a0d03e6) (w 0x6409980250ee2 0xd43ba80010082 0x52c03f8af28003 0x10cc0d08769044a)))) (q (q (q (w 0x1df400c8001037a 0x9402087710022 0x11f401186d88003 0x21fa00cc025000e) (w 0x27c049805d012a 0x34c383801901a6 0x9400385570152 0x1bac2c4401986f6)) (q (w 0x94003874d0cbe 0x8e36d86f906f6 0x247c39a831500ad 0x3574073857b136a) (w 0xdec012800703a2 0x2c9c4c08680806b 0x52c0aa87691082 0xc5c04180cd095a))) (q (q (w 0x12601d80410002 0x9e4059805d013d 0x155c05480d30032 0x661bd8025000e) (w 0x15e0f483b70665 0x1d0432a85df0e3d 0x8c36d83b501ce 0x8e00c837b006a)) (q (w 0x8ac70c868f1405 0x10cc0f980390c36 0x8c099813f037a 0x1243b582cf00ae) (w 0xec1bd80190efa 0x10400080070632 0x601280130bf2 0x23b2009c42702a5))))))) (q (q (q (q (q (q (w 0x204452f80970526 0x13ac22340199472 0x4c42d882ee8047 0x7446a48d5d09ae) (w 0x10cc30a82b8806b 0x10600086ca8077 0x47c3b640498eee 0x1dd203bc00100af)) (q (w 0x18cc03f859700d2 0x443be80010eda 0x4f43ba4069804a 0x1a408d82110b2e) (w 0x128c03b862d0092 0x1df4000876d0ee6 0x1daa034c0250022 0x166c3ba8a0d0882))) (q (q (w 0x1df403b80010eda 0x270a03dc0250022 0x173c4928cfd15ee 0x1ec3bb85970eea) (w 0x128c3be80690ed2 0x1dc000876d0022 0x31b2034c773004a 0x2bbc1db407b8002)) (q (w 0x2fac03a851f015a 0x103c61c803b0c66 0x1043bb836500da 0x129c03b8771004e) (w 0x1db401280690cb6 0x1ec3ba87730002 0x123c3a4856080eb 0x1b401d818f0a66)))) (q (q (q (w 0x1ec3ba84a706ca 0xb3c3ab80750efa 0x1ddc031811d0ed6 0x196c01b8077004e) (w 0x1dc4000876d0ee6 0x106020802500d2 0x1d43be81f50cc1 0x43b6865b0082)) (q (w 0x10601280690ee6 0x10411382db0e59 0x196c01384a706ca 0x1db43b980690ee2) (w 0x25ac020c0250002 0x18e01280110efa 0xff42258067001d 0xd941eb8065167a))) (q (q (w 0x19624f886718aa 0x13a447c804f0ad5 0x173c14780650ede 0x1df42fc807b0eea) (w 0x1dec03b80490022 0x43b6877100c6 0x42a027c0250082 0x2dc04586350b66)) (q (w 0x22644d88789017a 0x1df403f82db09de 0x9c03d877518a2 0x1240208077004a) (w 0x2d401a4063809e 0x1dbc1b280270a36 0x1db4012804f000e 0x4c12f40358002))))) (q (q (q (q (w 0x6c54a81cb001a 0x314467a8c8b006a 0x106403d877502aa 0x18c3b482270472) (w 0x12402780270076 0x9400080770082 0x3630984008003 0x13ca009c121003d)) (q (w 0x26ba00dc2f902aa 0x7e4346401f880e 0x3541be86a903e6 0x9b41bf822d014e) (w 0x55468c85db114e 0x9617c80ab0bb2 0x116c41c849f1115 0x33427040278002))) (q (q (w 0xd62e782f90b1e 0x297c2468ba509b9 0xbe43bb8773067a 0x1dc4008877d0ed6) (w 0x5745ea403b806e 0x28bc280849d1136 0xdc3b8845b0076 0x4c102403b8002)) (q (w 0x250431e8d670db2 0x4e0d184210b9e 0xec193811b0ee6 0x443be81130eee) (w 0xdc3b880270eda 0x226c28240418ef6 0x1da4024c1e301c6 0x1dec01b87710082)))) (q (q (q (w 0x402440418002 0x127c03581608093 0x1dec3b68b8d1072 0x1e3c08a404f8002) (w 0x2f52031c45b06de 0x3c22d84710f1e 0x19600080c5018e 0x15d2033c0c70759)) (q (w 0x50c0bf8309162e 0x21f430f84730262 0x1dac173887b13ea 0x164c3ba8155004a) (w 0xe8401b85f90b7a 0x1a600080110efa 0x270c066850d1671 0x1dd42e780ff124a))) (q (q (w 0x1ddc008877d08b6 0x1e3c052406d80d2 0xd54496837300c6 0x3644bf407588b6) (w 0x126c184807d022e 0x154c1c9850d023a 0x135c27e816111e2 0x25fa03bc42108b6)) (q (w 0x37c5ed81110a6e 0x226c094830900f2 0x36c03b8ae1018a 0x1d4c036856d00ea) (w 0x1a43bb803b043a 0x1a6000845b0c5a 0x83c17382a10695 0x1b60008769061e)))))) (q (q (q (q (q (w 0x86c01f8423020d 0x1df4036876b0016 0x403487690022 0x1dac033830680db) (w 0x1dd40368777136e 0x1dec03487690012 0x443be8041009e 0xec3b440418002)) (q (w 0x1dcc08d814f0096 0x1dc4027877b0082 0x5ac01bc77b006e 0x106063881a8077) (w 0x12e2d38595034d 0x6d43b980c3145d 0x16843bb804b0efa 0x32dc3b585a70eda))) (q (q (w 0x1dec23f80370ef2 0xdc3bc403b8076 0x12c14688848097 0x217201dc0010076) (w 0x13e2ca8775098e 0x20bc4d4824d0add 0x11743b540678002 0x1dda036c31300d3)) (q (w 0x1dc401b85a1009e 0x1dec02580670ee6 0x20a4340403b8076 0x330c2a985cd09ae) (w 0x1ddc0ff885d0842 0x38f432081230272 0xf843b9803b0efa 0x1dec0258067006e)))) (q (q (q (w 0xb8c59040378002 0x1a6c3bb403b8002 0x12e01b876b0226 0x96c4a780650aed) (w 0x23b445085b1057a 0x13e000803709de 0x37c06c889b0325 0xbc40fa852d098a)) (q (w 0x1ddc4ee877517d6 0x13c3b9849d0226 0x1dc4013804b038a 0x9e0008141006e) (w 0x68a027c0010639 0x13c3bb83670b9e 0x12c0e280f10ee6 0x9e0008037004e))) (q (q (w 0x1dcc24e864b015d 0x17e4408850d109a 0x23ec3b882f9006e 0x2ba025c2f9006e) (w 0xbe401b85f91a26 0x19ec3b6404f8096 0x165c69f83390716 0x204451c87750bae)) (q (w 0x13c3bb81ff17a2 0x18cc3b582f90096 0x1b52025c027006e 0x176c1bf80a71812) (w 0x28e455d826d04ce 0x16c09d404f82aa 0x1b5467b817d0d7a 0x55402782ff1556))))) (q (q (q (q (w 0x2a7c21d80658002 0x1dcc27787870352 0x1b2c2fc83270c66 0x19e3b8875d006e) (w 0x14440668d410ee5 0xdc430c8c2f04d6 0x160c28685b506e6 0x24944d589c31ada)) (q (w 0x18cc0aa8beb0b9e 0x642778a9e80eb 0x23b42fb88f08033 0x6417e86db0046) (w 0x108403781010be2 0x663b680370c66 0x1d8414a845f00c5 0x643b9849d0eb6))) (q (q (w 0x1ddc03a87750b2e 0xdc3b8845b00ce 0x35e42c240198002 0x19141bd81551576) (w 0x168c36585930eea 0x173c1b340238032 0x9a424082ae80c7 0x146431982df045a)) (q (w 0x120c14f813680cf 0x16cc61989451a62 0x18c319881100ce 0x19e1b385d70446) (w 0x60430e870913d5 0x11541dc826504c2 0xbf409b894505be 0x88c1b385d700ce)))) (q (q (q (w 0x18c3ba85970eda 0x12c00c80230eee 0x6601b8633004e 0x1ce437282a90141) (w 0x143c55d83b70bbe 0x347c1bd8a050a26 0x7b4293402382aa 0xdec20640278c16)) (q (w 0x18e02280368097 0x1e1c02f40678ee6 0x27743bb87750842 0xdc3b980570226) (w 0x643be80110ee2 0xb0c67640758ef2 0xccc2e985b511d6 0x80c5ff83a302be))) (q (q (w 0x17ec0b94077884a 0x138c6438d39090a 0x107420b82d513ae 0x11941bd807700be) (w 0x1df400887710a86 0x15c08981a30eee 0x24140cc405f806e 0x27743ba816906f6)) (q (w 0x15c02f876b0226 0x1df4008877100ea 0xaa02fc7790032 0x22bc0798467152a) (w 0x8dc2d5402b82aa 0x284438581ed199a 0x1e4438e407590fe 0x115428786350a9e)))))))) (q (q (q (q (q (q (q (w 0x1e14015841f00ea 0x1dc44cd84ef153e 0x1dd2015c77d0022 0x19c01580758b2e) (w 0x17c3b686cb0eee 0xdc3bc80190ee6 0x17e4011843a8057 0x8e3be80110ee2)) (q (w 0x2a0c35386110d5d 0x10841bd8d1f1a02 0x322c504818080cf 0x16cc0f6814d0776) (w 0x18ac54f802708ce 0x1084072806709de 0xac05880230eee 0x1dc401b84650ee6))) (q (q (w 0x1de400c877d0022 0x34465e402380be 0xecc1b9802f103a 0x1d2c67b8055002a) (w 0x322c3b684a703fe 0x1df4008877102aa 0xdcc4a58cf6802b 0x5a4097881d143a)) (q (w 0x55400a876b0cc2 0x129c3bb87751872 0x1b2c1b28597081e 0x563be80370eda) (w 0x1dc42c985910ee9 0x244411b86d4804f 0x3e43b581ff05e6 0x2aec2e685d30c22)))) (q (q (q (w 0xdec02586451506 0x443b883a10af2 0x16cc37b80e88057 0x300c6ed80a310ea) (w 0x244202ac2f30be2 0x19e38586d50c6a 0x8dc0c880ef10fd 0x15420e841700ce)) (q (w 0xb5469f82f705e6 0xac2a1846503fe 0x1de43be80110ee2 0x1dac299824e80ab) (w 0x1d4c015877500aa 0x540138777043a 0x1df4008805f0046 0x400c80370ef2))) (q (q (w 0x5600080408023 0x226a00cc0490ed1 0x141403f827b02ca 0x401b876903c6) (w 0xfe436786528047 0x267438a8617126a 0x207c1bd8a030066 0x3343ba82bd1136)) (q (w 0x240f181b70a0a 0x15c01b87690046 0x6600080190ee2 0x401b82a10099) (w 0x1fc4d982528047 0x1da411980231312 0x23c0008771006e 0x1da2011c0110ee2))))) (q (q (q (q (w 0x1c8c21840278022 0x262400780510086 0x234a015c2b10542 0x1df44c487450e8e) (w 0x1dac07882a10ece 0x9c1198773008a 0x401b80230022 0x1e0c61c802a8067)) (q (w 0xd9420784a70eee 0x19343b686cb00fe 0x41198019006e 0x34c573887e8057) (w 0xdec2c580a90aae 0x9f40a584ac8083 0x2c1b480410efa 0x106000807f0466))) (q (q (w 0xfec3bb81f50e4d 0xa8446d80438efa 0x1dd42a180410ed6 0x27a020c0010012) (w 0xb54017865509ee 0x4326876b0562 0xa844f88042805f 0x11542c2814b005e)) (q (w 0x267438a83f90c2e 0x104066881f1406 0x150c015877506f6 0x9c00482330066) (w 0x4400c803708ca 0xa2008c0010046 0x4034401997b2 0x2f443bb40238022)))) (q (q (q (w 0x1dca013c7690eea 0x8c1f08037117a 0x62011c0110b42 0x169c01181e501d6) (w 0x11945568771002a 0xf8400840158022 0x8e25d87768033 0x47409583f10ea5)) (q (w 0x545e78773030e 0xa600880370032 0x9a015c5a70021 0xdc31980110b2a) (w 0x168400840278052 0x14943ef819e8053 0x18c3b987770efa 0x9c0148011006e))) (q (q (w 0x1dcc0148022804f 0x119401384a90626 0x1da4008862d006e 0x18b4232806c8047) (w 0x12b2013c0010022 0x131c3be876b062e 0x1ddc00c8155004e 0x4400a886b0052)) (q (w 0x12a403440278046 0xbe00080110ee6 0xba019c02b0f71 0x8e3b48023004e) (w 0x9e06b8961001d 0x95c119832310b2 0x9c12a402f8002 0xbc0ab40278292)))))) (q (q (q (q (q (w 0x5403180270b2a 0x8cc4c480290056 0x4011801104ae 0xce4178833e804f) (w 0x1ddc0ff80010016 0xa412b82331312 0x401180190022 0xae5de87f28033)) (q (w 0xdc01983fb0f91 0xa40158015010a 0x97401382570032 0x5600080110046) (w 0x262400a8b8104a9 0x4401182570466 0x95c4c4802f0002 0x400880230466))) (q (q (w 0x297c09186be8023 0x1ddc001877d05f2 0x44c3bc87690ede 0x86c00f40158022) (w 0x48c01f8ba514e2 0xf1c40a86748033 0x154c28b8b2d06fa 0x25345c384230582)) (q (w 0x48c19a821b09d2 0x1dbc001877d05f2 0x442fc87790ed2 0x7fc45f401f802a) (w 0xc00a87770efa 0x1de43b4801f0022 0x247c1cd8220802b 0x23b40d4851101fa)))) (q (q (q (w 0xc143b680f7107a 0x443bd86330ede 0x19c41d3854a803f 0x354666826d081a) (w 0x16c117868d0d52 0x55401c817f0886 0x21ec3ba84d7107a 0xb9c3c985930262)) (q (w 0x7c3b7876d0ed6 0x44001877d0b46 0x43b481130bf2 0x8e1168ca4803f) (w 0x9e574822f10e5 0x6b40aa80ff0886 0x2e40184029907a 0x4c3b6402b88de))) (q (q (w 0xc3be8769023e 0x4400a801f0eee 0xbe00880468027 0x1bf4574822f0d19) (w 0xf430b838508d6 0x3fc4e185830a2e 0x1d42e78155124a 0x1ddc3be83a1005e)) (q (w 0x1dbc0018769003e 0x1a8423340318022 0xa441e851107a2 0x19740c188ed0be2) (w 0x10843bd83050c66 0x443b7876d00de 0x27f401180168067 0x19c438886ab03ee))))) (q (q (q (q (w 0x1c1c38585b10cda 0xd541ab85771946 0x15b43d081470056 0x23c43ba850d0a22) (w 0x19340178029107a 0x12d43b684210066 0x1dbc3bb80130062 0x44001877d003e)) (q (w 0x543b887690a86 0x5da009c7790002 0x4e3bc80130022 0x4a00ac0110edd) (w 0x227c1f040178e02 0x7e009801705f2 0x1df42108c070101 0x1dc400f85a70eda))) (q (q (w 0x54009877b04e2 0x169c009401f802e 0x5c481876c8047 0x5400f802309ce) (w 0x1ac5f4808c803f 0x48c00f40238a7e 0x1c450e8608803f 0x1dec71e85cf07c2)) (q (w 0x1db4210828d0bf2 0x4435876b0b4e 0x169c3b684211256 0xa44ab8c208053) (w 0x7c000876b051a 0x1da400b8013002a 0x5e00082328027 0x219200fc0010285)))) (q (q (q (w 0x440740298002 0xbe00081ae8057 0x2522018c001119d 0x43a140338002) (w 0xe60008960806f 0x52201ec00112f9 0x4004403f8002 0x106000844e8013)) (q (w 0x1cfa021c0010ecd 0x412b40458002 0x1260008206808f 0x2a026c00104a9) (w 0x40f1400b8002 0x156000845c80a3 0x141202bc001036d 0xbe401640018002))) (q (q (w 0x128c012876c805b 0x14c08d876b0036 0x1dec00980110ee6 0x6e1c8801504e2) (w 0x1dcc02981050ef9 0x6c3bd80130022 0x5ec5cd401b8eee 0x186c11683b0804b)) (q (w 0x229c29d83710196 0x18cc0aa8d1905f2 0x25454f869880bf 0x15d447681a913f6) (w 0x104c22284d70ea6 0x14b44e8876d0ac6 0x1df431981f50882 0x16843bc80110006))))))) (q (q (q (q (q (q (w 0x137c0d440638ee6 0x8b464681d7009e 0x18cc0aa82670c36 0x1740f38180809f) (w 0x6a415e8065069e 0xbf40fa817b1142 0x128c3b6804f05e2 0x18cc02f876b00c6)) (q (w 0x16843bc80030efa 0x5400d801108fe 0x44c009877302aa 0x9600880248037) (w 0x6c3b8800712e9 0x1dca003c777002a 0x1c21d401b8026 0x3d423540078eee))) (q (q (w 0x1e0038768809f 0xfcc30b804f0af9 0x24944e18583097e 0xd43ba404f8b9e) (w 0x14003876b0946 0x383423440358036 0x10741ab87310c06 0xddc0ac887f0d2a)) (q (w 0x35dc1b186130c72 0x18f417c81fb1046 0x143b6876b0b9e 0x1c3bd80350036) (w 0x277401ac775002a 0x1840878a2c80bf 0x5ec45082bd0692 0xa45f582f103ea)))) (q (q (q (w 0x173c5ef89cb0ed6 0x17e400980110eea 0x277408f800700be 0x11ac006809a8053) (w 0x9aa006c0730b76 0x161c30c837315e2 0x3202fc52d0b06 0x36b401682c105a2)) (q (w 0x44636876f1a7e 0x7fc17c80350026 0x1daa006c029000e 0x3400d877b000a) (w 0x173c251805e800b 0x363ba876d02aa 0x28e440885d50685 0x6c0068028805b))) (q (q (w 0x56c013400d800e 0x5542e780ff009e 0x4c00680150eea 0x36014800708fe) (w 0x17f44c8402798da 0x75c2e68d5b0bf6 0x18cc4a28a391022 0x16402d83be806b)) (q (w 0xb40eb80350972 0x197431988110122 0xd6405f846e805b 0x1240438696806b) (w 0x1b6438689fd006a 0x13d432887850db6 0x18cc01682fd05fe 0x9c00a847f0af2))))) (q (q (q (q (w 0xa4009800d0ada 0x52002c007000a 0x363bc8005041a 0x32013c76d0b4e) (w 0x34d4435402987c2 0x9c014800d0ee2 0x1df2002c007000a 0xe3bc80110006)) (q (w 0x9e1f0800d800a 0x1df2014c05d19ed 0x5140074005800a 0x118c42b84030a16) (w 0x169c249803d0046 0x14292810d0a56 0x165400385f90022 0x6e006801b094a))) (q (q (w 0x17241ee8a410119 0x159400f850b077a 0x1d4c0958caf054a 0x1dac29981ff0052) (w 0x1db402580cd02d2 0x14942d3877500a6 0x443b98771000a 0x9c00385f90026)) (q (w 0x1da400d800d0b2a 0x5c03f816c800b 0x1dc2003c00500a2 0xcc018400d932e) (w 0x15c028877b01c2 0x1ab4003c007000a 0x2d40064013802a 0x4c00a80070002)))) (q (q (q (w 0xf2a000c00500a2 0x354c3048a15033a 0x7fc00588ff0436 0x1e2e78001000a) (w 0x1dcc3b680210031 0x243ba8001097a 0xda006c003000a 0x23642f583ff0c42)) (q (w 0x1d4c22286f10c1e 0x4e29681e703fa 0x2364310855d092d 0xbc443d89f5003a) (w 0x4c19d8339057a 0x24000800b01c2 0x168c01d85bd000a 0x3600687770ef6))) (q (q (w 0x1400480070ee9 0xa003c003001a 0x28a2001c007004a 0x10401981710022) (w 0x2407080078056 0x1400180470002 0x2400340038ee2 0x1e00280470002)) (q (w 0xc006c1030029 0x4e3bb85a10007 0x35c0078a4f005d 0x7fc005800701ba) (w 0x4c00280030002 0x1dc4022876a8007 0x1e0018005001a 0x443dd80450fb1)))))) (q (q (q (w 0x1daa005c003000a 0x286c01740038006 0x6340058b810d5a 0x5c0038003009a) (w 0x12bc02a400b800a 0x2e3c2ac81da801b 0x10c1a38ba10fde 0x5c023827502e2)) (q (w 0xfc01c80010012 0x2c00280070006 0x2c0c6800c8017 0x1c00280170022) (w 0x12bc5d0400b8006 0xc00380050022 0x74c513800b08fe 0x10c01c827502e2))) (w 0x1c0238003007e 0x1400b80090002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h78 h79 h114 h116 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3918 u12 12) u76 76) u78 78)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4162,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1201,(R u101 Z1986 101),Z2875⟩,⟨(R u79 Z343 79),Z1422,Z2183,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u14 Z690 14),(R Z1574 u15 15),Z2367,Z3647⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1782,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4018⟩⟩,⟨⟨(R u65 Z62 65),Z1233,Z2028,(R u121 Z2940 121)⟩,⟨(R u1 Z408 1),(R u21 Z1456 21),Z2252,Z3359⟩,⟨(R u14 Z792 14),Z1597,(R Z2408 u15 15),Z3755⟩,⟨(R u21 Z1080 21),Z1818,(R u116 (R u114 Z2684 114) 116),Z4048⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2054,(R u121 Z3132 121)⟩,⟨(R u14 Z478 14),(R u14 Z1503 14),(R u37 Z2290 37),Z3495⟩,⟨(R u114 Z924 114),Z1638,(R u79 Z2428 79),Z3825⟩,⟨(R u21 Z1130 21),(R u101 Z1895 101),Z2794,Z4072⟩⟩,⟨⟨(R Z163 u12 12),Z1353,(R u121 Z2102 121),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u79 Z557 79),Z1530,(R u14 Z2336 14),Z3550⟩,⟨(R Z962 u17 17),Z1749,Z2483,Z3915⟩,⟨(R u85 Z1170 85),(R u101 Z1938 101),(R Z2832 u53 53),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4166,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1213,(R u101 Z1996 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z370,Z1429,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u79 Z757 79),(R u79 Z1582 79),(R Z2379 u78 78),Z3663⟩,⟨(R u21 Z1044 21),(R Z1791 u33 33),(R u116 Z2626 116),Z4024⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1242 57),Z2034,(R u121 Z2944 121)⟩,⟨(R Z429 u137 137),(R u21 Z1467 21),Z2261,Z3424⟩,⟨(R u79 Z811 79),Z1608,Z2413,Z3767⟩,⟨(R u21 Z1085 21),Z1831,(R u116 (R u114 Z2688 114) 116),Z4054⟩⟩,⟨⟨(R u65 Z126 65),Z1320,Z2062,(R u121 Z3144 121)⟩,⟨(R (R Z506 u76 76) u78 78),(R u14 Z1510 14),(R u101 Z2304 101),Z3501⟩,⟨(R Z930 u81 81),Z1653,Z2444,Z3867⟩,⟨(R u21 Z1141 21),(R u37 Z1907 37),(R u114 Z2798 114),Z4078⟩⟩,⟨⟨Z186,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u79 Z657 79),Z1541,(R u14 Z2342 14),Z3608⟩,⟨Z979,(R u114 Z1754 114),(R Z2487 u128 128),(R (R Z3924 u12 12) u76 76)⟩,⟨Z1187,Z1957,Z2841,Z4126⟩⟩⟩,⟨⟨⟨Z35,Z1219,Z2009,(R u57 Z2923 57)⟩,⟨(R Z377 u136 136),Z1438,Z2214,Z3321⟩,⟨(R u79 Z771 79),Z1586,Z2385,Z3670⟩,⟨(R u85 Z1060 85),Z1800,(R Z2646 u123 123),Z4032⟩⟩,⟨⟨Z87,(R Z1256 u17 17),Z2044,Z3105⟩,⟨(R u65 Z450 65),(R u85 Z1482 85),(R Z2273 u76 76),Z3445⟩,⟨Z883,(R (R Z1627 u28 28) u160 160),(R u79 Z2417 79),Z3810⟩,⟨(R u85 Z1105 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2753,Z4061⟩⟩,⟨⟨(R u65 Z130 65),Z1331,(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z532,(R u14 Z1514 14),(R u101 Z2320 101),Z3517⟩,⟨Z943,(R Z1657 u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3872⟩,⟨(R Z1154 u151 151),(R u37 Z1912 37),Z2812,Z4107⟩⟩,⟨⟨(R Z270 u5 5),Z1375,Z2158,Z3231⟩,⟨(R u14 Z674 14),Z1553,Z2346,Z3613⟩,⟨(R Z985 u81 81),(R Z1760 u97 97),(R u116 (R u114 Z2580 114) 116),(R (R Z3930 u12 12) u76 76)⟩,⟨Z1192,(R u37 Z1961 37),Z2851,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1226,Z2019,(R u57 Z2927 57)⟩,⟨Z403,(R Z1446 u76 76),(R Z2221 u123 123),Z3327⟩,⟨(R u79 Z775 79),(R u79 Z1591 79),Z2394,Z3704⟩,⟨Z1076,Z1811,(R u116 (R u114 Z2677 114) 116),Z4038⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),Z2048,(R u57 Z3117 57)⟩,⟨(R u14 Z466 14),(R u85 Z1493 85),(R u37 Z2278 37),Z3488⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2424 79),Z3820⟩,⟨(R u85 Z1110 85),(R u37 Z1879 37),(R (R Z2776 u50 50) u53 53),Z4067⟩⟩,⟨⟨Z151,(R Z1339 u122 122),(R Z2086 u33 33),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),Z1518,Z2330,Z3524⟩,⟨Z954,Z1727,Z2468,Z3903⟩,⟨(R u85 Z1159 85),(R u101 Z1933 101),Z2823,Z4114⟩⟩,⟨⟨(R u79 Z331 79),(R Z1391 u123 123),(R Z2167 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z683 14),Z1560,Z2356,Z3641⟩,⟨Z995,Z1772,Z2594,(R (R Z3937 u12 12) u76 76)⟩,⟨Z1196,(R u37 Z1972 37),Z2859,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4163,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1202,(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z346 79),Z1424,Z2188,(R (R Z3260 u123 123) u128 128)⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1577 u15 15),Z2369,Z3649⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1785,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4019⟩⟩,⟨⟨(R u65 Z63 65),Z1234,Z2029,(R u121 Z2941 121)⟩,⟨(R u1 Z414 1),(R u21 Z1458 21),Z2254,Z3372⟩,⟨(R u14 Z793 14),(R u79 Z1598 79),Z2409,Z3756⟩,⟨(R u21 Z1081 21),Z1819,(R u116 (R u114 Z2685 114) 116),Z4049⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2055,(R u121 Z3137 121)⟩,⟨Z479,Z1504,(R u37 Z2291 37),Z3496⟩,⟨(R u114 Z927 114),Z1643,Z2435,Z3854⟩,⟨(R u21 Z1131 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2795,Z4075⟩⟩,⟨⟨(R Z165 u12 12),Z1355,(R u121 Z2106 121),(R (R Z3206 u122 122) u128 128)⟩,⟨Z558,Z1533,(R u14 Z2339 14),Z3551⟩,⟨Z967,(R u114 Z1750 114),(R Z2484 u128 128),Z3917⟩,⟨(R u85 Z1171 85),(R u101 Z1939 101),Z2837,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1214,(R u101 Z1997 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z374 u136 136),Z1431,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u79 Z762 79),Z1583,(R Z2380 u78 78),Z3665⟩,⟨(R u21 Z1046 21),Z1796,(R u116 Z2627 116),Z4027⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1245 57),Z2035,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z434 65),(R Z1470 u157 157),Z2263,Z3425⟩,⟨(R u79 Z812 79),Z1609,Z2414,Z3769⟩,⟨(R Z1102 u150 150),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u116 (R u114 Z2689 114) 116),Z4055⟩⟩,⟨⟨(R u65 Z127 65),Z1325,Z2063,(R Z3155 u117 117)⟩,⟨(R (R Z507 u76 76) u78 78),Z1511,(R u101 Z2310 101),Z3503⟩,⟨Z936,(R Z1654 u128 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u21 Z1142 21),(R u37 Z1908 37),(R Z2803 u117 117),Z4103⟩⟩,⟨⟨(R Z191 u76 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3211⟩,⟨(R u79 Z660 79),Z1544,Z2343,Z3610⟩,⟨Z980,(R u114 Z1755 114),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z3925 u12 12) u76 76)⟩,⟨Z1188,Z1958,Z2842,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1222,Z2011,(R u57 Z2924 57)⟩,⟨Z400,(R Z1441 u76 76),(R Z2217 u123 123),Z3322⟩,⟨(R u79 Z772 79),(R u79 Z1587 79),Z2387,Z3689⟩,⟨(R u85 Z1062 85),Z1808,(R u116 (R u114 Z2674 114) 116),Z4033⟩⟩,⟨⟨Z88,(R u121 Z1265 121),Z2045,(R u57 Z3106 57)⟩,⟨Z455,(R u85 Z1487 85),(R Z2274 u76 76),Z3446⟩,⟨Z894,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2418 79),Z3813⟩,⟨(R u85 Z1106 85),Z1866,Z2767,Z4062⟩⟩,⟨⟨Z139,(R Z1336 u122 122),(R u57 Z2074 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z533 u12 12) u15 15),Z1515,(R u101 Z2322 101),Z3519⟩,⟨Z944,(R Z1658 u128 128),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u85 Z1156 85),(R u37 Z1913 37),Z2813,Z4110⟩⟩,⟨⟨Z285,Z1381,Z2161,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z677 14),Z1554,(R u14 Z2347 14),Z3632⟩,⟨Z989,Z1765,(R u116 (R u114 Z2583 114) 116),(R (R Z3931 u12 12) u76 76)⟩,⟨Z1193,(R u37 Z1969 37),Z2852,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1228,Z2022,(R u57 Z2928 57)⟩,⟨Z404,Z1447,(R Z2222 u123 123),Z3328⟩,⟨(R u79 Z776 79),Z1592,Z2399,Z3752⟩,⟨(R u21 Z1077 21),(R Z1813 u97 97),(R u116 Z2679 116),Z4041⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),Z2050,(R u57 Z3118 57)⟩,⟨Z469,Z1496,(R u37 Z2281 37),Z3489⟩,⟨(R (R Z908 u17 17) u50 50),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2425,Z3821⟩,⟨(R u85 Z1111 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2778 u50 50) u53 53),Z4068⟩⟩,⟨⟨Z157,(R Z1340 u122 122),(R u121 Z2093 121),Z3192⟩,⟨Z554,(R u14 Z1519 14),Z2332,Z3525⟩,⟨Z956,Z1730,Z2472,Z3907⟩,⟨(R u85 Z1166 85),(R u101 Z1934 101),Z2824,Z4115⟩⟩,⟨⟨(R u79 Z334 79),(R Z1392 u123 123),(R Z2168 u122 122),Z3251⟩,⟨(R u14 Z684 14),Z1562,Z2358,Z3642⟩,⟨Z1001,Z1773,Z2606,(R (R Z3938 u12 12) u76 76)⟩,⟨Z1197,(R u37 Z1974 37),Z2862,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4164,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1203,(R u101 Z1988 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z349 u69 69),Z1425,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1579 u15 15),Z2372,Z3651⟩,⟨(R u116 Z1030 116),(R Z1787 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4022⟩⟩,⟨⟨(R u65 Z64 65),Z1235,Z2030,(R u121 Z2942 121)⟩,⟨(R u1 Z417 1),(R u21 Z1461 21),Z2255,Z3384⟩,⟨Z797,(R u79 Z1599 79),Z2411,Z3757⟩,⟨(R u21 Z1082 21),Z1822,(R u116 (R u114 Z2686 114) 116),Z4050⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2057,(R u121 Z3138 121)⟩,⟨Z495,(R u14 Z1506 14),(R u37 Z2296 37),Z3498⟩,⟨(R u114 Z928 114),Z1644,Z2437,Z3865⟩,⟨(R u21 Z1133 21),Z1905,(R u114 Z2796 114),Z4076⟩⟩,⟨⟨Z174,Z1358,Z2117,(R (R Z3207 u122 122) u128 128)⟩,⟨(R Z562 u76 76),Z1537,Z2340,Z3559⟩,⟨Z970,(R u114 Z1752 114),(R Z2485 u128 128),(R (R Z3922 u12 12) u76 76)⟩,⟨Z1180,(R u101 Z1940 101),Z2839,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1216,(R u101 Z1998 101),(R u116 Z2897 116)⟩,⟨(R Z375 u136 136),Z1433,Z2205,Z3319⟩,⟨(R u79 Z767 79),Z1584,Z2382,Z3666⟩,⟨(R u21 Z1050 21),Z1798,(R u116 Z2630 116),Z4030⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),Z2042,Z3052⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2266,Z3427⟩,⟨(R u79 Z813 79),Z1614,(R u79 Z2415 79),Z3773⟩,⟨(R u85 Z1103 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u116 Z2692 116),Z4056⟩⟩,⟨⟨(R u65 Z128 65),Z1326,Z2064,Z3158⟩,⟨Z512,(R u14 Z1512 14),(R u101 Z2311 101),Z3505⟩,⟨Z941,(R Z1655 u128 128),(R (R Z2457 u44 44) u176 176),Z3870⟩,⟨(R u21 Z1143 21),(R u37 Z1910 37),Z2806,Z4104⟩⟩,⟨⟨(R Z192 u76 76),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3225⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1547 u78 78),(R u14 Z2344 14),Z3611⟩,⟨Z981,(R u114 Z1757 114),(R u121 (R u114 Z2516 114) 121),(R (R Z3928 u12 12) u76 76)⟩,⟨Z1189,(R u37 Z1959 37),Z2849,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1223,Z2016,(R u57 Z2925 57)⟩,⟨Z401,(R Z1444 u76 76),(R Z2219 u123 123),Z3323⟩,⟨(R u79 Z773 79),Z1588,Z2388,Z3690⟩,⟨(R u85 Z1066 85),Z1809,(R u116 (R u114 Z2675 114) 116),Z4034⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),Z2046,(R u57 Z3111 57)⟩,⟨Z459,(R u85 Z1488 85),(R Z2275 u76 76),Z3470⟩,⟨Z897,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2420,Z3816⟩,⟨(R u85 Z1107 85),(R u37 Z1873 37),Z2768,Z4063⟩⟩,⟨⟨Z141,(R Z1337 u122 122),(R u57 Z2076 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z534 u12 12) u15 15),(R u14 Z1516 14),Z2325,Z3521⟩,⟨Z945,Z1712,Z2462,Z3900⟩,⟨(R u85 Z1157 85),(R Z1931 u166 166),Z2814,Z4111⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1389 u123 123),(R Z2164 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z681 14),Z1557,(R u14 Z2348 14),Z3635⟩,⟨Z990,Z1770,(R u114 Z2586 114),(R (R Z3933 u12 12) u76 76)⟩,⟨Z1194,(R u37 Z1970 37),(R Z2855 u117 117),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1230,Z2023,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z405,(R u21 Z1449 21),Z2250,Z3351⟩,⟨Z777,(R u79 Z1595 79),(R Z2404 u15 15),Z3753⟩,⟨(R u21 Z1078 21),(R Z1814 u97 97),(R u116 Z2680 116),Z4043⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2051,(R u57 Z3124 57)⟩,⟨(R u14 Z476 14),Z1500,(R u37 Z2284 37),Z3491⟩,⟨Z920,Z1633,(R u79 Z2426 79),Z3823⟩,⟨Z1128,(R u101 Z1889 101),(R u114 Z2790 114),Z4069⟩⟩,⟨⟨Z160,Z1341,(R u121 Z2096 121),Z3193⟩,⟨(R u79 Z555 79),(R u14 Z1520 14),(R u14 Z2333 14),Z3545⟩,⟨(R Z957 u17 17),(R (R Z1735 u33 33) u50 50),Z2474,Z3908⟩,⟨(R u85 Z1167 85),(R u101 Z1936 101),(R Z2829 u53 53),Z4117⟩⟩,⟨⟨(R u79 Z335 79),(R Z1393 u123 123),(R Z2169 u122 122),Z3257⟩,⟨(R u14 Z687 14),Z1566,Z2361,Z3644⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1774,Z2610,(R (R Z3939 u12 12) u76 76)⟩,⟨Z1199,(R Z1983 u167 167),Z2863,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4165,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1206,(R u101 Z1995 101),(R (R Z2882 u52 52) u184 184)⟩,⟨Z353,Z1427,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨(R u79 Z751 79),Z1580,(R Z2377 u78 78),Z3661⟩,⟨Z1036,(R Z1788 u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4023⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1239 57),Z2031,(R u121 Z2943 121)⟩,⟨(R u1 Z420 1),(R u21 Z1462 21),Z2260,Z3385⟩,⟨(R (R Z802 u12 12) u15 15),Z1606,(R u79 Z2412 79),Z3765⟩,⟨(R u21 Z1083 21),Z1825,(R u116 (R u114 Z2687 114) 116),Z4053⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2060,(R u121 Z3143 121)⟩,⟨Z505,Z1507,(R Z2299 u173 173),Z3500⟩,⟨(R u114 Z929 114),Z1646,Z2439,Z3866⟩,⟨(R u21 Z1140 21),(R u37 Z1906 37),(R u114 Z2797 114),Z4077⟩⟩,⟨⟨Z180,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2135,(R Z3209 u122 122)⟩,⟨(R (R Z644 u5 5) u15 15),Z1539,Z2341,Z3560⟩,⟨Z971,Z1753,(R Z2486 u128 128),(R (R Z3923 u12 12) u76 76)⟩,⟨Z1182,(R u101 Z1941 101),Z2840,Z4124⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1217,(R u101 Z2000 101),(R Z2909 u128 128)⟩,⟨(R Z376 u136 136),Z1435,Z2211,Z3320⟩,⟨(R u79 Z769 79),(R u79 Z1585 79),Z2383,Z3668⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1799,Z2639,Z4031⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1251 57),Z2043,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),(R Z2271 u76 76),Z3430⟩,⟨Z823,Z1620,Z2416,Z3774⟩,⟨(R u85 Z1104 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u116 Z2698 116),Z4058⟩⟩,⟨⟨(R u65 Z129 65),Z1328,(R u57 Z2067 57),Z3178⟩,⟨Z528,Z1513,(R u101 Z2316 101),Z3506⟩,⟨Z942,(R Z1656 u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3871⟩,⟨(R u21 Z1144 21),(R u37 Z1911 37),Z2811,Z4105⟩⟩,⟨⟨(R Z193 u76 76),Z1373,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3227⟩,⟨(R u14 Z672 14),(R Z1550 u78 78),(R u14 Z2345 14),Z3612⟩,⟨Z982,(R u114 Z1758 114),(R u116 (R u114 Z2579 114) 116),(R (R Z3929 u12 12) u76 76)⟩,⟨Z1191,(R u37 Z1960 37),Z2850,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1225,Z2017,(R u57 Z2926 57)⟩,⟨Z402,(R Z1445 u76 76),(R Z2220 u123 123),Z3325⟩,⟨(R u79 Z774 79),(R u79 Z1589 79),Z2390,Z3694⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1810,(R u116 (R u114 Z2676 114) 116),Z4035⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),Z2047,(R u57 Z3112 57)⟩,⟨(R u14 Z465 14),(R u85 Z1490 85),Z2276,Z3471⟩,⟨Z900,(R (R Z1630 u64 64) u160 160),(R u79 Z2421 79),Z3817⟩,⟨(R u85 Z1108 85),(R u37 Z1875 37),Z2769,Z4064⟩⟩,⟨⟨Z147,(R Z1338 u122 122),(R u57 Z2080 57),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z550 79),(R u14 Z1517 14),Z2329,Z3522⟩,⟨Z946,Z1723,Z2466,Z3902⟩,⟨(R u85 Z1158 85),(R u101 Z1932 101),Z2815,Z4113⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1390 u123 123),(R Z2166 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z682 14),Z1558,(R u14 Z2349 14),Z3639⟩,⟨Z992,Z1771,(R (R u114 Z2592 114) u122 122),(R (R Z3936 u12 12) u76 76)⟩,⟨Z1195,(R u37 Z1971 37),(R Z2856 u117 117),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1231,Z2025,(R u121 Z2939 121)⟩,⟨Z406,(R u21 Z1452 21),Z2251,Z3352⟩,⟨(R u14 Z791 14),(R u79 Z1596 79),(R Z2406 u15 15),Z3754⟩,⟨(R u21 Z1079 21),(R Z1815 u97 97),(R u116 Z2683 116),Z4046⟩⟩,⟨⟨(R u1 Z104 1),Z1305,Z2052,(R Z3129 u53 53)⟩,⟨(R u14 Z477 14),Z1501,(R u37 Z2287 37),Z3493⟩,⟨Z923,Z1637,(R u79 Z2427 79),Z3824⟩,⟨Z1129,(R u101 Z1891 101),Z2793,Z4070⟩⟩,⟨⟨(R Z162 u12 12),Z1352,(R u121 Z2100 121),Z3204⟩,⟨(R u79 Z556 79),Z1527,Z2335,Z3546⟩,⟨(R Z959 u17 17),(R (R Z1737 u33 33) u50 50),(R Z2482 u128 128),Z3914⟩,⟨(R u85 Z1168 85),(R u101 Z1937 101),(R Z2830 u53 53),Z4120⟩⟩,⟨⟨Z336,Z1421,Z2170,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u14 Z688 14),Z1571,Z2366,Z3645⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1775,Z2613,Z4017⟩,⟨Z1200,(R u101 Z1985 101),Z2869,Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
