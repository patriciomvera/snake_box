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
private def s2613987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 57349) (lf 57349)) (lf 4228259887) (lf 119310502125765) (lf 495453140528414758)) (node (node (lf 112161729912964) (lf 105565196386356) (lf 112161729912964) (lf 112161729912964)) (lf 33538661720085) (lf 44535388905489) (lf 69826438291503)) (node (lf 12550627475) (lf 8254873627) (lf 51682885550102) (lf 68726792364093)) (node (lf 100617059377319) (lf 35738356162593) (lf 1008927827197329612) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 1794253) (lf 62129454243881)) (node (node (lf 7674638256168252850316) (lf 139650191573046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 828761849185206420) (lf 114912724066449) (lf 1974385)) (node (lf 10805764239) (lf 68723570860085) (lf 136904298930391) (lf 69827243532351)) (node (lf 26940786647049) (lf 1459212463857246212) (lf 15101321435) (lf 3195173))) (node (node (node (lf 2617434119) (lf 92368640737296) (lf 2617434119) (lf 2617434119)) (lf 62126769446929) (lf 14832738501) (lf 136904835915945)) (node (node (lf 14161207443) (lf 138551887888456) (lf 14161207443) (lf 14161207443)) (lf 105015777091735) (lf 14698586323) (lf 1007699)) (node (lf 12953329809) (lf 139101174472885) (lf 14967087323) (lf 17114833137)) (node (lf 8560118009301034107016) (lf 56629748359175) (lf 53332689952801) (lf 3326251))) (node (node (node (lf 40134925950981) (lf 2031736) (lf 40134925950981) (lf 40134925950981)) (lf 8855301943827363070096) (lf 14027448519) (lf 1639378441399271468)) (node (node (lf 116560313360530) (lf 136354475212896) (lf 116560313360530) (lf 116560313360530)) (lf 106115288703145) (lf 121510599237829) (lf 2056315)) (node (lf 12148121765) (lf 12953575611) (lf 6510321749) (lf 16712081601)) (node (lf 7315234853) (lf 963883583378350214) (lf 23757373539) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 119310502109321) (lf 131407277777063)) (node (node (lf 13892722831) (lf 131953475846196) (lf 13892722831) (lf 13892722831)) (lf 32988905898004) (lf 62127843385361) (lf 140203907735783)) (node (lf 4093911067) (lf 16845873339) (lf 119311441649815) (lf 563017030879117372)) (node (lf 127005875314855) (lf 35738289143840) (lf 1826911) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (lf 26941189333009) (lf 5436448837) (lf 66528037642313)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 34638307680295) (lf 8855446076609906966728) (lf 62129722499121)) (node (lf 855771900466610318) (lf 68723839311925) (lf 136903762026697) (lf 69827176415294)) (node (lf 468396903785332744) (lf 117111478853765) (lf 15101321423) (lf 3326245))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 14832738445) (lf 16175145129)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 14698569875) (lf 679987)) (node (lf 29140078370853) (lf 1564735) (lf 14698569883) (lf 17114800353)) (node (lf 163831125229612) (lf 12027736546106405347334) (lf 53332622934048) (lf 3277107))) (node (node (node (lf 92918464454791) (lf 100066832859176) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 16040714439) (lf 139104396091565)) (node (node (lf 47832446984199) (lf 136354877866086) (lf 47832446984199) (lf 47832446984199)) (lf 864792845495992488) (lf 990910679573217428) (lf 8523833435)) (node (lf 1368103) (lf 12953575599) (lf 68725718556749) (lf 1144052860462039232)) (node (lf 11879686309) (lf 1646665) (lf 15906414757) (lf 3227975)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 8560262138234951729288) (lf 1071984270166999238)) (node (node (lf 44532435656713) (lf 105565330604086) (lf 44532435656713) (lf 44532435656713)) (lf 103915996995733) (lf 101553901350691461298487312) (lf 140203907735727)) (node (lf 4093911061) (lf 12550824091) (lf 999917878962176150) (lf 139105067180253)) (node (lf 127005875298439) (lf 12953559201) (lf 69825498701911) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3162491) (lf 11074183301) (lf 11074183301)) (lf 35737416605737) (lf 7315497029) (lf 16175145191)) (node (node (lf 3422740499) (lf 138551351017536) (lf 3422740499) (lf 3422740499)) (lf 34088551858214) (lf 1728595) (lf 508967238012370992)) (node (lf 999903581619536014) (lf 4094074925) (lf 1117015867454554312) (lf 17114816703)) (node (lf 92919941079177) (lf 14295801989) (lf 17114587355) (lf 3260711))) (node (node (node (lf 13355835527) (lf 1490998) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 6376005711) (lf 132506789159081)) (node (node (lf 3556941829) (lf 139652204838996) (lf 3556941829) (lf 3556941829)) (lf 855785096552431766) (lf 50583239802948) (lf 2056371)) (node (lf 1315079681447600132) (lf 69823350956087) (lf 53332555817045) (lf 17114603713)) (node (lf 12483674284) (lf 113812943986823) (lf 15101305049) (lf 3244351))) (node (node (node (lf 110510650499205) (lf 117659019165736) (lf 110510650499205) (lf 110510650499205)) (lf 12282405043) (lf 8781650092566125265038) (lf 1135039063399170220)) (node (node (lf 14429642899) (lf 138554572243056) (lf 14429642899) (lf 14429642899)) (lf 1116998273120764072) (lf 1761367) (lf 17114833147)) (node (lf 30239321546759) (lf 17114325179) (lf 105181121531399715726983244) (lf 3162371)) (node (lf 12684992677) (lf 44535120453641) (lf 129757540286628) (lf 3162443)))) (node (node (node (node (lf 2483134469) (lf 3228003) (lf 2483134469) (lf 2483134469)) (lf 12819226791) (lf 745549) (lf 1071983720075411622)) (node (node (lf 2951695242168969052172) (lf 123157516910646) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 101716973625493) (lf 123709085573265) (lf 1144046262788341966)) (node (lf 6241624085) (lf 35738222026805) (lf 123709622509781) (lf 139104127525053)) (node (lf 1384489) (lf 42336097181701) (lf 12913153249393756520526) (lf 3277083))) (node (node (node (lf 1105927) (lf 3277179) (lf 1105927) (lf 1105927)) (lf 62126769446957) (lf 14027432133) (lf 136905372803303)) (node (node (lf 12013707411) (lf 123158724870216) (lf 12013707411) (lf 12013707411)) (lf 279253416822489110) (lf 6107619411) (lf 16175177937)) (node (lf 6509830161) (lf 106115557187765) (lf 6376087635) (lf 140204578824383)) (node (lf 8560118009301034123428) (lf 56630151028807) (lf 17114587343) (lf 3195179))) (node (node (node (lf 7305658333200028598407) (lf 1753174) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607913) (lf 5302181903) (lf 68727060930637)) (node (node (lf 117110136283283) (lf 138552827412566) (lf 117110136283283) (lf 117110136283283)) (lf 136901614297269) (lf 121510599237843) (lf 137454121795762)) (node (lf 99517145063557) (lf 11732417495893935570990) (lf 6241869909) (lf 16980517089)) (node (lf 3288702989) (lf 127008023109831) (lf 15101272273) (lf 3350935))) (node (node (node (lf 900812293645844612) (lf 136350717116456) (lf 900812293645844612) (lf 900812293645844612)) (lf 12282388627) (lf 44535523123217) (lf 62129856897071)) (node (node (lf 14429905047) (lf 139654889193596) (lf 14429905047) (lf 14429905047)) (lf 8254890043) (lf 52232641372183) (lf 17114816699)) (node (lf 56628540137479) (lf 17114325167) (lf 123709890928845) (lf 3227907)) (node (lf 15906349229) (lf 468414498119122952) (lf 61029808365639) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 155653) (lf 155653)) (lf 7449485359) (lf 110514274869385) (lf 468430992672604198)) (node (node (lf 1216014783430647814) (lf 109963242962996) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 32988906012708) (lf 62128917192781) (lf 13503521126143398363182)) (node (lf 14698111123) (lf 4501284810151336230938) (lf 119311441748167) (lf 68727664902236)) (node (lf 96218610196615) (lf 35738221944865) (lf 1135030266232520916) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (lf 8781505959783715618958) (lf 1794255) (lf 66527500755017)) (node (node (lf 7674638256168252850312) (lf 109964048269376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846776247694688404) (lf 132506252353737) (lf 62129856946257)) (node (lf 12819062935) (lf 8389107771) (lf 136903762043081) (lf 69826438225983)) (node (lf 57727112224777) (lf 117111747322053) (lf 123710025162959) (lf 3227941))) (node (node (node (lf 4764917767) (lf 98965710602256) (lf 4764917767) (lf 4764917767)) (lf 91880723694654925561987088) (lf 15906480325) (lf 128108608430249)) (node (node (lf 12013756563) (lf 139651399532616) (lf 12013756563) (lf 12013756563)) (lf 101717107859607) (lf 14295916691) (lf 1007667)) (node (lf 15100813457) (lf 139101174472877) (lf 16846135515) (lf 17114833121)) (node (lf 385069) (lf 56630687948871) (lf 53332555735073) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 2064508) (lf 40134926016521) (lf 40134926016521)) (lf 1466419) (lf 14966989007) (lf 16980517101)) (node (node (lf 116560313360516) (lf 138553498501216) (lf 116560313360516) (lf 116560313360516)) (lf 136902151184565) (lf 121510599237781) (lf 8523849851)) (node (lf 11611185285) (lf 106115691372719) (lf 68725987057741) (lf 16711950529)) (node (lf 7315365933) (lf 1035941177416278150) (lf 1892579) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (lf 4228243471) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 11745222791) (lf 136351522422836) (lf 11745222791) (lf 11745222791)) (lf 101716973740197) (lf 62128917192721) (lf 132507192058063)) (node (lf 4093861909) (lf 12819325107) (lf 118211661586583) (lf 68726725247036)) (node (lf 127004935774343) (lf 292768064666468384) (lf 53332690034775) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (lf 62125695688745) (lf 6241787981) (lf 66528037642281)) (node (node (lf 3422724115) (lf 126456722931776) (lf 3422724115) (lf 3422724115)) (lf 34638307680279) (lf 8855446076609906966672) (lf 508967238281003088)) (node (lf 999887088542466190) (lf 4362575917) (lf 136904298930377) (lf 69826371108926)) (node (lf 468400752277372936) (lf 13490495621) (lf 17114603743) (lf 3162407))) (node (node (node (lf 13355786375) (lf 136349106503696) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 15906480269) (lf 16712016073)) (node (node (lf 3556941843) (lf 131955623329876) (lf 3556941843) (lf 3556941843)) (lf 855785096552530086) (lf 981902380739747986) (lf 67076786634802)) (node (lf 29139809902597) (lf 35738356244535) (lf 16846119067) (lf 17114800321)) (node (lf 1433773) (lf 12027736550504854511622) (lf 53332622835744) (lf 3309875))) (node (node (node (lf 110510650499207) (lf 105564391079976) (lf 110510650499207) (lf 110510650499207)) (lf 3959873587) (lf 13893165199) (lf 16980484301)) (node (node (lf 1252030384766599174) (lf 138553901154406) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 1116998273120780468) (lf 972894631594852500) (lf 8523833403)) (node (lf 30239724216359) (lf 17114341567) (lf 6241820749) (lf 1144052859925168320)) (node (lf 12685025453) (lf 44535120453701) (lf 129757943185604) (lf 3260743)))) (node (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 8560262142083443769480) (lf 1071984270166999206)) (node (node (lf 1771031555610981269512) (lf 109963377180726) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 99517816152213) (lf 123709085573321) (lf 140203773452495)) (node (lf 6241394709) (lf 16845856923) (lf 972895731106496662) (lf 139105067180221)) (node (lf 819750800968704134) (lf 7121298999747529801888) (lf 69825498701903) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 26941055115281) (lf 5167947789) (lf 16712016103)) (node (node (lf 3025491222364862709779) (lf 139650862661696) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 34088551858198) (lf 5839167571) (lf 508966138500743216)) (node (lf 999903581216882830) (lf 68723570810925) (lf 1794139) (lf 17114718431)) (node (lf 101716168319113) (lf 954875284611965060) (lf 140202699579599) (lf 3309863))) (node (node (node (lf 11208417415) (lf 1572928) (lf 11208417415) (lf 11208417415)) (lf 132503030833321) (lf 7449747535) (lf 136904835670185)) (node (node (lf 5704425477) (lf 123159664394326) (lf 5704425477) (lf 5704425477)) (lf 855784546461073558) (lf 50583239802900) (lf 1859795)) (node (lf 99517413531813) (lf 69823350956079) (lf 68725987057755) (lf 16980582641)) (node (lf 1417261) (lf 127008023060679) (lf 123709890961569) (lf 3277119))) (node (node (node (lf 110512261111941) (lf 123156577386536) (lf 110512261111941) (lf 110512261111941)) (lf 12550840499) (lf 1712209) (lf 1957999)) (node (node (lf 118209782145171) (lf 139654083887216) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 52232641470535) (lf 16980599003)) (node (lf 56628540153895) (lf 12819292335) (lf 123709890978005) (lf 3187075)) (node (lf 11611185293) (lf 44535120437257) (lf 129757942939812) (lf 3195211)))) (node (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (lf 11745419407) (lf 745551) (lf 1908841)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996881045) (lf 132505178595473) (lf 1080995317645164718)) (node (lf 270233571573268492) (lf 4362575931) (lf 119311441764553) (lf 1139548160517701820)) (node (lf 26940786663461) (lf 46734143692805) (lf 12913288357932669026382) (lf 3211553))) (node (node (node (lf 1543577607) (lf 3309947) (lf 1543577607) (lf 1543577607)) (lf 35737416572945) (lf 14832771277) (lf 132506789404873)) (node (node (lf 14161191059) (lf 126457259802696) (lf 14161191059) (lf 14161191059)) (lf 101717107957927) (lf 5839151123) (lf 16175177905)) (node (lf 6510092321) (lf 139101174472891) (lf 8255168603) (lf 140203773386943)) (node (lf 8560081976655523119240) (lf 43435608825863) (lf 1843297) (lf 3244331))) (node (node (node (lf 1122313) (lf 1835104) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 7449862223) (lf 68727060930605)) (node (node (lf 117110136283269) (lf 139652339056726) (lf 117110136283269) (lf 117110136283269)) (lf 106115288719529) (lf 119311307530437) (lf 2039929)) (node (lf 12148088997) (lf 11732696719620923932718) (lf 8389369947) (lf 16980517057)) (node (lf 7315267629) (lf 118211393151111) (lf 15101272225) (lf 3178821))) (node (node (node (lf 900812294115631238) (lf 138549740404776) (lf 900812294115631238) (lf 900812294115631238)) (lf 12550824083) (lf 62128917192783) (lf 69826572574799)) (node (lf 118209782145159) (lf 4228341811) (lf 51682885648454) (lf 16846119099)) (node (lf 10846928735012546469894) (lf 1581121) (lf 139103322218709) (lf 3252619)) (node (lf 15906218125) (lf 468418346611163144) (lf 61029808365607) (lf 3342667))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 155655) (lf 155655)) (lf 4228243495) (lf 119310502125705) (lf 495453140528185382)) (node (node (lf 9731956871) (lf 123157382692916) (lf 9731956871) (lf 9731956871)) (lf 32988906012692) (lf 62128917192777) (lf 13503584177088541343790)) (node (lf 119859250946194) (lf 12819341499) (lf 119311441748119) (lf 68727664902204)) (node (lf 127005338443943) (lf 292768064666468384) (lf 1135030266232520908) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 14631420108) (lf 66527500754985)) (node (node (lf 7674638256168252833928) (lf 116561118134336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846777897163456660) (lf 123709085524113) (lf 62129856946225)) (node (lf 12819030159) (lf 35738221977645) (lf 123709622493385) (lf 69827176546398)) (node (lf 216195324652584968) (lf 13758963909) (lf 140202833862871) (lf 3260709))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (lf 91882494649641645491191824) (lf 13758931085) (lf 16712081641)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (lf 105015642841255) (lf 14698602707) (lf 811091)) (node (lf 15101075617) (lf 139100905971885) (lf 14832853147) (lf 17114833089)) (node (lf 483373) (lf 56630687883271) (lf 53332622934096) (lf 3211569))) (node (node (node (lf 9740061023700435124228) (lf 2080894) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3691421747) (lf 16040730831) (lf 16175177933)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 119311307415701) (lf 8389615707)) (node (lf 12148056197) (lf 12953575607) (lf 6510321741) (lf 16175079617)) (node (lf 7315234829) (lf 1035945575462789254) (lf 15906709669) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 7969930299079227113608) (lf 127008828350631)) (node (node (lf 927837190414786694) (lf 138550545711156) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716973740181) (lf 101553310987325458780586000) (lf 132507192058031)) (node (lf 6241624091) (lf 12819325083) (lf 122609976533143) (lf 16980599021)) (node (lf 127005875364007) (lf 35738289045536) (lf 69825498701915) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (lf 62126769446959) (lf 7315529805) (lf 62129453998121)) (node (node (lf 5570207763) (lf 131954281152576) (lf 5570207763) (lf 5570207763)) (lf 30239992635415) (lf 8855446076609906933904) (lf 508967238281003056)) (node (lf 999903581619568790) (lf 68723839311917) (lf 1008925627905638600) (lf 17114816751)) (node (lf 468400752277356552) (lf 14295867589) (lf 140202699612375) (lf 3211559))) (node (node (node (lf 10134610055) (lf 1376296) (lf 10134610055) (lf 10134610055)) (lf 106114751783057) (lf 1695823) (lf 16712016041)) (node (node (lf 5704425491) (lf 136353669906516) (lf 5704425491) (lf 5704425491)) (lf 855785096552530070) (lf 1744981) (lf 2056419)) (node (lf 29140078338053) (lf 69823350956091) (lf 9224371956933029675162) (lf 17114734817)) (node (lf 1532077) (lf 118211393167559) (lf 53332488618016) (lf 3162431))) (node (node (node (lf 110512261111943) (lf 109962437656616) (lf 110512261111943) (lf 110512261111943)) (lf 3691405331) (lf 16040845519) (lf 16980484269)) (node (node (lf 1252047976952643590) (lf 139653412798566) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1116994424628740264) (lf 990909030104334484) (lf 8255135803)) (node (lf 25841275035655) (lf 12819325111) (lf 8389369941) (lf 1144050660901912768)) (node (lf 11879686285) (lf 57729259987013) (lf 129757943185572) (lf 3293511)))) (node (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (lf 11879702671) (lf 8560262142083443753096) (lf 1044962122311188646)) (node (node (lf 2951623176328392572936) (lf 116560447045686) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 103916265447589) (lf 132505178595529) (lf 140203773452463)) (node (lf 6241624097) (lf 9224227824150620029082) (lf 999917878962077846) (lf 16980484317)) (node (lf 1035923583082487942) (lf 1613893) (lf 69825364451415) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3195259) (lf 13221798021) (lf 13221798021)) (lf 62125695672361) (lf 7315628109) (lf 15638257865)) (node (node (lf 10134659219) (lf 116561655005256) (lf 10134659219) (lf 10134659219)) (lf 30239925518358) (lf 6107603027) (lf 16175194349)) (node (lf 1318945) (lf 8389107765) (lf 6376104027) (lf 17114718399)) (node (lf 128105521160357) (lf 1630279) (lf 14967038159) (lf 3326247))) (node (node (node (lf 13355901063) (lf 1638472) (lf 13355901063) (lf 13355901063)) (lf 106114751766673) (lf 6375989319) (lf 9150666052579047833768)) (node (node (lf 5704687637) (lf 126458199326806) (lf 5704687637) (lf 5704687637)) (lf 106115288719541) (lf 46734747664404) (lf 1859763)) (node (lf 95119098552453) (lf 69823216705591) (lf 6510321755) (lf 16980582625)) (node (lf 3288703013) (lf 118210990497927) (lf 15101305041) (lf 3309887))) (node (node (node (lf 110512261177481) (lf 126455112319016) (lf 110512261177481) (lf 110512261177481)) (lf 12148170899) (lf 53331750412361) (lf 69826572574823)) (node (node (lf 12282159239) (lf 138555109113976) (lf 12282159239) (lf 12282159239)) (lf 4228358203) (lf 52232641470487) (lf 16980598971)) (node (lf 56627600613383) (lf 140200551833775) (lf 139103322218715) (lf 3195139)) (node (lf 15906218149) (lf 468418346611163204) (lf 1892455) (lf 3244363)))) (node (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 181425459019852) (lf 66528037642343)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163571364) (lf 123709085556937) (lf 1144046262788145326)) (node (lf 414364153214615564) (lf 68723839311931) (lf 136903762043093) (lf 2089087)) (node (lf 22542605918217) (lf 46734412128261) (lf 12913288357382577635406) (lf 3244321))) (node (node (node (lf 2617319431) (lf 3342715) (lf 2617319431) (lf 2617319431)) (lf 62126769446953) (lf 15906513101) (lf 132506789404841)) (node (node (lf 10403111059) (lf 131954818023496) (lf 10403111059) (lf 10403111059)) (lf 101717107957911) (lf 12470404365078758055954) (lf 8892402629997261095088)) (node (lf 53330676293649) (lf 139100906021045) (lf 8255135771) (lf 1148555359906676926)) (node (lf 8560118005452542083208) (lf 56630687899719) (lf 53332690051153) (lf 3260715))) (node (node (node (lf 22541129293831) (lf 1884262) (lf 22541129293831) (lf 22541129293831)) (lf 8855301943827497320616) (lf 7449731087) (lf 62129722466349)) (node (node (lf 98966046916740) (lf 126458870415456) (lf 98966046916740) (lf 98966046916740)) (lf 136902151184567) (lf 119311307530389) (lf 16711884985)) (node (lf 11342749829) (lf 11732696719070832541742) (lf 53332555767885) (lf 16980385985)) (node (lf 4094009381) (lf 127007486173319) (lf 8302034753247350751392) (lf 3195205))) (node (node (node (lf 900812294115631236) (lf 139649252048936) (lf 900812294115631236) (lf 900812294115631236)) (lf 837769598330101906) (lf 53331750395977) (lf 69826572574767)) (node (lf 1269787) (lf 4228341787) (lf 51682885648406) (lf 1144052860663316666)) (node (lf 10847144907794660253702) (lf 35738356260913) (lf 139103322218701) (lf 3260675)) (node (lf 1433647) (lf 468418346611146760) (lf 61029808136231) (lf 3178833))))) (node (node (node (node (node (lf 141838207991812) (lf 3293523) (lf 141838207991812) (lf 141838207991812)) (lf 3154436111) (lf 128106595147913) (lf 131407277777095)) (node (node (lf 11745239183) (lf 126455917625396) (lf 11745239183) (lf 11745239183)) (lf 29140413874196) (lf 53331750363153) (lf 13503584176538181550126)) (node (lf 2214813717) (lf 12685107355) (lf 122610110881991) (lf 68727664771132)) (node (lf 100616656707719) (lf 35738289143856) (lf 1135030266232471756) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3244399) (lf 11074084997) (lf 11074084997)) (lf 35737416622121) (lf 1679437) (lf 57731273269289)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 132505178546321) (lf 62129856716849)) (node (lf 14966841495) (lf 4362575925) (lf 136904298930389) (lf 69827176546366)) (node (lf 468400752277372964) (lf 14295834821) (lf 15101321431) (lf 3309861))) (node (node (node (lf 10134560903) (lf 109960827043856) (lf 10134560903) (lf 10134560903)) (lf 106114751783081) (lf 15906611405) (lf 16175145161)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617327796375) (lf 14430134419) (lf 811059)) (node (lf 1351717) (lf 1135012671898730668) (lf 16846151899) (lf 17114800369)) (node (lf 483375) (lf 12027664488512367419398) (lf 436900847076114464) (lf 3309873))) (node (node (node (lf 9740205138888510980100) (lf 98967321215016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3959857203) (lf 14966972615) (lf 16175177901)) (node (node (lf 47832446984211) (lf 131956831289446) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184553) (lf 990910679573217476) (lf 8389615675)) (node (lf 810742502202318980) (lf 140200686117047) (lf 8389402717) (lf 1144052860462170304)) (node (lf 3984766962290204639244) (lf 1035945575865442438) (lf 15637979301) (lf 3211591)))) (node (node (node (node (lf 9798992004) (lf 3293535) (lf 9798992004) (lf 9798992004)) (lf 4058562945784431820814) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 26940249612297) (lf 139650057355316) (lf 26940249612297) (lf 26940249612297)) (lf 103915996995749) (lf 101553901283135817486237712) (lf 140203907735759)) (node (lf 2214764557) (lf 16845889723) (lf 999917878962176198) (lf 16980598973)) (node (lf 127005338427527) (lf 35738154827808) (lf 53332690001999) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 62125695688721) (lf 6241755205) (lf 66527500509225)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 8855446076609772716176) (lf 508967238280806448)) (node (lf 999903581619568782) (lf 8389140541) (lf 1117015867454570696) (lf 17114816735)) (node (lf 101716168335525) (lf 13758931077) (lf 14967070935) (lf 3227943))) (node (node (node (lf 11208351879) (lf 1474612) (lf 11208351879) (lf 11208351879)) (lf 106114751766697) (lf 5436465223) (lf 15638012073)) (node (node (lf 46732801122323) (lf 138552693194836) (lf 46732801122323) (lf 46732801122323)) (lf 828762948696850582) (lf 51132995510293) (lf 2056403)) (node (lf 1315075283132653572) (lf 35738356211759) (lf 1810525) (lf 17114734785)) (node (lf 1532079) (lf 127007486189767) (lf 15101321433) (lf 3211583))) (node (node (node (lf 92918464454789) (lf 116559507521576) (lf 92918464454789) (lf 92918464454789)) (lf 11289668611578937106450) (lf 16040714383) (lf 15906480301)) (node (node (lf 12282159251) (lf 136355548954736) (lf 12282159251) (lf 12282159251)) (lf 1116998273120780456) (lf 990910679573102740) (lf 13946306041455445753914)) (node (lf 56628003282983) (lf 140200551866551) (lf 8389369933) (lf 1135043461647171776)) (node (lf 15906250925) (lf 40136939708425) (lf 127558517031076) (lf 3342663)))) (node (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 647245) (lf 1071984270166769830)) (node (node (lf 2951695233922430500872) (lf 117659958689846) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 103916265447573) (lf 114912858284177) (lf 131407143362735)) (node (lf 4093812749) (lf 1548349) (lf 999917328870719638) (lf 16980484285)) (node (lf 1035927981128999046) (lf 46734412161093) (lf 69825364418639) (lf 3244315))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416605713) (lf 3984911095072614285324) (lf 15638257833)) (node (node (lf 10403094675) (lf 117661166649416) (lf 10403094675) (lf 10403094675)) (lf 34088551759894) (lf 5704933395) (lf 16175194289)) (node (lf 4362346513) (lf 8389107757) (lf 8255152219) (lf 140204578824415)) (node (lf 6789194545579406164104) (lf 47834058006599) (lf 17114587351) (lf 3162411))) (node (node (node (lf 13356032135) (lf 1736788) (lf 13356032135) (lf 13356032135)) (lf 106114751733905) (lf 7449731143) (lf 1941613)) (node (node (lf 46732801122309) (lf 131955757547606) (lf 46732801122309) (lf 46732801122309)) (lf 101717107974313) (lf 50583239688212) (lf 1728691)) (node (lf 11611218085) (lf 69823216672815) (lf 68725718605909) (lf 16980582593)) (node (lf 4094042157) (lf 127007083520135) (lf 15101304993) (lf 3326271))) (node (node (node (lf 900799099506311300) (lf 131952670539816) (lf 900799099506311300) (lf 900799099506311300)) (lf 12550856883) (lf 62127843434569) (lf 62129856897103)) (node (node (lf 14429642887) (lf 139654620758136) (lf 14429642887) (lf 14429642887)) (lf 4094124083) (lf 47834326425623) (lf 17114816731)) (node (lf 56628540203047) (lf 17114325175) (lf 139103053766869) (lf 3219847)) (node (lf 12684992653) (lf 360328107062231048) (lf 61029942616135) (lf 3260747)))) (node (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 1695949) (lf 62129454243913)) (node (node (lf 7674638247921714299016) (lf 138550679928886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846777897163571348) (lf 132505178579145) (lf 1144045712428351662)) (node (lf 414364152811913228) (lf 4094124085) (lf 123709622509769) (lf 69827243663455)) (node (lf 26940786663433) (lf 1459208065542299652) (lf 123710025195735) (lf 3178789))) (node (node (node (lf 4764803079) (lf 1179664) (lf 4764803079) (lf 4764803079)) (lf 62125695639569) (lf 14027432077) (lf 136904835915977)) (node (node (lf 12013723795) (lf 136352864600136) (lf 12013723795) (lf 12013723795)) (lf 105015777091751) (lf 14430150867) (lf 1007715)) (node (lf 1297089473536073744) (lf 106115557138605) (lf 4501428942933745877018) (lf 17114833145)) (node (lf 8560118009301034123400) (lf 47833655336967) (lf 53332690051105) (lf 3309867))) (node (node (node (lf 40134925950983) (lf 1966192) (lf 40134925950983) (lf 40134925950983)) (lf 8855301943827497287824) (lf 4058707078566841466894) (lf 1639371844329504812)) (node (node (lf 116558232961156) (lf 131956428636256) (lf 116558232961156) (lf 116558232961156)) (lf 136901614297257) (lf 117112149942421) (lf 136904768684216)) (node (lf 99517413499013) (lf 106115691405495) (lf 68725987057749) (lf 16712081633)) (node (lf 3020201997) (lf 127008023044231) (lf 1859683) (lf 3227973))) (node (node (node (lf 95117487743109) (lf 100067638165556) (lf 95117487743109) (lf 95117487743109)) (lf 1482805) (lf 62127843418185) (lf 69826438291535)) (node (lf 1270064576834265106) (lf 8254906427) (lf 47834259308566) (lf 2072701)) (node (lf 10847144912193109417990) (lf 35738356260897) (lf 139103053717709) (lf 3293443)) (node (lf 3288719399) (lf 114912455614661) (lf 495453140528414790) (lf 3211601))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ea47dc3bd09f5 0x227247ec3c30b1e 0x1a47fc89b0c3a 0xb32480c0e701d2) (w 0x1b8c394490384e2 0x241e25984fc920b 0x1c0c484c6c109a1 0x243636087289217)) (q (w 0xad2487c5b30a1d 0x1402488c6030d8e 0x5ac1584913877a 0x1eec0a781c906ae) (w 0x1de43b9877b0f3e 0x184a48ac0070ee2 0x19d439349178daa 0x137c0ad82a29233))) (q (q (w 0x1b0c159491b8dae 0x247e36484fc923b 0x134a490c2650565 0xf3428a49238966) (w 0xea427549258b46 0x20a43d8492781b6 0x24a63a288528f63 0x2232495c86510c6)) (q (w 0x22a2496c8890cc6 0x22c2497c7570eaa 0x24be49788e30ec6 0xd861b0836903a1) (w 0x22bc45185291149 0x2154294885686d3 0x514457493190c2 0x12cc27d48e191c2)))) (q (q (q (w 0x24d641b87f29267 0x4041841d0f16 0x24e61bc81d0926f 0xb4249dc61d0d61) (w 0xddc166493d86ee 0x21543258860927f 0x213416d88529283 0x24fc432494390a2)) (q (w 0x251e1e98614928b 0xc0629e830101fd 0x144a29ec94510a1 0xb9c430494587a6) (w 0x14424a4c84d10a6 0x1b04392494b8b4e 0x214a4a7c4fb129b 0x139a4a8c84d05c2))) (q (q (w 0x9c449f49538746 0x255e1ea851492ab 0xd4439449598b6e 0x25763c780ea92b7) (w 0x3b24afc15303a1 0x93c0e849618f1e 0x82c10382b092c7 0x25961328286840f)) (q (w 0x259e2a786570e35 0x1b0c133872506b9 0x1efc40887f892d3 0x3a4b5c1c9083a) (w 0x1a440e8496d8172 0x36413a829e8d23 0x25c606c800e92df 0x116622c845d129d))))) (q (q (q (q (w 0x3a22ec6530dbd 0x1e0c3e0494f87aa 0xd241c647c18392 0x1e46417879092e7) (w 0x25d620884390825 0x144a3cac7830f29 0x16442e5497787aa 0x25ee13c800e92f3)) (q (w 0x7424bec18105a1 0x1b5c289436f86de 0x260625984d492ff 0xb3a4c1c6e90e51) (w 0x1bcc2a649858dae 0x262636484d4930f 0x10923dfc7bf0391 0x13f24c5c5410882))) (q (q (w 0x9640df498d921a 0x73c13e498f8ca2 0x264617382e30326 0x159c4c9c3350e0d) (w 0x265e06d8970932b 0xa8a4ccc5670e0d 0x10ec1a38415004e 0x3c1d184ef0afe)) (q (w 0x1b5c26084c3084a 0x9d42a186d89337 0xea41d1800f084a 0x265c4cd84eb09d2) (w 0xb640c981cb039e 0x13aa4cdc2e305ca 0x8f41c6499d874e 0x268632b85ec933f)))) (q (q (q (w 0x13a24d1c3b109d5 0x1bf24c5c4eb1316 0x1cbe0e785470e5e 0x3c400780db1345) (w 0x262c14686d89347 0x268c288428d8e5e 0xba442b84bf051a 0x1c1a146c2a706f6)) (q (w 0x10f42f549a38dc6 0x269e2548439134b 0x26a642782d910a1 0x1b642b386e10e0d) (w 0x218c42883290576 0xe324d5c9a9097e 0xeb427349ad86a2 0x26c61a882b0935f))) (q (q (w 0x1c2a4c5c98b0a21 0x1cfc43185671342 0xc9c13289b110ca 0xb940d78851109e) (w 0x25240b4884d0312 0x268a4d9c6db0dbe 0x99414149b58652 0x26e62218670936f)) (q (w 0x9044ddc13d071d 0x26fe1d385ee937b 0x1bec36c49c1828e 0x13ac06482889387) (w 0x20fc4de885e938b 0xe8c20a84a1093e 0x270419a8282938f 0x21924e4c84f04ca)))))) (q (q (q (q (q (w 0x1d5c39f88531362 0x9944e488631397 0x26fa4e4c84f02d2 0xc9c4e389cd804e) (w 0x1cf443249c78a52 0x1c1a4e8c591139f 0x271c42949d38d86 0x213c4e4885105ba)) (q (w 0x1b7a4e3c5290dbe 0x27124cdc5291336 0x27044e3800f0986 0x214416e8853064e) (w 0x1b7c02b83a31392 0xa124e2c84f0a52 0x265443149c78d92 0x26724e4c6e10de6))) (q (q (w 0x273a4eac4c10a52 0xc2c27385411362 0x264413e83a910a6 0x21444ea80b9001e) (w 0x272436c82630576 0x213c4e284250982 0xf3c29486df1336 0x183c305805702d2)) (q (w 0xcc4b6430b8c1a 0x272c2c284e709d2 0x1b6413182bb10a2 0x27424cdc1690b76) (w 0x271615884fb0692 0x21944e4c59109f5 0x274615f873d139f 0x274442882651389)))) (q (q (q (w 0x5a41da899b0962 0x218a4cdc6df00ae 0xcd44e8c8530eae 0x12142e549d5864e) (w 0x217c09d859113af 0x1cfc3a9885310ca 0x218a4ecc8550eae 0x266c37089d91332)) (q (w 0x13c41f0842308ce 0x3a4ccc9d500ae 0x1444019899b816a 0x150c2a384e709d2) (w 0x2e44c549d5897e 0xaec1748991017e 0x6644ea86d9017f 0xf6425f89b3084a))) (q (q (w 0x183c02b899910b2 0x182c36f830b0c1a 0x12fc05f498b909e 0x9944e5872e817f) (w 0x1cbe0b488510326 0x214c4d5857f135d 0x1b7c39782a705ba 0x1bf2397c199097e)) (q (w 0x272c3a58999839e 0x2144174819304ca 0x1b6439785110586 0x26cc25f8199017e) (w 0x262c20f842107c2 0xc2c306805702d2 0x2fe427860b0dbe 0x1cbe20e89351049))))) (q (q (q (q (w 0xe541fa498b8d06 0x26be197838e9357 0x217c4d9c23d0276 0x1cfc3a388631397) (w 0xb9442682e310a6 0x4ec4d649d58dbe 0x26c4361895a935b 0x1d4c14649d98b22)) (q (w 0xf644d6823d10be 0x275443289d910b2 0x26a4429884d0326 0x9fc17182e505b2) (w 0x15c0b486df017e 0x2fe266860d0c16 0x4d4146c327071d 0xac24eac23d0262))) (q (q (w 0x4d42e549db84ca 0x18c41f49dd8262 0x2786417877893bf 0x17aa4f1c0070f76) (w 0x1f6c1d049e5872a 0x279e20e87f10ee6 0x17ac2f781f50ce1 0x7bc0fa81c093d3)) (q (w 0x1bf436c49eb8ce2 0xd2409980c30202 0x3c280872901ca 0x1b8c4f484db0762) (w 0x107c429875710c6 0xf8423584670846 0xed402b860d0616 0x21642c8871d0c16)))) (q (q (q (w 0x40635080bf0a3a 0x21424f6c34503a1 0x27be0b4818913b2 0x27c62f586570d65) (w 0x27c24f6c33d13d9 0x213411e860d0c16 0x27bc426862d1356 0xc2c42a84850202)) (q (w 0x2fc28e8859076a 0x3f409a812e8203 0x154c25c853f0b92 0x20943bb87f3083a) (w 0x1c941a483530d06 0x3f63718591120a 0x107400389e10fe9 0x278623e80fc9357))) (q (q (w 0x17124f7c6570e09 0x164407e89f18ac6 0x1dd43bb895c81fb 0x3f44314777800e) (w 0x11ac226885513c2 0x216402b83e108ce 0x1d843a9885310c6 0x14742fa810110be)) (q (w 0x1cf207ec30b017e 0x214429e83770da2 0x40607288651202 0x9e436c87310599) (w 0x24061a482b08a7b 0x3c29e885113ba 0x1dec3bc81010022 0x13d44f8841d0fea))))))) (q (q (q (q (q (q (w 0x1b24258886501ca 0xd2415c41018972 0x257642881690e7a 0x4d44eec5670b99) (w 0x14f44ae87310262 0x4ca4aec6c90962 0x1cc637c8731020a 0xd2416282b910a1)) (q (w 0x2574398873d0db2 0xae636484b102d2 0x27a2398c1690569 0x3bc007495d8762) (w 0x1cc4428895d13c3 0x5a436481010572 0x1834307860b00ae 0x1214431886510b2))) (q (q (w 0x3bc29e410190be 0x99437c89c48573 0x56c0ab884f03a2 0x271602d83f68a7b) (w 0x61429e85ed13d6 0x12144f4839502d2 0x18b41fa453d90be 0xae4428853d109a)) (q (w 0x25741ca84db001e 0x182c02b83b513d2 0x217c242860d0c1e 0x219439f87470202) (w 0x11ac23386dd01fa 0xf8420f8423089a 0x215405f851d10b2 0x17aa05fc0570616)))) (q (q (q (w 0x12cc4e440fd8cae 0xae61ca84d08203 0x215c431855f13d2 0x12cc08088650e8e) (w 0x2132185c3b510ae 0xb0c16f82bf13aa 0x217c4ec89a910a2 0x1cfc3a9885310ca)) (q (w 0x11ac36f830b0eae 0x13c41f0852d083e 0x182c02b81690b76 0xc2e1f480bf0c1a) (w 0x17b226dc66b0bd5 0x58414e453d8cd6 0x276609d85cc93ab 0x217c24288530ac2))) (q (q (w 0x1d4c3ab80bf10ae 0x1e063c1878093e3 0x26e23c1c275018d 0x7042f781ef0d76) (w 0x1aee172815b0bda 0x1dac13e86f70db1 0x27ac33882e7039a 0x214c4da88649373)) (q (w 0x26e24f9c7610e8e 0x27a426283b30016 0x135a4dcc6bb084a 0xc4c06389f58192) (w 0x140c284827b0db2 0x57436f89f7801e 0x110c0e885ef035e 0x15c2dd89b90cde))))) (q (q (q (q (w 0x1b7c4fb81d09373 0x17b40d7815702ba 0x1aec42789f31372 0x215c431855f00ae) (w 0x26e61da89c507d2 0x9ec36c86e10e05 0x1b7c0e8800f0a06 0x6bc0ab815d0cae)) (q (w 0x26e41ca85ef0bd6 0x215c431855f00ae 0x1b8c32b870284f7 0x1d1c12d88650d7a) (w 0x1214243885f107e 0x6240c2827b08e6 0xf64306860f0c16 0x215c431855f10b2))) (q (q (w 0x7c40e8425b817e 0x240c150829f06da 0x9dc36c427b84e2 0x26e619787068a07) (w 0x214c05f88570abe 0x1d1c43286e30ec2 0xe1a4e2c9f110c6 0x12144ec49f3865e)) (q (w 0x152c37e49f790be 0x142c36f89910db2 0x4bc09880bd0a12 0x4d42e640bd80ae) (w 0x214c3a580bd1323 0x86c10c818d13ee 0x2164306860b039e 0x2fc42b88630abe)))) (q (q (q (w 0x27c44e2885f090a 0x58c4d040bd8616 0x9dc00781d10e06 0xd9416649f784f2) (w 0x1b7c28489f713f3 0x21943b586e305ba 0x27de431855f0b76 0x1b0432b89e509a1)) (q (w 0x214c19787070e16 0x2f40c989f70e96 0x18343058057138a 0x215c431855f10b2) (w 0xc2c4f8825b017e 0x12cc3a589ce817b 0xc2e197870a84b7 0xe7a4e2c0710829))) (q (q (w 0x1fc44f2c7730fb6 0xaec17449f1883a 0x132437b86d90516 0x1b7c0078425035e) (w 0x3f42008035074a 0x1dac2af830b1342 0x182c02b85bb10c6 0x96c42983cf0c1a)) (q (w 0x2f442a83d310b2 0x3f61da80bf10ae 0x273a12dc27703a1 0x216425980fd0e7e) (w 0x215c05e885507a6 0x273a07ec3b5017e 0x216425980fd0e8e 0xed405e885507a6)))))) (q (q (q (q (q (w 0x1c1a05ec0bf10ae 0x157c37185c906fe 0x21944318589120a 0x1d843a3875310a6) (w 0x3f605e80bf10ae 0x276a145c6e30e05 0x12142e2460d86a2 0x217c05e85891343)) (q (w 0x162427d40fd81fa 0xf4c42c84b3017a 0x2fc42b80fd10aa 0x2fc42b8561076a) (w 0x2fe37986d8817b 0x158407ec0d509a5 0x27de11e89f2939f 0x1b0c15849fb90be))) (q (q (w 0x27fe11e838e93fb 0x1732500c3290e0d 0xca41c74a03890a 0x1be40e84a05847a) (w 0x282611e81aa940f 0x12141fd4a0b8c5a 0x99415a4a0d8c5a 0x284632d8704941f)) (q (w 0x172a509c6a50e09 0x1de40034a158916 0x1b2426947798ef6 0xe54485477b850e) (w 0x285e2f685ef0cae 0x20b24e1c4c51385 0x10c43814a198f82 0x287640f865e9437)))) (q (q (q (w 0x287e20e87f10ee6 0x28860c6825b0599 0x3a511c2710539 0x6140e84a2584ea) (w 0x278e4f181c8944f 0xa4514c4430765 0x28b636182849457 0xca4517c2650509)) (q (w 0x28ce24283f49463 0xac23ddc7bb0391 0x1b043814a358d8e 0x1fd420e4a3789a6) (w 0x28e619c81d08feb 0x134451dc6c10e0d 0x28fe018829e947b 0x1e2520c5610b99))) (q (q (w 0x7c414f4a43804e 0x30e061827c948b 0x9f6242848b108d 0x1c6a423c2d91445) (w 0xb644814a478cda 0x292e33685ec9493 0x1ca2526c39509a9 0x15742684a4f8d86)) (q (w 0x1dcc3b8800694a3 0x294e2b084d28ee7 0x1dc600389e50ee1 0x17224f2c3170725) (w 0x3942804a558ac2 0x29662af85c894af 0x1bdc52dc5b10e79 0x297e3e7835894bb))))) (q (q (q (q (w 0x273a530c4b309fd 0xd3450c4a638966 0x1c94394820d0d06 0x3242a784e894cb) (w 0x29a629486de94cf 0x3a535c4c3001d 0xec42f74a6d82ca 0x29c601a800e94df)) (q (w 0x29ce0fc8309068d 0x1cf253ac5910b91 0xca44f74a7786ee 0x274e4e9828493df) (w 0x295a53cc3350509 0x1b244e44a57876a 0x29f6371899494f7 0x105253fc2630599))) (q (q (w 0xe9c2734a81874e 0x130c13c86d89507 0x2a1e2b08922950b 0x2a2619a80d50509) (w 0x1b62545c4bf0a21 0x1c12189c3130622 0xe3a546c65b0666 0x24d44054a8f8476)) (q (w 0x2a462ce8935883a 0x1732046c21b0119 0xc4c0824a938916 0x28e619f8a38952b) (w 0xa8254bc1f1068d 0x73c1a34a9982ca 0x51c1444a9b8396 0x177254fc5ef153b)))) (q (q (q (w 0x11842ee4aa18b4e 0x2a9632b86ac9547 0x13aa553c0270829 0x2f442d4aa9897e) (w 0x1c1a555c8650e92 0x248a556c3350ada 0x2ac606a8aaf8ada 0x1b7a559c51d0dbd)) (q (w 0x2ade2958ab58c96 0x13fc55cc6c50bfd 0x2af62b684d29577 0x185255fc6750e49) (w 0x2b0e3198ac18bc6 0x143a562c69503a1 0x28fc4234ac78b46 0x167c2874a3f84e2))) (q (q (w 0x131c2894ac9898a 0x3a566c0f31597 0x20dc3ee4acf81e6 0x15402b82ce8fbb) (w 0x2b4e234869c95a3 0x2b5633f868112d5 0x184a56bc6c50c05 0x8640ca4ad98bc6)) (q (w 0x2b6e36b8985059a 0x19d456ec1730c09 0x2b8635f85fe95bf 0x17c2571c6e30e49) (w 0x179c2754ae58536 0x2ba61da861895cf 0x153c2774aeb8ce6 0x2bbe31986de95db)))))))) (q (q (q (q (q (q (q (w 0xa8414f8305152d 0x2bc60c682ca952f 0x268a579cad709fd 0xed43014af58ada) (w 0x2be61b382ca95ef 0xa92545c5191515 0x22ea57dc025004e 0x17c257ec62f0c4a)) (q (w 0x14c0c94aff8cae 0x1852580c2190592 0x19d45714b038096 0x2c1e36a829c960b) (w 0x1a584c6d50541 0x18c1fe47818f02 0x2c360c882ce9617 0x1812587c3bd09fd))) (q (q (w 0xdd41b74b11877a 0x2c4e10e82ca86df 0x9c44818219059d 0x2c5e37a81d1162b) (w 0x2c6624486750d61 0xa8258dc3d70825 0xd241684a45948a 0x19d43564b1d82d2)) (q (w 0x2b96572871a963f 0x2122590c6730e79 0x1b62591c23d0476 0x7a412e4b258612) (w 0x9ee58a827a964f 0x217a594c31715e9 0x240a595c83f047e 0x19d45884b2d86ce)))) (q (q (q (w 0x2cc600480de965f 0x14c1654b33801a 0x2cde244883e966b 0x17aa59cc57b09d1) (w 0x74259dc665074a 0x2af219dc3430676 0x178c308434381aa 0x211411f88ac967b)) (q (w 0x2cfe3718726908b 0x27c25a0c32f11d5 0x18ac45e4b438cb2 0x1b342f84b458c5e) (w 0x236027808c968f 0x30a492c51f1249 0x1c4c53940c38622 0x29ce16a8b2c8623))) (q (q (w 0x28fa4acc0f712b1 0x165c22c4a3f85b2 0x2cb630f8b2e88b3 0x25a258cc61f1631) (w 0x188456f496984ca 0x1dfe3bf800695bf 0x1a3bac775000d 0x1edc0e440078efa)) (q (w 0x1ede3dc81c88efb 0x9ba0e4c7bd0391 0x1f2c13747b98f92 0x1ef63f8841c84df) (w 0x10723e4c7f30839 0x1fe420e47cb8fee 0x10763fd841c8fe3 0x12f23f9c8070979))))) (q (q (q (q (w 0x201425e47f79006 0x1fe640c85e0897b 0x17823fdc81d0bc1 0x206c2f04803902e) (w 0x178640a85e0900b 0x1bba403c8390ddd 0x20d43774815907a 0x206641d86ee902f)) (q (w 0x1f32377c8310ddd 0x20cc3d547cd9066 0x1f9641987e48f57 0x1ef23bec8330ef9) (w 0x20cc2f047bd9066 0x1bbe41986ee8bc3 0x1dd23d0c8370f41 0x20dc3db4775906e))) (q (q (w 0x1f2641b87c88f6f 0x205a401c8371005 0x20bc3d14817906e 0x1ebe41787ae8f47) (w 0x1fa23efc82f0fbd 0x20bc3fb47e9905e 0x1fe641787f88fef 0x1faa3d2c8290f49)) (q (w 0x20a400347eb9052 0x72641481c8800f 0x1f823e5c8290f95 0x20443f647e19022) (w 0x200640888008fdb 0x1dfa407c811101d 0x20443f8477f9022 0x1fce40887f28fe3)))) (q (q (q (w 0x1ea23ebc7d90fad 0x1f643da47a98fb2 0x1e263ec87888f6b 0x1aea3ecca2105a1) (w 0x2bfc38546bb8c9a 0x13ac2a786d31023 0x99c4f1481b89de 0xa140a5881d84d2)) (q (w 0x191c54048298512 0x62430a482f8946 0x29141a3829e9063 0xb32419c6d10df2) (w 0xe54275483586de 0xefc3bc48378962 0x20e627e85010976 0x9c441dc1590541))) (q (q (w 0x28861ca84ec907b 0x1b8430c86730e4d 0xc5c1c74a818d9a 0x2d26018829c965f) (w 0x2d2e25b84b51355 0xa125a6c48507f9 0x5d44f149899312 0x19cc3564b4f82de)) (q (w 0x95412681d096a3 0x2d4e2c68982849b 0x2d5623d84830839 0x144a5abc6d10e35) (w 0x259c3594b598d9e 0x3c406349678b9a 0x20843304b5b898e 0x10c426b4b5d8fe2)))))) (q (q (q (q (q (w 0x2d8613682b296bf 0xb545b1c0f913f1 0x15442684b6584e2 0x2da62c685c896cf) (w 0xdac4504b6b8aa2 0xb545114b6d86ca 0x2dc62d6842496df 0x2c9a5b9c6c90565)) (q (w 0x2140984b75842e 0x2da62aa8b6896ef 0x10325bcc1730c05 0xf344874b7b87a2) (w 0x254e2bf8952921f 0x1aaa5bec1710569 0x1bac1ac4b7f8cae 0x19d42ff4b818fae))) (q (q (w 0x2dde07b8b769707 0x17325c2c2d50599 0x19d43554b878906 0x255e07b89569713) (w 0x2e2e1ad81c90fa5 0x146c2744b8d85ea 0x25de07b8976971f 0x1c1a5c8c26b0d95)) (q (w 0x2e561918b938dce 0x2e5e07880f7001d 0x1c9a567c0fb159d 0x1caa5ccc2010406) (w 0xbba5cdc2010406 0x2e7615282a304e2 0x8040ff89fd1731 0x1f0e3be87c293fb)))) (q (q (q (w 0x1ef43fe4b9f848a 0xac25d0c48f0ffb 0xf4c2874ba386aa 0x2e8e1358ba2974b) (w 0x2e9e13882d5053d 0x2ea625f851b0a21 0xada5d5c6c70c05 0xac25d6c20103fe)) (q (w 0x75c3854baf8402 0x2ece18e8b929763 0xa8a5dac0430c05 0x116c2ff4bb78682) (w 0x2e9a5ddc4551773 0x1045da4bbd8682 0x2efe17f835a976b 0x2f0616a83411445))) (q (q (w 0x1ca25c7c4bf171d 0x2f161a68bc38dd6 0x1d045e3c7451159 0x22cc3ad88f29793) (w 0x1d3c47c4bc99792 0x2f265e488f11162 0x18ec5e5c3d30c21 0x12fc2764bcd8d12)) (q (w 0x172c2298724979f 0xd341c44bd18b26 0x2e161388b8497a7 0x2ec25eac01d0351) (w 0xe545e74bb183b6 0x12fc28d894497af 0x2f660c882d2928b 0x14525edc3490e51))))) (q (q (q (q (w 0x3e41694bdd81ca 0xed42c4851497bf 0x1a0a5f1c0e517c3 0x1bac3934be5904e) (w 0x1a2c1ec847097cf 0x126e2da80890936 0x2fa6214842d1215 0x1a0a5f5c1e3143d)) (q (w 0xcb44f14bed905a 0x2fc6372870697df 0x1efa5e9c31d17a5 0xe325f9c2270462) (w 0x6343094bf586a6 0x1f4c1ae4bf78d1a 0x2fe6366873c86bb 0x25aa5fdc4bf0a2d))) (q (q (w 0x42c29f4bfd978a 0x2ffe25a84d08217 0x2e92600c3550565 0x14525d2c51b097e) (w 0x30160728c03876a 0x6aa603c4230b09 0x159c2e4416d82da 0x302e2b389b89813)) (q (w 0x1fc257bcaf70a2d 0x1fd2606c5930b1a 0x2d9a607c5930b1a 0x14742744b67896a) (w 0x19cc3954c11897e 0x305607c893e9827 0xa8260bc4690e79 0xed428b4c198da2)))) (q (q (q (w 0x185260ec0e51837 0x227a60fc5170da6 0xf342124c218abe 0x309625f89269847) (w 0x64a613c32d071d 0x30a630a8611043a 0x30ae20980290815 0x1c2a616c0d909d5)) (q (w 0x2d2414f4c2f862e 0x30c60b981a69693 0x30ce1ea80fb0a29 0x305261ac4c7001d) (w 0xdcc5784c3784e2 0xfd422a85ca95e3 0xee45dc4c3988ea 0x2eee5dd85ca9773))) (q (q (w 0x208261dc045078d 0x30f632f839f0fc2 0x30fe26981e3003e 0x31061a781770561) (w 0x17fa621c1790569 0x2eec622c453089e 0x28c01180a09777 0x31260c082ca988f)) (q (w 0x1802625c5ad0a1d 0x1b8435f873d0ce6 0x2aac3094c4d8e0e 0x1c12627c71d0c22) (w 0x14341f04c518652 0x132a286c05508ce 0x10842c14c538182 0x3a40be45838b0e))))))) (q (q (q (q (q (q (w 0x3156331871a8b0f 0x28405180230101 0x28609d8a548047 0xf9a62bc0e505a1) (w 0xf4c5664c5988ce 0x31762bd84ee98b7 0x2c0a62fc6570be5 0x183c0ca4b038092)) (q (w 0x2bfa630c057043a 0x119c1f14c63872a 0x319e2898c658a22 0x31a633b83b90bfd) (w 0x21d2635c6750e55 0x17ba636c86d0c46 0x1bac4b54c6f9612 0x1cac39484570cfa))) (q (q (w 0x13042764c7189f6 0x2b5e56b88fa98e7 0xd2407282d102d2 0x5842f64c759226) (w 0x18a443b4c778cce 0x1c6c2f484ec98f3 0x31ee14f86d10dae 0x31f630880bd0c25)) (q (w 0x17aa63fc5e30bd9 0x320e3198c818bc6 0x3a589c21f1625 0x321e0778c8581ea) (w 0x144a644c0db1531 0xe9c2774c8b897e 0x2b0a647c529191b 0x2cd45244c918322)))) (q (q (q (w 0x14c0ca4b3584e2 0x32560b482d09927 0x325e31985e318f9 0x117a64cc67b0e49) (w 0x19ec1db845988b2 0x326e25f84e688bf 0x192c64ec5230dbd 0x275619f89d4993f)) (q (w 0x3232541c5251505 0x1b8c5564c8d8a4a 0x328e07d8c8a9943 0x32962a9858b0b91) (w 0x329e1968bb1071d 0x32a629a853909a5 0x13a2655c5e30db1 0x29c2656c4e70066))) (q (q (w 0x32be152829f04ea 0x1b2a509ca130e4d 0xcbc4d14cb184ca 0x32d62c880a09967) (w 0x184265bc2210261 0x32ee3498cb9879e 0x2a8a65ec2f91721 0xc9c1424aa38b46)) (q (w 0x994660c0d5197f 0x33160fa81669987 0x331e0ad82e10549 0x53a664c3d30821) (w 0xe9c2f94ccb8f46 0x14442338512999b 0x334628e8510999f 0x252a669c2e3053d))))) (q (q (q (q (w 0xd441c4494b8a42 0x13a422084ea99ab 0x336611d838c99af 0x256a66dc6730bfd) (w 0xd4448c4cdd8dc6 0x143c02a851099bf 0x3dc1ed851499c3 0x12fc28e8ce099c7)) (q (w 0x118c262842499cb 0x104c4ba85130a2a 0x104e02480530a46 0x17b24bac0f70a2d) (w 0x1b8c66f4ce78cc6 0x2400680dc99d3 0x33b62c88cdc99d7 0xa140a380c91035))) (q (q (w 0x99465f4cef8506 0x12fc28d895299e3 0x33d61ed851699e7 0x33de37a854b0209) (w 0xf5c2f1818b0c29 0x255e2d3895699f3 0x2cfa53cc26514f1 0x4dc1c74cfb8cea)) (q (w 0x7ee0fd867099fb 0x17ba67fc4c31339 0x16a42ee4d018bc6 0x34161a883869a07) (w 0x2a22683c3a70815 0xcb45084a8984ca 0x34261a882b29423 0x12243584d0b84ca)))) (q (q (q (w 0x7e43384d0d8482 0x34462628ce09a1f 0x1ac2689c6410dbd 0xca41414d15847a) (w 0xba613f82e89a2f 0xf4c56184131851 0x3b2209c5e30c7e 0xcc1524d198f22)) (q (w 0x17b429e83b30e2e 0xb940ad8ab30bde 0x34762c4872a9a37 0x320268fc3170711) (w 0x3245174c81874e 0x12543238d069a43 0x4ec1464d07879a 0x349609d83889a47))) (q (q (w 0x31fa693c3e30a1d 0x157c2684d2982b6 0x27b452381d09a57 0x326e1d38c9a9a5b) (w 0x34be26285af0a21 0x17aa698c4c50a21 0x33142f54d338da6 0x6f269ac6d30bde)) (q (w 0xddc1694d378312 0x34ee2bd84e69a73 0x1c6a69ec189059d 0x9c41504d3f8a9e) (w 0x7ce0f981669a83 0x35026a1c2d7053d 0x17ba6a2c2d702b6 0x178c5e64d4789ca)))))) (q (q (q (q (q (w 0x3526038840c979b 0x30d26a5c91f0569 0x353628a851107be 0xad41a580a913c5) (w 0x1a726a7c2b11882 0x9cc14e4d51842e 0x91c4b14d5382b6 0x10d429a841c92c7)) (q (w 0xd541ab896a9aab 0x356601a81669aaf 0x17fc301820902f5 0x35762f188309ab7) (w 0x11fc381842f07e9 0x187c6344d5f8cb2 0x33c06b878098d3 0x358e2af8a3c9ac3))) (q (q (w 0x359626180d90f05 0x34b61b9836d1a59 0x1092186c30d0209 0x2b926b3c493093a) (w 0x239a572c6d30d9e 0x35526b4c6230c52 0xa14382801d0f02 0x6da6b5c2830e0e)) (q (w 0xa126b6c031004a 0x1314625481d903a 0x35be19987069897 0x99413480210eed) (w 0x35c626782850512 0x189447383d31581 0x17c26b9c61b168a 0x18dc6ae4d758cde)))) (q (q (q (w 0x3a45be814e9abb 0x1efc3dd877f0f46 0x35e60f0870a9aef 0x35ee110846f0d35) (w 0x35e61998d790505 0x3a415a804509fd 0x35fe22783c89afb 0x26361a885911319)) (q (w 0x35b26c0c591120d 0xd8c6244d8383d6 0x361e1ca85f29b0b 0x20ea6c4c591157d) (w 0x146c612483b81b6 0x362e0ad8bc0984b 0x36360ac80250379 0x209a56cc18d15b1))) (q (q (w 0x253427e48278fd2 0x363e36b82a0929b 0x26726c8c1611495 0x1c6a6c9c4bf0a36) (w 0xe3c2a78657062e 0x122c09e85cd0d66 0x178c5e54d958482 0x366621883f49b2f)) (q (w 0x366e39e86cf0a2d 0x2afa6cec6cf0a21 0x1b8c6c44d9f8b12 0x1b8c2c887249b13) (w 0x121e24389dc9b43 0x354a6d1c55f1245 0x17126d2c2e10672 0x11a41f04da787d6))))) (q (q (q (q (w 0xe9c2764da98c26 0x36b66d488309b57 0x1b7a6d7c689189d 0x153c62a4db185be) (w 0x15745c34c5589a2 0x36d637486ca9b67 0x2f4422786c11391 0x1404575894c97a3)) (q (w 0xb4416580e50daa 0x18e46d74aeb8b22 0x12fc28c8b388c73 0x46408885c89673) (w 0x36de2a78cac9b5f 0x2cd20fdc44b03f5 0x12fc6684b3585b2 0x255e28f895699a3))) (q (q (w 0x20ba64dc51b1935 0xb5c41e482f8a4a 0x341e28d8d06907b 0x35ca419c6f11065) (w 0x107c6034d738c56 0x36e611c8c26980f 0x346a22fc59708bd 0x2403e4d1b8c9a)) (q (w 0x72c130407b80f6 0x107c256407d84be 0x2c071425f895e 0x15a45f440e181c2) (w 0x98623b845e81c7 0x107222fc0b51595 0x31b2256c5510aba 0x277c42a44af95fa)))) (q (q (q (w 0x2b2e07c889093bf 0xaac3c087fb0d95 0x24141df83bd01ce 0xe6c5f4c4fb09fa) (w 0x31b625984d10966 0x36ee17a82f70561 0x80451aca350c01 0xef42ff4dbd8406)) (q (w 0x28862588a209b7f 0x1b626e0c4fb07ea 0x1b142694dc38de2 0x1f24405859a9b8b) (w 0x13b420084e89b8f 0x155c2684dc9932e 0x372e3c08771083a 0x3736073826d0569))) (q (q (w 0x373e2b48a1b09a1 0x1344383801f17dd 0x11441fd4bef89a6 0x5426e8c3b71266) (w 0x1cb436c4dd383aa 0x2b1656286189bab 0x145a6ebc55f0b89 0xb6c1684dd98b4a)) (q (w 0x8243584ddb86ca 0x1b0464c4ddd83fe 0x34ee28c8d3a9bbf 0x1aac35881db16b9) (w 0x12f629c84bc9bc3 0x3b229cc2711a85 0x350e15982b10082 0x378e023804b0a29))))))))) (q (q (q (q (q (q (q (q (w 0x2c2d380f11a99 0x379e1e98ac89bcb 0x1c926a4c3a91a91 0x4aa6f4c6e90b2a) (w 0x24743934deb8286 0x37b63f783c8923b 0x37be2ca859712d5 0x17226f8c6d309d9)) (q (w 0x36c26f9c5cb0856 0x147442c4df58c9a 0x1d4c4654df790c2 0x1ecc0be4df9919e) (w 0x18d46cb4dfb8efe 0x37f61e086029b2f 0x8de5d0823712d5 0x2e8636d8df710ad))) (q (q (w 0x184a6ffc917059d 0x38062f181890c6e 0x1af2701c075107d 0x1e12702c1f503d2) (w 0x1dfc3d34e078ee6 0x1ebc0bd4e09829e 0x12143584e0b8f76 0xe3c1a58bf29c1b)) (q (w 0x4ec6044e0f8712 0xa7457d8a249813 0x2bee24289f0944b 0x5cc15a86c70c01) (w 0x5dc1ab89da9c23 0x131c07985109c27 0x2bfe36a8afe9c2b 0x385e0df80270371)))) (q (q (q (w 0x2cde42f8b3710a9 0x38666a683e30a29 0xa0c142801d1c11 0x386e0b185f29c13) (w 0x19ec39284510d55 0x165c1db84fa9c3b 0xd760e4835c9c3f 0x1852710c2d71445)) (q (w 0x38960c58e2387be 0x389e2c7858b0fe9 0x96a714c2030d05 0xb7c16882cd0302) (w 0x38ae06a89d284b7 0xdbc39e4e2d8ada 0x38c61cb89aa9c5f 0x2abc26880d3019a))) (q (q (w 0x38ce1df83b70966 0x2ba241dc2d71075 0x157c2694ae982d2 0x38de02583e09c6b) (w 0x259271cc77d0fb5 0x18c43094e3b8192 0x38fe56886189c7b 0x39063fa87e90791)) (q (w 0x25d2721c7f90fe9 0x17ec1584e4587be 0x391e0b982b08bf7 0x31b6371859118d9) (w 0x391a724c1730355 0x4e42e64e4784ca 0x300e60186049c97 0x283a726c65b12d5))))) (q (q (q (q (w 0x1b1c6df4e4f82e6 0xb2c64982cc9ca3 0x394e1de83f49927 0x4c272ac48b0d61) (w 0x51c6c34e5780a6 0x37b63c08dec9b0f 0x17aa52bca5705a5 0x1b2a6acc5ed1ab2)) (q (w 0x1c843654e598ff2 0x397607384fc9cb7 0x397e01980b7001d 0xf82730ca4f0561) (w 0x34ea731c5210a56 0x12fc6564d3b897e 0x26142884e658af6 0x399e27c82b6930b))) (q (q (w 0x25aa734c329070d 0x243447d4e6b841a 0x5cc5d589b09cdb 0x39c63c087ee9cdf) (w 0x2582739c3ab081d 0x52c0d649618eea 0x2b5e1de8ad69ceb 0x2bca703ce0700cd)) (q (w 0x2b5a579c3c501d2 0x1e8c3dd4ad782e6 0x1b942ab87029cef 0x5cc5d582b09cf3) (w 0x39ee13882f09757 0x315a73ec0cf0eed 0x399c7304c578692 0x399e0b983511cde)))) (q (q (q (w 0xa0a73fc05707c5 0x19e44b54e81828e 0x3a1637187049d07 0x3a1e28884b109a5) (w 0x1eca744c4b309a1 0x154c56a4e8b8efe 0x3a3e0b98b109d1b 0x3a4647d86c51b7d)) (q (w 0x3a4e24285910b89 0xf8a74ac58509cd 0x8f41c34e9780a2 0x3a6e28c85149d33) (w 0x59a74ec1470be1 0x154c2e24e9f8062 0x3a8e13382829d43 0x3a962c9867f0e49))) (q (q (w 0x207a753c55717fd 0x17f40d44ea98efa 0x1ff63fe84909d57 0x2a82756c34d17cd) (w 0x377c27d4aa18a3e 0x9b43654ddf889e 0x3ac6191896a9d5f 0x1de2759c2050355)) (q (w 0x1c0a75ac7bb02e2 0x1cf275bc6e50a6a 0xc843824eb986d6 0x19f43dd4ebb8dce) (w 0x3afe16b89029d7b 0xe1a760c1d712d5 0x76c3554ec38472 0x2602763c6b11d8b)))))) (q (q (q (q (q (w 0x99c1814ec9872a 0x15742e64ecb8dd6 0x3b3e3db87ac9d9b 0x1964381842b0d55) (w 0x114422a83f49da3 0x3b5607c8a8a9da7 0x13a2767cecf02f9 0xd343df4ed78192)) (q (w 0x2b8448c4ed986a6 0x543bc4edb8cea 0x37340d381ab01d2 0x3b7e2598dce9dbb) (w 0x17ca770c4570839 0x5ea201c4070806 0x5a430244078f6a 0x3b9635f86009dc7))) (q (q (w 0x25aa773c675157e 0x8343584ee98696 0x3bb607487789dd7 0x1eea777c19b13b5) (w 0x5e45794ccb9996 0x81410686009de3 0x276c0cd82829de7 0x1c3c94ef5870e)) (q (w 0x157c3834ef79a86 0x3bee1cd84d69df3 0x349277ec1e30d65 0x4f466c4eff865e) (w 0x330436489ce99b3 0x3c0e0a789649e03 0x6aa782c0d70ef1 0x3c1e1e4803f008a)))) (q (q (q (w 0x3c2622d84510d61 0x3c2e1c7832b1db1 0xe1a786c0210359 0x13fa787c38d0222) (w 0x39c46bf4f1188aa 0x3c5607487809e27 0x10741cf853517fd 0x86c0ca4f178fc6)) (q (w 0x1b2a78cc131009e 0x115c5714f1b8a6e 0x3c7e2cb84fb1e3b 0x2f9a6bfcd7f09f5) (w 0x3c8676c85971c52 0x155c5f84f238f76 0x22a43a188b29e4b 0x3ca617d826e9e4f))) (q (q (w 0x5fa795c3651709 0x3cb60d481ad03fe 0x2ef45e0803101bd 0x3cbe02281a89783) (w 0x3cc60a881c504dd 0x3cce38d86e10e49 0x5fa79ac6e70e09 0x374c0a881ab0386)) (q (w 0x10a42e64f379e5a 0x1bac2fe87269e73 0x3cf61a887269e77 0x3cda79fc8190d95) (w 0x1dd43bf87ad0f4e 0x10741cb8dec9e83 0xd4473382b702e2 0x12cc27f84550b2a))))) (q (q (q (q (w 0x39246e981a89e87 0x1dfc6f687a702e6 0x6a46e981aa9e8b 0x5c1f787709e8f) (w 0x3d2e12086b29e93 0x2f145f98f0b0719 0x22143a1888e9e17 0x115c4b54f4d911a)) (q (w 0x3b7c20e4f4f95c6 0x3d462ca85970dc6 0x3b827a9c4290ee1 0x3b64394872b0a6e) (w 0x8347a74ee18efe 0x102a7a7cae3120a 0x23ca7aac63b0946 0x17e43654f578eb2))) (q (q (w 0x106c29b8de90792 0x3cdc09b80669eb3 0x3d644f883c31e16 0x1eac3f287a90f12) (w 0x2c43ed87e30fc2 0x10c2178771073e 0x1ea43fd478989f6 0x2c40b486cb1e8e)) (q (w 0x37a433987770c32 0x1ebc79b47ab8a6e 0x1eac3de87f50f3e 0xfbc1de885d0bc6) (w 0xed42178789076e 0x1fd23c4c4fb0086 0x3d243b885371ba2 0x1e24073895b0ef2)))) (q (q (q (w 0x12cc27d8043085e 0x1d6442f4537920e 0x840d6823d0f13 0x216c4318537002e) (w 0x69c2fe817e8a6f 0x1c1420e81e10f6a 0x70c118832d08ae 0x3d3c5718cdd0dc6)) (q (w 0x10bc5e285370aae 0x241c25984fb0086 0x1eae3a188628a6f 0x14dc66ec86510b6) (w 0x12cc26984d5155e 0xef45f48f368a6f 0x1ea437189f107de 0x39025f4c41d0f6a))) (q (q (w 0xe6c00b80211d56 0x155c571845717d2 0x10c217875d10c6 0x2fa648384b309f6) (w 0x21943a28aaf10c5 0x216c29b885317d2 0x14de25984d309aa 0x1fec3cf87b51e6d)) (q (w 0x304c30b4be98bc2 0x3aae15686ca9827 0x3cd27acc151034d 0xedc4d54f35863a) (w 0x8d46384f5b8736 0x3b863c08ee09ebb 0x3d7e1e1816f12d5 0x3aa7b0c2f90d95))))))) (q (q (q (q (q (q (w 0x12b44f887950006 0x3c322a8c551085e 0x1d144324f0d802e 0x14da7b2c8631ec7) (w 0x14de25984d30ac2 0x2c767738b1d18d5 0xb327b3c1910c29 0x7425edc6e117b6)) (q (w 0xb341afc35f06c6 0x15642b589aa9ed3 0x4c5ea4f6b81a6 0x2a4069877697ab) (w 0x241c25984fb0086 0x6b27b7c5371edb 0x3daa7b8c013003a 0x2a41a8872b08ae))) (q (q (w 0x241c25984fb0086 0x3dbe29b88531ede 0x216c7b9c74310c9 0x3dac1e187fa9eeb) (w 0xd2c15588190d96 0x46408984b3070a 0x1dfc3c0856d0ab2 0xe1602180a901a6)) (q (w 0x3dbe7b7856d19b9 0x1aaa7bbc75d10b5 0x218a7bcc44f08ae 0x3dbc2b68f7b9eee) (w 0x34140754f7d84fe 0x2f147858bf30222 0x1dda785c0a910a6 0x3e0627d8f7f8086)))) (q (q (q (w 0x1dfc3ba878f1e15 0x134400f84fb0086 0x14dc48380a91efa 0x1eea785c4b304fe) (w 0x24145ca8337041a 0x3e0257acaf515c6 0x3e0e4838f818966 0x1eea7c2cbbd10a1)) (q (w 0x3ddc78542298452 0x2bd657a88629e17 0x3d1c7ad82af1305 0x10c3bf87a7072e) (w 0x3e1e48384b309f6 0x10c3bc8f0b15e9 0x2a426884fb003e 0x9fc29b84b3120e))) (q (q (w 0xc941444af59efa 0xdf45274f0b8292 0x841438289035a 0x9a4660437d802e) (w 0x10bc785837d1dc2 0x12cc27d804309aa 0x39f2770c84f120e 0x3b842694e7d81ae)) (q (w 0x12cc27d80431cfa 0x3412770c84f120e 0x1dfc3dd8bf3064a 0xdf426a4f7d8ef2) (w 0x18340b58f7d01ae 0x214c5e28ee101ce 0x13ec0218af5109e 0xa221bec9070966))))) (q (q (q (q (w 0x1072770c14903ae 0x1cac39484570dd2 0x3e260ed81ac9efb 0xf0c33a8de913e1) (w 0xd544c14f8b877a 0x5243b889151eb6 0x10c13280e712ca 0x1354217890709f6)) (q (w 0x3d024c1c4b309a6 0xfbc7c34f41803e 0x213a7c3c4b309f6 0x52c4c14af595ea) (w 0xef4796498392ca 0x35c3bb4f8d87de 0x2647034f8f8086 0xd545e14099835a))) (q (q (w 0x9940a489149787 0xdf63ae837c9f23 0x216a7c9c66d0be1 0xc847a7437d86fa) (w 0x9a414288630aae 0x134c26a842f09f6 0x15647af4f4f8966 0x3b843dd87af1e5a)) (q (w 0x6b41338ee183fe 0x52c00b82870352 0x10bc48384fb0086 0x3d7e25984d309aa) (w 0x9a414381491e9d 0x10c73e8f5f1f06 0x3d3e48384b309f6 0x2bd47a780d51305)))) (q (q (q (w 0x3e14427437d86fa 0x3ca422b87f09307 0x2bd63618a4f0e4a 0x13442e28f871ea5) (w 0x12cc27d80430ac2 0x3d3e7b689070152 0x1fc411a882b1c51 0x3df422b86eb0f82)) (q (w 0x5cc2ae872b0e52 0x13445b38b9b055e 0x7c00e8f710352 0x14dc7b68f4f0026) (w 0xdf425984fb120e 0x1bac17a87289e9f 0x12cc4e78f4e9ea7 0x1a2459e437d86fa))) (q (q (w 0x3e343b84f4f8c62 0x1dc42ac8f5a9ebf 0x3d7a7c1c42f0296 0x135421787750f5a) (w 0x12cc27d804309a6 0x3b840d64f5f920e 0x99c7af80170352 0x13542178f83050e)) (q (w 0x12cc27d804309a6 0xef47214ee1920e 0x1fc479f4f5f876e 0x1b2a79fc3b71ebe) (w 0xf0c3778f83900a 0xe7c4f887db0fc2 0xd0c2ac831f1e7e 0x3b840018269050a)))))) (q (q (q (q (q (w 0x13ec26984d5085e 0x1bbe1be85370966 0x3b8611a822b0f75 0x1fd27c3c4350cc1) (w 0x8a27c6c5690aae 0x191c2f942298466 0x381c0d44f958cc6 0x1de43dd822903fe)) (q (w 0x3a8e1908ea29f2f 0x3d061de83ef1e81 0x3e3e27d80a91f1d 0x1bba7ccc0a90eed) (w 0x201478d46ef9eda 0x134c26a842f1eb6 0x3c6e1de84b304ca 0x134c26a842f0ee1))) (q (q (w 0x353e0b98d4e9edb 0x259238cc7190be1 0x3db27cdc0d70296 0x3e6c3bf84b31e36) (w 0x3e7607380e901aa 0x13447cfc4310e15 0x3e863bc8f8d1b96 0x6b41f78f6b09a1)) (q (w 0x381c09b811c9f47 0x105c20c8f4501fe 0x12cc1c284d10ee2 0x3a407387790f2e) (w 0x3e9e17f86ca9f4b 0xc0408e4fa98562 0xab41c386cb027e 0xfac7a38097055e)))) (q (q (q (w 0x20c7b584d107de 0x5440ee81df0386 0x1e743cb878d1f46 0x1e363bf87a70ef2) (w 0x1b2c5f986ed1eb5 0xfbc1cb8f47055a 0x1e9c1bd8f6f09a2 0x1dfc1de88050f1a)) (q (w 0x13ec7ce8537076e 0x1bbc48380e701d2 0x4fc08e4fa38966 0x8a40eb81d91f57) (w 0x1b2c18086ed0f76 0x3d6c7a3816b055a 0x3dac26883ef072e 0xef4402878d1f46))) (q (q (w 0x13ec7ce8537076e 0x1de43ce87970966 0x3a4073877f0f4e 0x3e920ecc6ef120e) (w 0x69c3dd843303ba 0xabc1a7834b0ee2 0x12cc1c28f0f09a2 0x24ac07480e70ef2)) (q (w 0xe1648384b309f6 0x3d1426884170ee1 0xdec11d8e071ede 0x7641c280e901ce) (w 0x12cc27d8f9d0a6e 0x7661be86ef120e 0x36ec15882fd0239 0x381c047822904d6))))) (q (q (q (q (w 0x10cc6f68f4502e6 0x1de42678771082e 0xdf40ec892a85fb 0x3c94372810a83b3) (w 0x3d62085c56d0966 0x3c1c7d08173066e 0x38cc3b882fd082e 0x7642b684d10216)) (q (w 0x12cc27d8f9d0a6e 0x1dfc3d387810fde 0x1bbc48380e901ce 0xbf6361870283b3) (w 0x3e7429b80d303b1 0x12cc377890709f6 0x3cfc7b0828483b3 0x12cc7af8f5b04d2))) (q (q (w 0x1dc47a48e7486fb 0x228c7ca88ac870b 0x1bbe53181d88ddb 0x3e623c6c56103b1) (w 0x381a3cbc043003e 0x10a47a285c70272 0x1e5c6d38771082e 0x134427d801f0086)) (q (w 0x76425989070152 0x7663c686ef0a6e 0x14de3a1874111bd 0x99c5f945c790c6) (w 0xdf61df837c8ddf 0xa1a3c6c04f0329 0x40a583850dde 0xdf61be89f10006)))) (q (q (q (w 0xe1625989cf0b8d 0x3a722e3c3171539 0x9a438d82870d9a 0x153c6b880eb062e) (w 0xfec1cf4797872a 0x13e43cb80010076 0xdf427f4797885e 0x1fc43c887df0f2e)) (q (w 0x23942c785bd1c4e 0x23e447986630eb2 0x1354654842f070a 0x3d6a1bec4b309a6) (w 0xdf21c2c397077e 0x3cba1bec1d901aa 0xec0d44797807e 0x1e5e3cb84ff0082))) (q (q (w 0xc9c66086ef070d 0x10bc377c7f11db2 0x35426984d51e16 0xdf40ec85950b2e) (w 0x1d6c454437d8966 0x218c3cec85f0eb2 0x7641be8bc90b22 0x16f4377859a86fb)) (q (w 0x2d743e486b31016 0x13546548f0b085e 0x1bbe11e8f0909a6 0x10a454ec4310d65) (w 0xb40f94da793e2 0x2d5454e841c83e7 0x12cc06a86ee953b 0x3c9a1bec37d03b2)))))))) (q (q (q (q (q (q (q (w 0x39d643186ef9ec6 0x3cbe3a287431151 0xdf425989cf1ce9 0x3d1602f83fa9ceb) (w 0x3d660a483310511 0xdf47adcf7710a5 0x218c73a81d90b22 0x2ce07380b286fb)) (q (w 0x1b2c22d86051009 0x201c78d841d02d6 0x3db43c08f911aee 0x43405980070efe) (w 0x32a46be8f9b063e 0x13542178265050a 0x25940a484b309a6 0x43607384fe8167))) (q (q (w 0x13e415a81731bd9 0x76406a80b2900f 0x2fcc0b640b386fa 0x27c43f8896b00be) (w 0x207c113877c82db 0xec020865f0356 0x114422d84ff1a2a 0x18120b6c16d08aa)) (q (w 0x1a2471e437d82de 0x10c40b64e3d8bc6 0x12cc5d98f250e16 0xefc02f83f882db) (w 0x12cc1a180b29ceb 0x2c3c1f78f368167 0x1e040588f1b89fe 0x3cec27f4f37873e)))) (q (q (q (w 0x202c3c780eb0b36 0x1fc43d98f2d0f92 0x37841224f3b8352 0x13fc1c480950bfa) (w 0x15442de85bf126e 0x7140e382f71e76 0x3ca40d481ad1e5a 0xe6c00b801b04de)) (q (w 0x1f6c79b80030042 0x10743d387b30f8e 0x10bc65487f10f7a 0x6e25984d309aa) (w 0x8400b87b11e59 0x2c407587770f26 0x115422d84ff0bfe 0x12cc26a86c70036))) (q (q (w 0x2563d38f308037 0xe7c22a84511e89 0x1e5c04a87e10fe2 0x10bc00d80050002) (w 0x12cc26984d51952 0x371a00dc0b303b2 0x3d5c4724095885e 0x218c0e3cd150a6e)) (q (w 0x25604a845108b6 0x2fcc2fe8ed917cd 0x6b40d484ff0462 0x8400b80eb1e5a) (w 0x216a137c7b30006 0x19d47c145518f12 0x7840d647898e3e 0x345435683f316ba))))) (q (q (q (q (w 0x1e4e3f8823d0f12 0x27c43c9855110c5 0x1fc43e4878f04de 0x32a400d80950b2e) (w 0x134c26a842f03b2 0x1f843d3401b8966 0x1041fd8f47073e 0x115422884ff0076)) (q (w 0x10427f40958002 0x1e9c1df805f1e8e 0x404a87f113e2 0x1e4e7ad886284df) (w 0x134c217826f0036 0x76405984d51952 0xe3a00dca870966 0x1f1e08c87b18226))) (q (q (w 0x2a43d387b31e35 0x1ddc7a084fe926f 0x1dc478dc01f0966 0x3cc67c288529e53) (w 0x9bc3f889371e35 0x24de259801f072e 0x13426d3cf711b4e 0x1f1e11e8da70f8e)) (q (w 0x24de00f893713e1 0x154279bc0cd1ed5 0x165c2ca84b30f8e 0x3cc4427455199ba) (w 0x76443180c90aa2 0x13422a8c01b0166 0x345411e85bd1b4e 0x1d0444086731112)))) (q (q (q (w 0x1bc41bb87450e7a 0x1624259888f10fe 0x1f1e2c585910b1e 0x163c49b842913b1) (w 0x13424ecc4cf0b16 0x12cc4ec8cdd8ac2 0x218c06487c71e62 0x2cc0ec801b0aa2)) (q (w 0x341408a838c8037 0x1f1e31885ea8aa3 0x23cc2f189d98cc6 0x3c226d3c53711da) (w 0x116c56e8da7047a 0x3cc66e38da788aa 0x2fca5b0c0e716c1 0x6b4118823d1e42))) (q (q (w 0x20ac3c08021002e 0x165c13787f1083a 0x3cc41a88e6716c2 0x1d14454482b872a) (w 0x9b472d8b609e43 0xf2415684fe9e63 0x841cd80170352 0x201479886cb0f02)) (q (w 0x6a279dc5970966 0x37343c08021002e 0x6b411a879c9e83 0x1e046f78021002e) (w 0x201479d8f310dd6 0x1f9c7a0816b02e6 0x9bc3f887c9083a 0x20ac37785970966)))))) (q (q (q (q (q (w 0x134c26a842f1952 0x3c3a415c8630966 0xe146f64f3b847a 0x4c1fe4f45803e) (w 0x3d6e01f8f469eaf 0x3d6c27f4f6182e2 0x1e843ba80e902e2 0x3dbe33681669eb7)) (q (w 0xf227c1c23d0d65 0x3d847a087e502e6 0x3c5c1cf87a90fb6 0x195c74e4f178832) (w 0x3a7611e86b3035a 0x178c74e89d911e5 0x3a7429b49d991da 0x27643a188dd0bc6))) (q (q (w 0x3c5c1f58b0f07de 0x7c1ca84b309f2 0x1b2c1558f3a87d7 0x69a4ecc7fb0a6e) (w 0x8f46a786b303c2 0x3d1c29b86c707e6 0x276400f81730c06 0x1dcc3cf80b30f02)) (q (w 0x12cc27f80e90152 0x3a43b88865003e 0x14ec1f584ff0152 0x2cc0ec84b30832) (w 0xe5c1e443eb803e 0x13fc0b98dc70a6f 0x1fac00280e71b9a 0x166c405880d1eb6)))) (q (q (q (w 0x2cc0ec84b307d6 0x20ac1ca8da7003e 0xfae0ec80b30036 0x14d422a856b1b8d) (w 0x202c0698f5a93b3 0x13fc05485350b36 0x20ac25984d113b2 0x114422d81c693b3)) (q (w 0x2cc00d83eb13b2 0x5c43c041c783b2 0xd445b08f43056e 0x89c1188f2287d7) (w 0x3cec3bc877f1e1e 0x3d6c41283eb01d2 0xd445b084b3003e 0x44c1c443eb9cce))) (q (q (w 0x353e26889d98232 0x20ac259835107d6 0x369c0e388629b4f 0x71e0ec80b30036) (w 0x22243e3c5e30f8d 0x2e7a496c887125a 0x1e8c5d6822903aa 0x1e5c7b08f0704d6)) (q (w 0x1f9c7a283851afa 0x369e00f84b31eb6 0x20143f685370fe1 0x12cc6d380051e62) (w 0x14de27c85970b2a 0x3c1c13587a31dc1 0x3a763f38d7d1ec2 0x12cc7ad8f45070a))))) (q (q (q (q (w 0x19743564f23803e 0x1fe43dd8ee10fe2 0x5ac3918355100a 0x3c8c6e68b611e62) (w 0x165c2ca84b30a6e 0x1bba29bc82b0dde 0x3daa377c6ff038e 0x20ac27f80a901d2)) (q (w 0x76437785970166 0x12cc37f801b09a2 0x200c3758b909e63 0x8d43f387ed0f7e) (w 0x47b883c9175a 0x3d6c74e8dec9e77 0x39d479b4e9d9e76 0x3cec74e879c9e77))) (q (q (w 0x12cc26886ef0b2e 0x20ac0e38f3109f2 0x76405986ff0036 0x6c059882b019a) (w 0x3b823cec1d90dfe 0x1aac359878904d6 0x67c5d182289d3b 0x3eaa5d1c7791c0e)) (q (w 0xc047cb822903ae 0x3d1c15686cb0dd6 0x1e643bc8dd31746 0x3cc63b9879f000e) (w 0x1efc04c811103cd 0xac40b5819d0106 0x1dfc36586eb0e42 0x51c5db86ec8133)))) (q (q (q (w 0x67613182ad034e 0x20c08e8097027d 0x6ac48a816b03ba 0x2643758301035a) (w 0x3a74798819d0d96 0x10a41cb84310866 0x133c1ca80c9083a 0x1e643bf87790f02)) (q (w 0x20e00f80a9000e 0x107421484311d39 0x1e6c3fd8083125a 0x1e043bc877f0f16) (w 0x13fc05480e91eb6 0x1e741ca801f0a6e 0x2cc00d882b0966 0x165c2ca86ff038e))) (q (q (w 0x2b72041c1d90dde 0x98c40382b10e46 0x51c37683410546 0x10c45d18e9d034e) (w 0x12cc20e8429072e 0x165c2ca80c9038e 0x1de47a083950dde 0x1dcc3cf8f470efe)) (q (w 0x20c0b98dcd15e6 0x764059882b003e 0x2cc42786ff0036 0x26679b84d0812f) (w 0x20c0b98af3012e 0x12cc41586ef0b2e 0x1bfc00d80b303b2 0x25e1358fa88107))))))) (q (q (q (q (q (q (w 0x2054114819d0d95 0x1bfc7a38e07012e 0x1dcc3cf87790f02 0x381c12281ac812f) (w 0xbe40a8811d0272 0x1b2c40a8301038a 0x1bfc04b816b055a 0x1e7c00387990f02)) (q (w 0x80c34340078ee6 0x10cc00386ab0d66 0x13fc21483970862 0x1e047a287fb083a) (w 0x20c2c585910b1e 0x133c1ca80c903b2 0x7c7ad88250f8a 0x12cc05986ff0036))) (q (q (w 0x13fc7918da6800f 0x2cc259800701d2 0x162c2c786ff0036 0x223a003c1d90106) (w 0x1b2a04bc8810e8a 0x200c3eb811d977e 0x3cfa09fc7e70fde 0xf241cb8f5f1f4e)) (q (w 0x2d8427f816b027e 0x1407380ab1b9a 0x2cc2598097000e 0x16442c786ff0036) (w 0x1e0ec80830b16 0x1a14363820d0561 0x25e0b98add0c06 0x10a41cb8e4b1c0d)))) (q (q (q (w 0x20c2c5858f083a 0x3d1c7a084cf03b2 0x373457987730f3e 0x6c00f81730166) (w 0x12cc66e80070dfe 0x20c2598a530106 0x4ec79c841c800f 0x3c1a09fc01f0f02)) (q (w 0x10a41cb85cd0702 0x5c413784ff056e 0x3d6c3f3813f01d2 0x1bfc00d80b30966) (w 0x1c0ec858b0b1e 0x67600f84cf0106 0x79e40188170d95 0x1f9c1e483971e7d))) (q (q (w 0x2d8427f834b03ce 0x67400280e70156 0x163c37f801b0966 0x764041858b0b22) (w 0xaa4365419d800e 0x32f45f98819071a 0x12cc0ce8cdc83cf 0x79c7a0419d8106)) (q (w 0x1fc413788051c1e 0x13542df855d095a 0x2cc259819d09a6 0x16442c786ff0036) (w 0x20c00381d90b16 0x10a41f98770833b 0x1e7c26885cd1e8e 0x2f543b985610276))))) (q (q (q (q (w 0x15747a0841c83cf 0x2bcc0f384d309aa 0x1c0ce81731b9a 0x6c041858f0b16) (w 0x2cc0ec84b30dfe 0x2ac08e8b60800f 0x7c7a0878102d6 0x1fe413780838fae)) (q (w 0x16442c7841d1c4e 0x4442e6411d8b16 0x218c0f3c70b033b 0x133c00384290862) (w 0x2cc0ec84b3023a 0x10a421881e6823b 0x47400d893703cf 0x7642c5858f0166))) (q (q (w 0x7840a8411d899e 0x12cc08e8cdc8453 0x1b2c17b87b8823b 0x8a43cf87a50bc2) (w 0x24dc29d8eb71e4a 0x1e5c002801f0036 0x12cc0ec80b3012a 0x1b2c1f78be8848b)) (q (w 0x3c6c05480ab09fe 0xaa600f80b30966 0x2ac3ed85e10d95 0x14ec1548dcb073e) (w 0x2cc0ec84b3126e 0x2ae122801f0036 0x9140558f991e21 0x2ae259801f03b2)))) (q (q (q (w 0x104122c03b1e8d 0x1e5c6e98f0709fe 0x3e641e484fe8553 0x20343d087eb0552) (w 0x10c4145859b1016 0x2ac20b8419072e 0x6c05981d90966 0x2142055c01f099e)) (q (w 0x47405542f985aa 0x1a1c11586b28157 0x15b426843018d56 0x12cc00d80ab07df) (w 0x13fc1df8f168037 0x76425980e904de 0x1d3445640ab8166 0x78c32f44339166))) (q (q (w 0x69a256c7031e4a 0x12b477083010452 0x2cc1568f4707e6 0xab613581d90a76) (w 0xcdc38481e11f11 0x3d247a3816b0f7e 0x1b2c13582ad09fe 0x1fec20e879f0a76)) (q (w 0x1dfc3b888231ea2 0x2ac3c087790ee6 0x2cc7ad882503b2 0x1d4443240ab8966) (w 0xc0642d8433055b 0xc047848b951dc1 0x2ac2cb80950ef2 0x76405984b3019a)))))) (q (q (q (q (q (w 0x7c267801b023a 0x20a055c00710c6 0x1e8440187eb0552 0x166c405880d1026) (w 0xa2c4314083803e 0x10641cb84310106 0x76425980ab082e 0x6c08e80070166)) (q (w 0x218c25983ef099e 0x1b9c5c8401b800e 0x1c1c19b865e8107 0x2ed450686bf0e06) (w 0x2c3c1de805f103e 0x10744f887bd0f02 0x162c2c780cd03ce 0x34ac00f855f03b2))) (q (q (w 0x8940d340ab8966 0x4761528393028e 0x1c43180ab0035 0x5d412284fe8157) (w 0x79e3d08775078a 0x916432874f10bd 0x472154c14510b5 0x2e5432d8317169e)) (q (w 0x166c1228eb71e4a 0x202c2b680c903b2 0x2cc06680d303ce 0xaa45b682f90966) (w 0x2547cc84fe823b 0x214a04ac41708aa 0x254055801b023a 0x2cc069856d09a2)))) (q (q (q (w 0x2cc42784b303b2 0x1b8c76f8936812b 0x134404a85950b2e 0x2cc0ec84b30ada) (w 0xac433c835a812b 0x116c3638097172a 0x25e0b98add0c06 0x11541de8f170b35)) (q (w 0x202c3e780ab012e 0x1e047a88f5b104a 0x2f542b684d103b2 0x5cc6e68af30166) (w 0x218c25980950036 0x8941c9401b800e 0x218c00d8aae812b 0x3d41684007800e))) (q (q (w 0x4fc653816c8037 0x163c066813b065e 0x1c2af81d90b16 0x25e2598d2b003e) (w 0x1c2c218826f1e51 0x15b419784d11e4a 0x76425980cd01a6 0x69a055c0070166)) (q (w 0x2fcc1148f0f055e 0x1dcc3bf84ff0f3e 0x1b0c2cd8d7d08aa 0x3c94383870b1016) (w 0x15b45ca832f1eb6 0x76425980cd01a6 0x2ac04b80070166 0x2ac1f583ee812f))))) (q (q (q (q (w 0x2cc0ec84b3012e 0xd3c3df4097800e 0x25e04b8aae8157 0x10a4066826f027d) (w 0x15842e684d309a2 0x163c05984b30276 0x25c0e381d90b16 0x3cdc26a4007800e)) (q (w 0x2ce003884c812f 0x214c432875110b5 0x4fe1328d7c823b 0x36cc57d416d9ac2) (w 0x2bfc38541c78b9a 0x331c0ad83170542 0x13440ecc39505c2 0x218c06480b30966))) (q (q (w 0x35442741e79246 0x17b20f3c1e7048b 0x9be32481570cce 0x20420f3c1e71245) (w 0x199c2f94301872a 0xa8a1f5c64902ae 0x17cc36a8657185e 0x79c42944338bde)) (q (w 0x1cf20f3c8531ec6 0x12b636882730d22 0x1efa0b6c4b302d9 0x10ca29bcbb3194e) (w 0x324431815b0c92 0x12cc26883951246 0x3a042f944338166 0x157638386570d86)))) (q (q (q (w 0x213c32483290e16 0xe54059843310c6 0x1b6c3b784b309a2 0x356a219c37b0b76) (w 0x8041c4459b976a 0x1c2a29bc537071e 0x10cc0f345e18652 0x56c3278c6e8867)) (q (w 0x1bb636182828d23 0x1bbe4278a0110c5 0xe7a384c2d70165 0x14dc09b80651ba2) (w 0x1dcc3bf87e30f0a 0x14de074832f0f02 0x12cc26884310615 0x13fc05485368e43))) (q (q (w 0x7c0f3800708aa 0x14de49184b309a2 0x14dc6e3832f1e49 0x1c840f3843310a2) (w 0x18dc680453783ce 0x14de29b88628e43 0xa0c70481d5070d 0xc6419287be8f17)) (q (w 0x1e7606a888c8f37 0x3243d2cd450165 0x217229bc5371246 0x51c2ff85f30c6e) (w 0x195c141845508b6 0x1afc2f083291b8e 0x10cc377884f0d86 0x12cc0f384d1072a)))))))))) (q (q (q (w 0x213a219c0b30a6e 0x134421984310bc2 0x10ce29b81e70966 0x79c219853b0ddd) (w 0x1bb438344338a6e 0x14dc07e888c8a77 0x71a219c4b30866 0x1344269801f0276)) (q (w 0x79c2c5858f0966 0x192433185f2838f 0x217c0e38f7483cf 0x56c268839503ce) (w 0x71e25984330166 0x134a0f3c3bf09fd 0x71e25981c7048a 0x20fa0f3c0e903cd))) (q (q (w 0x248a219c5cd0916 0x15840e34537848a 0x1ee60ad8e208ddf 0x3122401c15b0e41) (w 0x94c0e8480786de 0x1bbc42d424b8496 0x202e3cf814e8ddf 0x2172406cf7310c5)) (q (w 0x1d4445848119aba 0x204c3a28f269027 0x203437748138b76 0x22aa0e3c1c70ada) (w 0xdb40e846ef9aba 0x81586e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,57180443811881),(13,855785096552431751),(17,62871669684270893737582734),(61,109962438246537),(62,1080969475564830864),(65,563003834994483255),(70,113260906021007),(74,7121298999747529670705),(75,3431477248763514880006),(76,3136315830585585213446),(80,53332622876737),(85,14905261980171605827628),(89,92365956767829),(94,1121523314164293729),(95,1139534965237235890),(97,100067639189659),(112,14228553877),(113,68725181653069),(126,50583239802933),(128,572010484829167686),(133,4612109406825978961941),(134,391858252256043027),(142,8456503360),(159,391858251249393671),(182,15089828512194930057237),(206,436899746759024661),(227,4649124499310699536469),(228,220455974060076),(236,58337349278950249812688965),(243,391858252457369607),(249,98967322140813),(253,138554573168781),(259,30239925592079),(276,1315111018065862660),(283,18611017558423014092934938014148599854),(290,12080291861),(293,132503634845865),(294,106115355779217),(301,9187334333253415149718),(303,1080987069898621072),(304,572019280922140745),(311,132506319167657),(317,828762948898046100),(318,900799097895395409),(325,69827377856604),(326,35737685065760),(340,12953329760),(342,15101075582),(348,108308070047826),(372,864792845495894069),(380,106115288703030),(382,68726725247027),(384,8338666980381257408572),(389,68726725247041),(390,119859586490514),(392,138004615659709),(393,124258908332187),(413,139101174472878),(417,68725181661237),(430,4648863265240792809516),(431,106115691372716),(432,12953575596),(436,8006751685094735937600),(439,140200551833772),(446,4058752127206894723113),(450,27204041057644087159070738),(501,132504305901737),(503,68725181661252),(513,1062960026334036105),(515,15089679871965743341574),(521,9187518998432269648040),(526,224306412503116),(537,648580475258634272),(556,38387453479846891496267846),(558,1121515067961442473),(559,972895730300788883),(579,563003284634468369),(589,1085494518219399313),(598,77077913330979720920457388),(599,1035937876733272169),(606,14757823148216879308818),(621,1139538264241840324),(641,1126024165750956215),(646,122608969900183),(667,98962221228117),(668,846777347407683732),(669,563000534983155748),(670,1139538264241840292),(680,4685891865225860669488),(686,70124929224335269256724533),(705,138553499295956),(707,727939573918184966781059522583),(717,727940178971584252433408524311),(739,103914922221588),(752,563009333223759925),(765,4095641109555126394930),(774,571992890495377446),(796,1148554810352263394),(840,7416473924325422211220),(861,9298280533713791295624),(886,67623992074276),(887,7305775444934093750336),(900,6826119565517125247061),(908,9335070436322008604836),(912,127006747730084),(919,201766424133708),(920,91812912316438),(952,2804229396311381688324),(953,213856219611140),(954,216055242866692),(955,243207025469734916),(956,218254266122244),(957,414377898519330836),(958,213858904293420),(959,222652312633348),(960,224851335888900),(961,7748447747163028619411),(964,122106193763040056035655730),(965,160950945671151469604966121478),(966,1035923583082487951),(968,3252503),(969,8322285632),(970,3350807),(971,3837314625581896466439),(973,1819489987679658030),(974,1135006070466060309),(976,3219749),(977,3252517),(978,6752323563881090441301),(980,3350821),(981,17114603644),(983,3252519),(984,418870503500283925),(986,3350823),(987,216057927548972),(988,103366375415977),(989,217707194990636),(990,213861052039244),(991,222105241501740),(992,224854020571180),(993,167679415926828),(995,132506990731460),(996,216060075294796),(997,220458121805900),(998,3187007),(1003,3350847),(1004,8523251547150365327510),(1006,3219781),(1007,3252549),(1008,3318085),(1010,3187015),(1012,3252551),(1013,3285319),(1014,3318087),(1016,222657145061452),(1017,14942268070955837972498),(1018,217709342736460),(1019,14647120165776485146642),(1020,26643054691),(1021,27381252195),(1022,33853465129440271045066768),(1024,3318097),(1025,127006747828393),(1026,27112816739),(1027,77075810226508335091646633),(1029,1747420847360221188),(1030,15100526716),(1031,3318111),(1032,108863933456486),(1033,1148541608494334016),(1034,12819292332),(1037,65289853454961072554352700),(1038,18135842856281024290144260),(1043,3006791),(1044,18135842856281025699545094),(1047,1085491219550249096),(1048,8560329705973257527465),(1049,9408969986663807099028),(1050,9408668240540568223894),(1051,972894627433177157),(1052,14647138180724011745284),(1053,7859137233649826865285),(1054,824258248953725061),(1058,8855301925678172479529),(1059,1121499673590669476),(1136,1116981226327769152),(1149,463922444504809545),(1150,463924093772251215),(1151,8855473083358559150134),(1152,105007051849766),(1153,855785096552554646),(1154,69827377741886),(1155,51682885672982),(1156,67626139820100),(1157,563009333223923780),(1158,69825297276990),(1159,9408812373322977894601),(1160,3837386676579804168214),(1161,463922444504735766),(1162,2576009637332894140240437096529924),(1163,1071984270166614182),(1164,572024230469492798),(1165,7859263343236157448361),(1166,572017629976780822),(1167,51682885394454),(1168,34088551882774),(1169,50583374045204),(1170,1013428127551529110),(1171,7969952822025367494789),(1172,17114832960),(1173,8456732736),(1175,136897519943744),(1176,119305065365576),(1177,51682885673030),(1178,192970331111500),(1180,140200551858348),(1181,4464621033075656753200),(1182,1148519072331514006),(1183,1148519072331612310),(1184,15637348424),(1185,101709120978984),(1186,1040449725718405270),(1187,8560329705974398525606),(1188,101712879157288),(1189,1121520016703504534),(1190,572017632124526614),(1191,968384434159108228),(1192,101716972797992),(1193,9335025395928628043977),(1194,1148519072331636886),(1195,123709488177287),(1196,1148536666665328775),(1197,572024229194113079),(1198,76171182117836391251017861),(1199,837769048171552933),(1200,387322213545590788),(1201,106115355779241),(1202,30240126828564),(1203,5132068656567198261872026636910624),(1204,96113661366432238636785710),(1205,3320765255823988736044),(1206,98416291004548),(1207,959370087072440467),(1208,959366236432547972),(1209,105007722922016),(1210,999917328870719623),(1211,972895731106521223),(1212,572010484829126688),(1213,100617327526020),(1214,7010591510958125162646),(1215,972895730301034646),(1216,47834460618772),(1217,1139516818529370164),(1218,67103352950426848959185046),(1219,9335052421375286984858),(1220,382843355748802580),(1221,33854018585810625662386222),(1222,4685909891719199383574),(1223,72845197092194933510815880),(1224,88517196349520),(1225,68727664771125),(1226,68727664812085),(1227,117110136283270),(1228,1144052860663316655),(1229,83023128215684),(1230,972894631594893460),(1231,508942496181854240),(1232,508960090515800137),(1233,69827377725500),(1234,1044959372391325892),(1235,72544109484064626829803720),(1236,136901613240372),(1237,3320765255821304053764),(1238,572010483352526896),(1239,68723839205408),(1240,571992890495352870),(1241,563012082338373673),(1242,572025878327337013),(1243,32989040255012),(1244,68727664771137),(1245,436884902009765905),(1246,508960088569380881),(1247,1044959372659728548),(1248,1044959372659728421),(1249,1017933926738911410),(1250,70125667467947571225436293),(1251,45633759518740),(1252,572010484829143110),(1253,1080932636555747369),(1254,8560307180828496044165),(1255,53332018872373),(1256,16711123008),(1257,563000534983155732),(1258,869295895300423853),(1259,508960090515644448),(1260,51131653275669),(1261,34088551882790),(1262,68725986951200),(1263,109960826789897),(1264,100615448477828),(1265,2140029502323630850052),(1266,7121298997547969544253),(1267,3320792278522472734724),(1268,9298240004618700030148),(1269,623994324093810174514053849224),(1270,139100905971886),(1271,1067421839351357493),(1272,3320765255824928448516),(1273,68723839320112),(1274,81919790981188),(1275,563012080190865449),(1276,869295895434641558),(1277,1080932634408239145),(1278,69822679752751),(1279,508942496047636512),(1281,508960090381426720),(1282,4612194960922965778464),(1283,140204578291884),(1284,4169432570756484874248),(1285,4169292959168036388872),(1286,4169401049959085973512),(1287,30240126844950),(1288,563017031214440493),(1289,38388007008284184792236081),(1290,508960090515308561),(1291,8560307153885360521301),(1292,201764276387884),(1293,563017029805252677),(1294,1747458235386396716),(1295,4132561614353581309996),(1296,990909025942659141),(1297,846777897297813668),(1298,6936804533563036868742),(1299,1040433780048076967),(1300,1067469673342738564),(1301,1067469673342738569),(1302,67623992074260),(1303,32989040254996),(1304,562985691240636436),(1305,4169432588350818664516),(1306,4058752127206357917734),(1307,563009333223923732),(1308,106115557138606),(1309,68725651431484),(1310,563000536661000252),(1311,1121499673590669445),(1312,53332018855968),(1313,900812295524917382),(1314,828761849185280148),(1315,1139548159443697837),(1316,1121500773102297238),(1317,1139538264241578148),(1318,108307600261140),(1319,69825297104947),(1320,436895898602676292),(1321,53332018872340),(1322,53332622876704),(1323,60151070112832410555760727),(1324,563003286044188704),(1325,1148555359906652350),(1326,140203706245310),(1327,14462535618802949210158),(1328,47834460635158),(1329,53332153114677),(1330,314473646348514927369418973228),(1331,972894631594008597),(1332,1121523864859910328),(1333,117112149426308),(1334,99516876472454),(1335,1044959372659425413),(1336,108312969494662),(1337,1148524020133961878),(1338,572010485164728352),(1339,1148555359906676919),(1340,68723168157716),(1341,572010484829044787),(1342,69827377766453),(1343,855785096552300595),(1344,9261305965378909757502),(1345,1013430876733325513),(1346,1126024165952250003),(1347,53332153114644),(1348,68725181440053),(1349,1013431976379195542),(1350,563017031214342189),(1351,292766963879641105),(1352,4649007398023202455628),(1353,508960090381090833),(1354,1017933376647291026),(1355,76169411045734638519992468),(1356,828761849185075333),(1357,138551351550127),(1358,1010193228048634083570570797104),(1359,8560307171473184170004),(1360,8302025743298780012704),(1361,68010194893611054185111712),(1362,1067415241476603952),(1363,70125667467947571225600133),(1364,972895731307806868),(1365,1121523314164293758),(1366,68727664713781),(1367,68725315903508),(1368,68725315903541),(1369,1121523864994226360),(1370,136903694819512),(1371,136904298799288),(1372,495453140528291910),(1373,4058752127208035762198),(1374,68725181661204),(1375,572024230469492830),(1376,127558852591782),(1377,136904701427878),(1378,77077544414117043620905126),(1379,8302007728900404797638),(1380,1013430327178879174),(1381,968379483134885942),(1382,972895730301067411),(1383,118209782145156),(1384,896317493198864519),(1385,1144046262788087982),(1386,38387490413869084560539692),(1387,31435871762645741338026025),(1388,1071984270166646959),(1389,69521019982603231002017926),(1390,4058752127206894788649),(1391,4685981958109665878057),(1392,554003234286264390),(1393,69827377872990),(1394,76473265944736015861588117),(1395,8597155632980245651604),(1396,1071983720074371111),(1397,571985728915503451014106456151),(1398,972894630654935133),(1399,136904701575352),(1400,1040432681274720431),(1402,2576098779594782961546606078746642),(1403,549710364953821236456986525734),(1404,9408708773487305965734),(1406,1035937873579024425),(1408,105014636109975),(1409,1044962122310688903),(1410,572025879736934494),(1411,1022420481855627428),(1412,1022418282630906004),(1413,3837283095438514528273),(1414,8523224525002509566087),(1415,463918595878494230),(1416,4058752127208035786790),(1417,1076461478293684399),(1418,828762948898250902),(1419,76473819184913246393303190),(1420,4685981958109867147281),(1421,70126220906302428157116551),(1422,455617248347862551842549194846),(1423,4685981960860727042096),(1424,1148555358832672879),(1425,1080943079768596521),(1426,1017928977191755954),(1427,8855301943827497287845),(1428,103912372674645),(1429,131951059410985),(1430,4685981958110806876198),(1431,103908211294240),(1432,116558232961159),(1433,14228299911),(1434,1121500773102297223),(1435,131954818285649),(1436,1139534415213011092),(1437,1085495068713394377),(1438,130857454854342),(1439,69827377872958),(1440,1135033556780195901),(1441,309519165997544756919897989124),(1442,1080973869852729385),(1443,138004548583588),(1444,846777897163571333),(1445,3136320334185749331972),(1446,4169432588350818648072),(1447,31131979875570177766735876),(1448,1076422440597127216),(1449,69825498669118),(1450,1837530776884428881),(1451,1139540462862303411),(1452,1130522268155822230),(1453,968371786755506323),(1454,4575283472122610548780),(1455,490942942623146004),(1456,47832917008403),(1457,968380035106267314),(1458,118210453495989),(1459,53332421550148),(1460,69825498669088),(1461,572010485097603104),(1462,106115690905654),(1463,869298094457921700),(1464,1148540514956067020),(1465,45633893752854),(1466,8855513621256522236069),(1467,8191322747111268819079),(1468,3837386691973973729321),(1469,65289669037080275546341511),(1470,247725470047715335),(1471,1067415241476603984),(1472,123617351082568498106777646),(1473,4685981958661636636742),(1474,869299193969549462),(1475,508960090381459488),(1476,4685981960860727042128),(1477,4648867771589467684908),(1478,4648867771589669011500),(1479,990910129817329812),(1481,68725651243067),(1482,8389361723),(1483,14429642884),(1484,69827176046639),(1485,69825296998447),(1486,74960485212607560323203220),(1487,33852284393686771224117264),(1488,136903760986196),(1490,1040453574143418569),(1491,869298094457921684),(1492,999917329072070806),(1493,3837386676580274069545),(1494,30239858483222),(1495,247725470584791078),(1496,68725651152941),(1497,68725651284027),(1498,468430992672219143),(1500,3837386691975651647561),(1501,3837386691975785865248),(1502,1139516820879220884),(1504,9335007370533190148242),(1505,69825297080375),(1506,69825297129531),(1507,1148557009307435072),(1508,69277554966592),(1509,8781695141208057897161),(1510,1148550411634532553),(1511,990910129817288852),(1512,4685909891720273322016),(1513,572025876515348512),(1514,468396903785209861),(1515,990910129816895557),(1516,8523251546600273789063),(1517,75866884406893704238850142),(1518,999917878962077719),(1519,968378385771675814),(1520,972895727079120967),(1521,972895723387936791),(1522,14610325770565971460142),(1523,69826370846779),(1525,4132561614353581310013),(1526,15053047628335000698926),(1527,20771662115917615945649282286008549382),(1528,68725651497020),(1529,1819489987478298665),(1530,571992890025566240),(1531,8892375605650314944687),(1532,1148548762098712766),(1533,999917329072046230),(1534,314465183056012789434441646124),(1535,50583642480708),(1536,571989591960469526),(1537,549710667369743584149977751590),(1538,999917878961037335),(1539,138553499295951),(1540,68725987065921),(1541,68727664812097),(1542,1824027674583752780),(1543,1783495277937418316),(1544,1121517267924459668),(1545,70126220825214540153864254),(1546,1148536114828992690),(1547,9408965499558397796542),(1548,1130504673687797908),(1549,999917328870326343),(1550,999917328869679127),(1551,70126220933327874010955926),(1552,9297978721614351212598),(1553,981902929958609095),(1554,968391031363379333),(1555,562985690770808864),(1556,70126220951332925597876358),(1557,8560262142083443769477),(1558,7969952822025031950483),(1560,3837386668332997222436),(1561,8191327264457543311495),(1562,118211661054084),(1563,1148536114828992693),(1564,3837359659931050475552),(1565,12027664488512367419431),(1566,33853944681730844303654916),(1567,2271899774345981467347977513771069),(1568,463906499438460975),(1569,463901001544548359),(1570,468430992672694351),(1571,7674638256168252850309),(1572,7010591510958326538409),(1573,1148538315999994054),(1574,5172564151737207253092909745405990),(1575,9408961004756541432034),(1576,563017030878896181),(1577,981902380739747991),(1578,76473782548133020070199364),(1579,828762947890700311),(1580,1035950524204638342),(1581,8523368657784315240595),(1582,9335065929974743072916),(1583,127556503502957),(1584,131404995559591),(1585,124255820685381),(1586,569517707998579934010404946054),(1587,69521204589670402100478086),(1588,508963389319012425),(1589,572019281996005438),(1590,314474552489432276285918879799),(1592,2576145822525718206518734099038252),(1593,990912328840544404),(1594,3732416484562157569832648654241855),(1595,1085495068713197741),(1596,8855193826645483528232),(1597,626464158657640977000998150292),(1598,9187550532977523703905),(1599,129757943226532),(1600,1062977070912151753),(1601,136905037242564),(1602,100615448576132),(1603,12282159236),(1604,959367887847833733),(1605,972895731307823254),(1606,1013430876733251732),(1607,1121517267790143636),(1608,1121523314097315975),(1609,69520245219352135872135336),(1610,855785096552300583),(1611,136905171460193),(1612,572024230469419087),(1613,120960709206217),(1614,1121523864994128056),(1615,136903627710648),(1616,69827377668149),(1617,7969961830873688367239),(1618,563003285842878496),(1619,563000535318634528),(1620,52232909922324),(1621,137454457340082),(1622,990910679573217413),(1623,7268863942938726662278),(1624,549493036112338997),(1625,69827377725505),(1626,572010484829167681),(1627,8818543570815791923350),(1628,8781695141208057831625),(1629,9408884439714182586569),(1631,35737685082132),(1632,46733606690866),(1633,46733606707253),(1634,1067452079008948356),(1635,869298094323605652),(1636,70126220906306276448305288),(1637,2140029502325107499012),(1638,1062977069704093860),(1639,972895731106570390),(1640,1121518367436087446),(1641,9187347846801680384148),(1642,571992890830938144),(1643,972894631594926228),(1644,436884902143926289),(1645,1076417492459208774),(1646,53332018872388),(1647,4686022496006085025847),(1648,999917878962176135),(1649,999917878962151559),(1650,1121518367436087431),(1651,1139543212446990500),(1652,4686036006804967137335),(1653,12080816263),(1654,4686035998007800373303),(1655,65289853454939626171441202),(1656,35737819324436),(1657,1139528917520589001),(1658,8191322758109539254407),(1659,139105066508434),(1660,1044962120633229447),(1661,572025879736934462),(1662,35738154827793),(1663,972894630990479507),(1664,127558852575396),(1665,8302025743848535875744),(1666,571992890830938160),(1667,1085485721992159433),(1668,571992890495352854),(1669,571992890495377430),(1670,4169459613796873543697),(1671,1135039063399170237),(1672,999919528296767623),(1673,1121523315305283753),(1674,4169459613797343305769),(1675,562985691106394148),(1676,1787976332609732614),(1677,76473745587105729365844137),(1678,122604070223934),(1679,103908211408928),(1680,81917643251765),(1681,53330676457520),(1682,53330676531260),(1683,569519521424225367597751271558),(1684,1062977070911889577),(1685,563003285440184388),(1686,9335178522162974089397),(1687,120411020517526),(1688,999919528296767638),(1689,129757943062724),(1690,8560239617486827618436),(1691,70126220762173494038659208),(1692,1148518522240155798),(1693,1139534415213011140),(1694,8523224525002509721750),(1695,1139548160517439581),(1696,828762948898160788),(1697,10256777048639016419346),(1698,100617462030484),(1699,8560307183028324827285),(1700,65289853509024612403519621),(1701,423386197419933718),(1702,8523395679932774531204),(1703,3136315825087826083861),(1704,1144046262788145329),(1705,846779546632364201),(1706,1837528577726980174),(1707,38386715538020300621275180),(1708,8707908162161353261224),(1709,727940178971584252433408524294),(1710,127006882062505),(1711,37783433377475084505653318),(1712,1842018980395655174),(1713,563003285440069692),(1714,959366236768223379),(1715,123709689569481),(1716,1080990362527146057),(1717,2535603286540910613948541442342918),(1718,6789194545579406041221),(1719,563017029805056045),(1720,28110661563314022130049030),(1721,8855405520568055570473),(1722,1017926228882333860),(1723,1764713253186827332293595865694212),(1724,563000534513369133),(1725,131957436235919),(1726,391858251249369095),(1727,807167736690847856388574085126),(1728,572010484829167638),(1729,57128534157826009028796549),(1730,7121271975400583848105),(1731,129757941899301),(1732,4686036006804967399511),(1733,1139516820879220905),(1734,70124486754712069675851909),(1735,950360688592978068),(1736,1139538264241643693),(1737,118211795820692),(1738,76473781971626089083576337),(1739,130857387614409),(1740,4021858626415561875526),(1741,77077802650529023699435670),(1742,1130525566757953686),(1743,1004372544080191591),(1744,572025879535558743),(1745,563003285574426644),(1746,106115422920873),(1748,574474002033391393989526339718),(1749,990909030104375444),(1750,4706091024657542299553403883536518),(1751,53332622680085),(1752,1121523865061089449),(1753,508960089911697440),(1754,572011034853392434),(1755,972894631594336349),(1756,563012080190726176),(1757,33539064520742),(1758,3837386668333064380454),(1759,4058752127208774099017),(1760,4462657519994195737160312458649670),(1761,1148557008368713906),(1762,54432000286740),(1763,4649011904371877331020),(1764,66498779337646440900370566),(1766,47832447107091),(1767,563017029335531597),(1770,1148549311787319474),(1771,563003286044188752),(1772,9408852905719624155286),(1773,869295344739205270),(1774,508963937866604583),(1775,4685981953163004616783),(1776,307043285955930541509908742220),(1777,999917878961578119),(1778,1040455223477985427),(1779,8523409192380991725769),(1780,69826371084375),(1781,8302034716959037333646),(1782,30830486416546749686530052),(1783,38386900045993434027507756),(1784,1022438075987951764),(1785,53332622811168),(1786,136903694672041),(1787,119311306784854),(1788,1121512863770214484),(1789,30829305680793252013326340),(1790,3837386691974174916615),(1791,71939646596753318401589398),(1792,130857387352233),(1793,110512261111824),(1794,8892402627796626940069),(1795,2656412220204165152772),(1796,18135842874295424141901830),(1797,17531416839961858464342022),(1798,4169459613798484222000),(1799,14905261978522136944672),(1800,4058752127205888040982),(1801,572013781216305199),(1802,999917878961954963),(1803,8560118009301034123397),(1804,549710667369995835210221011076),(1805,1062977068563013765),(1806,4686022496006420889679),(1807,572004986935435337),(1808,846777347407683748),(1809,8560329705974398238855),(1810,8560329705974398263431),(1811,1783478785128718412),(1812,13503521126143398363185),(1813,563000536660934709),(1814,68725181481013),(1815,9408965508355497320620),(1816,222854899623056136557652131844),(1817,37782326469238525191069767),(1818,563003285440184340),(1819,963883583378350217),(1820,178674532204588),(1821,81917307691044),(1822,140203907670182),(1823,589329282504680839952236593287),(1824,30830929165428868883472390),(1825,459421593857802316),(1826,1040453574143393927),(1827,463904850171043881),(1828,3837386668332997222408),(1830,309519165997544756920166334510),(1831,463901001746030614),(1832,4058752127208035786803),(1833,3837386685927331012676),(1834,4169459613798484017169),(1835,8191210144476200812679),(1836,1787996129121157170),(1837,4685914399718014181426),(1838,423386199232012307),(1839,108312298430598),(1840,572008833883758630),(1841,9187491977934352736390),(1842,9335065929974877429893),(1843,38387232159450402621153321),(1844,562985691710398512),(1845,33551012259561783922475052),(1846,4685936917166730846270),(1847,38387232159441056772317225),(1848,179771359150084),(1849,8560226109437932273797),(1850,3837314620635906121735),(1851,161082346160172),(1852,68726725238869),(1853,9150449853405500694696),(1854,3136189716049103593478),(1855,1035941177416278183),(1857,279808000370424894123485380652),(1858,69827377856572),(1859,67103352950408151153942548),(1860,50583374045252),(1861,162179173105668),(1862,2576175538225075449395465706487852),(1863,33249297426088229165522985),(1864,4058752127208505663561),(1865,4685981954812607651913),(1866,623989487689483388551901577412),(1867,1035941177416278159),(1868,508942496182009897),(1869,8302034750498370273430),(1871,810742502202318997),(1872,563003286044237904),(1873,68723436593188),(1874,572024229798355023),(1875,68725584339012),(1876,200664764760108),(1877,4501446951832280948759),(1878,69826370871355),(1879,549493036112338963),(1880,37782252628212985899630636),(1881,3837206520499544596488),(1882,143617668984422448746939432964),(1883,68726725271643),(1884,1148555359906676929),(1885,68726724976693),(1886,14610393325660497461292),(1887,855784546662424726),(1888,27203708975711765798461486),(1889,508942496182009901),(1890,4169459613797343174701),(1891,508967238012370989),(1892,108307734503444),(1893,4685752250888431771674),(1894,436895898468458528),(1895,30829748429675369062522886),(1896,4612235519711716900941),(1897,468426593351049284),(1898,1013431976379195575),(1899,990910679573217301),(1900,1819524072808636460),(1901,4685981958661636407358),(1902,982955826473883111824445194263),(1903,563017029469773901),(1904,1783487578738401321),(1905,752161617890566214),(1906,554003234286264358),(1907,4685981958661636603942),(1908,222852783929048802568687697964),(1909,4169432579004298559535),(1910,14647106637931078631428),(1911,2287643992259836583973),(1912,468430991934283783),(1913,468430992672546863),(1914,19647332235249081842548777),(1915,25994192765705135744663556),(1916,563017030140862524),(1917,414377899861377029),(1918,4169432579004164341805),(1919,68725986828350),(1920,53332018733109),(1921,88253614212431009995194372),(1922,14647097629632178044934),(1923,807168341448865030987638505513),(1924,508963938873499696),(1925,292763115857453076),(1926,468412297619251205),(1927,35738289045525),(1929,30830597097011191943839748),(1930,15089828495700107870212),(1932,69521425837986203972141206),(1934,572025878461669447),(1935,572025877991931983),(1936,1148557008233562176),(1938,68725584339004),(1941,106115154485398),(1942,727940178934492589958258294790),(1943,140204711870528),(1945,76473265944723366846775390),(1946,68726725025851),(1950,572024230267854903),(1952,1012666387416795292665098059782),(1957,4169450606598088564753),(1958,810717210481524788),(1959,140203907670214),(1960,15053115190025522962517),(1961,69825297096763),(1962,72846304040972138493558980),(1963,3837283095438514364421),(1964,29140078370836),(1966,21103786578130683547801469739321401385),(1969,16980123774),(1970,12953043068),(1971,8560329705973257527431),(1972,7121271975400583823510),(1974,25692699257109127823933444),(1975,9335119953376042066052),(1976,468400752277233669),(1977,16980385918),(1979,16980123744),(1980,508966138500735047),(1981,12953026656),(1982,15053115172981817532478),(1983,319785261900906500),(1984,28412966877248267751669764),(1985,4169450606598088564777),(1987,1639378441399410732),(1988,4021858607171692167176),(1989,314470925933311837236519018500),(1990,1783494178157273166),(1991,232759024658543927256024277013),(1992,2576009637333004807194080471728132),(1993,1139534963693428900),(1994,1139543210366369956),(1996,243207025671061508),(1997,382836208453361669),(1999,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76240bc42f09a9 0x157c6d18d2b0192 0x12cc42788531256 0x28425989cf0166) (w 0x4f450a41d9838e 0x4760ec811c9033 0x2142415cd4510a1 0x71c48380e512aa)) (q (w 0x1b9429f492d909e 0x25563848850926f 0x1dc2496c92d109e 0x42c3858e330862) (w 0x134c26880d3065e 0x39c2b684b309f6 0x474496890701d2 0x11cc1fe410b838e))) (q (q (w 0x216c08587aa823b 0xe1404b410b83b2 0x25e2ac84b3076e 0x3db20ecc1d910b5) (w 0x13541348021070a 0x3c9425982850512 0x204c558810a925b 0x39f4496481383b2)) (q (w 0x762496c0430652 0x241c27d892d101a 0x42c40984b3038e 0x7666ae88ea838f) (w 0x71c0858cc31025 0x71e0ec889e8217 0x21920ecc6790d61 0x9c469e410b8216)))) (q (q (q (w 0xd3c116838c9027 0x34f436a8830925b 0x9041464a018c86 0x2bee102817c95e7) (w 0x218a57fcdcd16c2 0x268a4c1c8531306 0x16442af8a590222 0x4d450a885e94b3)) (q (w 0x1a41c9875b107e 0xd84045818300b2 0x5644b181d1001e 0xa94139827502a6) (w 0x29644318341053e 0x324427885312a2 0x241c07280b3000e 0x42c4e483b50b22))) (q (q (w 0x22e2598a530966 0x2cc415c0c91055 0x2ca40648cc694b3 0x2abc429810b0166) (w 0x2e8e36a82ca9723 0x218a5c8cb91109d 0x2e447bd4bb78eba 0x61c00d408b8116)) (q (w 0x22e04588529723 0xbec36585f91009 0x74217dc6e30e4a 0x20544be4bbf862a) (w 0x6fa5f4c34513da 0x258c0e04c2f8496 0x31be0ad8da50c9e 0xe741e4809709a1))))) (q (q (q (q (w 0x1ecc3e487750fda 0x824022817d0f5a 0x13fc48e82b70bfa 0xe6c71840978966) (w 0x135423f8f56997b 0x20b41ce83c90d06 0x1ed43e487750fda 0x8240be87ad0f66)) (q (w 0x398437484570bfa 0xd444ad80e70e56 0x12cc27d8043000e 0x25f21cec10b120e) (w 0x27b440a8b9113c2 0x218c41e8539148a 0x1e94428453984e2 0x1654003809692b7))) (q (q (w 0x42c1a88b610b2e 0x3d440698780812f 0x25c074835116c2 0x2abc085808b12b6) (w 0x217c5c4885c998f 0x193c2f78f950bc6 0x1074214843102b6 0x7c65e878110aa)) (q (w 0x2cc2598099072a 0xd445b085970b2a 0x331c431810b01d2 0x2664ad808b012e) (w 0x178c42f8b8310b9 0x193c2f78f950bbe 0xe5465e885502b6 0x331c431809909aa)))) (q (q (q (w 0x2d8404b84f901d2 0x22c259895b06a2 0x42c2cb85950166 0x256e0648aae8133) (w 0x2d45c1cbe90f71 0x331e266801101be 0x34ae2cb859513e1 0xed46958b0f1021)) (q (w 0x214466384b309fe 0x34ac0728b829a57 0x42c42888630e12 0x1354491842f12b6) (w 0x3aaa5c1c4b30192 0x21742ff86030e3e 0x56c2f785df0bc6 0x3a465e88550c9e))) (q (q (w 0xd4404b8b6109f2 0x32426a83951706 0x2cc04584b30132 0x25e08585970b2a) (w 0xfe204cc67d0e4d 0x2e0e1df84ff0076 0x2462695c9ed0f71 0x204a6d1cdbf0d7e)) (q (w 0x1c26428885d0e12 0x1c226d3c7fb1b69 0x13ec07280b3077a 0x36d604b89070966) (w 0x372e2598a5909a9 0x2fbe05484cf17dd 0x17e436580b115e9 0x2fbc49185571c82)))))) (q (q (q (q (q (w 0x2b8c76f835308ae 0x10c5e286e3120a 0x22c48384b309f6 0x56c68045f98216) (w 0x1e94348889295eb 0x372c6da83950166 0x214466388628f4b 0x17e47c080b30f4a)) (q (w 0x372c04b89071b6a 0x56c7ca47a592aa 0x1c2442a8f8b10be 0x2cc3d2800310c6) (w 0x241c25984fb01ca 0x25c6da85f9072a 0x42c52c8923085e 0x22c04b839d1b96))) (q (q (w 0x12cc12284d48117 0x35745698e00812f 0x22e045884e873b 0x22c04bc27f012d) (w 0x101413b8c2e8bf3 0x19440c48a011a7a 0x1c260f082828ca3 0x1e963938e29070d)) (q (w 0x218c4aac75d10a5 0xfec356849094b3 0xe1c01d81370e46 0x7540ef84ff0236) (w 0x32f41c280ff03c2 0xa241348267029e 0x1c25983271982 0x1ffc26785910116)))) (q (q (q (w 0x1ea43e587990f92 0x165c2ca842f083a 0x22c207fc39b0216 0xe1a08dc7650eb2) (w 0x840a741df9732 0xca4382828903c2 0x124633e86ac870b 0x1e6625983430115)) (q (w 0xc9c1448021073d 0x1f6c267808b01fe 0x16542cb842f0f7a 0x42c2c887930216) (w 0x14da07fc7990bf2 0x14de04580ff04fe 0x184c5698373196d 0x1de47c645f99062))) (q (q (w 0x135426880cf01ae 0xbec1c283588f33 0x1f243f887a30f9e 0x3b7c26785571f1a) (w 0x115c3cc820d0dc6 0x12cc27d804315c6 0x33c06b89e285f7 0x268c2698d6f1ea6)) (q (w 0x2b8c021820d05f6 0x1b8c482890709f6 0x22c08580070966 0x3e3c26a40078a6e) (w 0x14dc04584b3120e 0x10c1938d7085f7 0xe1648384b309f6 0x1bba3ccc08b0a6e))))) (q (q (q (q (w 0xed41de81c70eba 0x1bba0e3c4b309f6 0x1bbe25984fb076a 0x214c3ae811b11e1) (w 0x2e061028b808237 0xf0c7738abf083a 0x10bc08586ef18d6 0x14dc25984fb05f6)) (q (w 0x297e3db8a5e8ddf 0x1cac5cd81db0dd6 0x115c7bc86b10e4a 0xb6c58e8e41089e) (w 0x71c2ac811b0dde 0x39427d80430f32 0x14dc08584b3120e 0x46e17d842f000e))) (q (q (w 0x13ec1da83bd1021 0x1d6c46f41c78966 0xb6c50088dd163a 0x39447188a91172) (w 0xbec0e383850ac2 0x241c25984fb076a 0x14dc003811b0116 0x241a003c8510216)) (q (w 0x12cc26985371f1e 0x1e059808b000e 0x369a059c42b07e9 0x46e1cd8cbd0f02) (w 0x1de43dd83571ef9 0x3d4c01081dd0f02 0x133c2178d71050e 0x24cc48380e7012e)))) (q (q (q (w 0x12cc09f826501fe 0x3f4003808b0216 0x1852003c08b0966 0x1b7a045c6411b52) (w 0x184a07ec6530a56 0x351412240ff95a6 0x1d54446410b8192 0x17cc0fd8036827f)) (q (w 0x7766c28a38838f 0x212c58c864f117d 0x894125824911de 0x2bc46c68d6d11d2) (w 0x2d244f6833d0302 0x2af447a8271190e 0x2efa0fdc0070966 0x2dc40a8b1712fa))) (q (q (w 0x2d2471080df02a6 0x9c426681fb17d2 0x1c2598abd11ea 0x2c820fdc10b1a8a) (w 0x2af447a42fb8b12 0x1c25989ed070b 0xddc16581810f72 0x1c0fd88f704e2)) (q (w 0x360c40a41fb8216 0x1d7c47842c98592 0x238c07e88c1165a 0x14de55788eb196a) (w 0x5a40c0818913da 0x37c51f82c90596 0x42c2668d45016a 0x14da377c1fb04e2))))))) (q (q (q (q (q (q (w 0x2c5416781691a56 0x9c408586ef1026 0xb2406f453783f6 0x28fc00746ef816a) (w 0x9c416586ef0f33 0x2af447c46ef816a 0x1d2447148118966 0x204455789230ac2)) (q (w 0x3514377818113da 0x13340fd85370216 0x7ec6a280b50f32 0x1bbc05a8b308ddf) (w 0x2a5a377c4cd1a8a 0x14b23ccc29f13da 0x17cc36f81c10812 0x1334408864d0e92))) (q (q (w 0x7440f581f909e2 0x1e6414d830513da 0x9c41bd8a49162a 0x7ec29b86ef0f72) (w 0x2ef41c241fb8216 0x2d45e083848537 0x1c457829b099a 0xd7c4be429b8966)) (q (w 0x3da21c2c33f1472 0xa6c1c28e2102a6 0xa6e1388007115e 0xe164f68abd1161) (w 0x28fc16482cb0302 0x13346a280b501be 0xb2614d82710966 0x291451c835f1891)))) (q (q (q (w 0x77229bc27119a6 0x28fc06f41dd84e2 0xb2429b80b503ba 0xe1206fc29b099a) (w 0xb2658a87b90966 0x7747b48153108d 0x7ec14d80df0592 0x221206fc10b04e2)) (q (w 0x38dc0df41dd8e92 0x11a40e882530ca2 0x20c436f821f15a6 0x1b541688641122e) (w 0x22120fdc2cf04ee 0x12cc65a8abd027e 0x248c2b081dc827f 0x1c445813f111e))) (q (q (w 0x223209fc10b01be 0x1c4458aaf0eae 0x42c06f813f1102 0x42e0ab8a4a81bf) (w 0x37c16f82d71115 0x1a3430940df800e 0x7760038860827f 0x17b2129c42d07e9)) (q (w 0x74214dc6630c92 0x11041d942c99496 0xa7432b8b56870b 0x354c58382c88a6f) (w 0x6f40e0821113da 0x19462af8c6c8593 0x17bc377ca290bd9 0xb260ad82c89023))))) (q (q (q (q (w 0x2bd435d8a2b0bd9 0x212e0ad864d0bc6 0x7e4221875f0ce1 0x2c2415285ef0bda) (w 0x28a2440c15b0c9a 0x222e2f785ed0066 0x217442f86751b7d 0x33a446148e990ca)) (q (w 0x22f445188931182 0x1d7c3b188e91176 0x1d24440888b0bbe 0x1334425815b0c9a) (w 0x193436f852d0eaa 0x77406f84f1099a 0xa94139895e81bf 0x102435d484b853e))) (q (q (w 0x56c3488b090813 0x1802348c6530dbe 0x3932440c67902ee 0xcbc43148e98cb2) (w 0x218c71a885a91ef 0x12cc34880c901fa 0x295207ec1dd01be 0x248e42d86918b22)) (q (w 0x20fc1a08853026e 0x1d540ad8865144a 0xb2439f806d00ea 0x77406f865301fa) (w 0x3f62af8e8881bf 0x31aa06fc0df109d 0x824393493386a2 0x1acc22986ac92bf)))) (q (q (q (w 0x37c17281dc9403 0x28a61d989e881bf 0x17ca06fc0df109d 0xa6a515c665074a) (w 0xd4c0ef429b8bc6 0xca45168c5083bf 0x2af61168490945b 0x185a578cb510c25)) (q (w 0x8943594af58ce6 0x1a4c1f04b1788e6 0x4c46bd873c9633 0x5741d585f2965b) (w 0x6240454b318c9e 0x2d5e35f8dbe8117 0x34f41688735122d 0x2b4400747358312))) (q (q (w 0x1cd63208734977b 0x25aa5e0c6371a6d 0x1b7a5f4c5690aae 0x8145c64bef8c9a) (w 0x3126754865e985f 0x1712636c4691c6d 0xdcc1694cb79afe 0x331e0c4839d1983)) (q (w 0x103a045c0f50115 0x6fa669c05b076a 0x34060c48831080a 0x34ae1e283c31355) (w 0x2bd26a9c17913c5 0x193c67c4af5876a 0x2ae1a580aa99f3 0x1b5413b813f03a1)))))) (q (q (q (q (q (w 0x216a6b6c81505a6 0x10c27d4d718eaa 0x360e3a9885e9aff 0x1aca6c2ccc310a1) (w 0x52c7c84d8d8706 0x36a611281ac9b4f 0x2c726dac6970849 0x214a6e5c4fd01ca)) (q (w 0x8741684dd18eae 0x3886531884e9ba7 0x240a0eecdd103b9 0x3dbc2f74e2981ca) (w 0x5942f74e318bd6 0x14c30a4e338756 0x39366e888609c97 0x2a7a73ecb4510d9))) (q (q (w 0x6fa54fc981072a 0x18ac4794e8192c6 0x1a543094e8990fa 0x2134315885e9d3b) (w 0xa6e0ad829a9d53 0x42c4b18a270371 0xb842f18da502b6 0x34c0218f129d57)) (q (w 0x272448385c50152 0x15842c884b309a6 0x3a243ae88df120f 0x21ca788c75b0e8a) (w 0x18ac7884f13920e 0x1d14744875d1e26 0x18ac4734e898eb6 0x3a240ee487590ea)))) (q (q (q (w 0x5743904e899c9a 0x388442d4f118756 0x3a24755875d1c43 0x3a2642e81dd0c36) (w 0x1d6c744862910bd 0x29320eec1dd1c9a 0x5cc7734a4d8192 0x3aae3ad885e9d13)) (q (w 0x77472680070c3a 0x3c4e06a8a2e83bb 0x185a07fc0ff0c29 0x16c2064f17879e) (w 0x7760ee88529e37 0x3a760e88a271d39 0x109426dc3a509b5 0x32e63458cb89e47))) (q (q (w 0x32560d388151929 0x7a66ac81e90bd9 0x2b52793c16915e9 0x3ca63948725069a) (w 0x7421b8c3711271 0x24e636686f517ee 0x97263fc63118fd 0x856052809d042a)) (q (w 0x391a798c8150fb1 0x325c42e4f3786a2 0x2c7a79cc6730cea 0x9a41424f3b8c42) (w 0x3d0e1a988289e7f 0x34524b4c9690505 0x12143168c970ce6 0x3a2e745817e9e8b))))) (q (q (q (q (w 0x33027a3c26712d5 0xecc7184cc1831a 0x3d4602f8a0c9e93 0x8f43168f391c19) (w 0x3d5e3168e0c9e73 0x11fc1fa4f5b847a 0x3d86116879a9ebf 0x3a0a7b5c69515b1)) (q (w 0x5241414e838cee 0x3142a484ca9edb 0x9dc2818315018b 0x152602f81aa862b) (w 0x379a7b7c67314ed 0x9c441d4de78a3e 0x399628c8e649077 0x28aa409c2d71025))) (q (q (w 0x18ec65c4a2b8c8e 0x2c7e30e8b1e9973 0x31ba724c6251c91 0xb7c39a4c6f85c2) (w 0x14e616b85388e6b 0x36f2680c6431a01 0x1b445ed4dbd82ee 0x2bfe0028afe97b7)) (q (w 0x38b26efc4511bbd 0x1cfc4324e2d866a 0x3de60b088149eeb 0x1e027bdc3a50849) (w 0x1844d54f7d80c2 0x189c47349ab88fe 0xb7c4284f818c5a 0x3e2e30f885e9f0b)))) (q (q (q (w 0xb4a2fcc1890bf1 0x19d46f64f8d8da2 0x78c3564f8f8cf6 0x209e41386829f23) (w 0x18b41fa89ab07f1 0x1a1e50c86869357 0x216c09d869110c9 0x286609d8cd48d23)) (q (w 0x63e1eb818f1585 0x1042348c69103b9 0x1a4266ac3ab0c96 0x313a348c8610e7e) (w 0x3e5e2f186330d26 0x69a348c7550d21 0xed478d4f9d847a 0x1a4634888609e37))) (q (q (w 0x2aec30280410eed 0x3e8e4f6884a9f43 0x3e96439862511b9 0x3e9e426862510b9) (w 0x21da7d2ccb51f49 0x23b27d4c61d0c4a 0x39f27d5c87d0c4a 0x1caa63ccb4518f2)) (q (w 0x16444e48e611e4e 0x3ccc22b8a649cfb 0x77425985911392 0x3c8a532c71b0dc2) (w 0x1092791c5e31972 0x10e41d94f339972 0xc9c54f43ff87fe 0x2a7e003861b01aa)))))))) (q (q (q (q (q (q (q (w 0x39f2681c4931a05 0x24e462a4e7d86a2 0x17ac1ca8d9113da 0x3eb62f18bf70cc6) (w 0x239245cc62f1171 0x17ac1ca8cdd0e82 0x1c30d84b30bc6 0x3eaa472c6630d22)) (q (w 0x1a4400388e50e82 0x21cc79188b891cb 0x7c462a8a650de6 0x31fc2fa86a103a6) (w 0x17ac1ca84d10a9e 0x1c30d86630bc6 0x299634888e50966 0x2762483c5f5120d))) (q (q (w 0x241c44c8c5586a2 0xe544c084d107d2 0x35647d688e50bd6 0x77433185e314ca) (w 0x12cc34880070c36 0x241c317886899bb 0x186c0ee8fad1cfa 0x241e2598691000e)) (q (w 0x337448388b910e5 0x186c2f18a651ab2 0x23943318691000e 0x241e36a82cc9173) (w 0x239400388b91f49 0x22e63ac869103ba 0x23962f18a9f03b9 0x1a4400388b91d51)))) (q (q (q (w 0xb4c1a4872a9173 0x185430b86d50ce6 0x272427e83b501ca 0x3dfc27e4a658b22) (w 0x2a7e2c88e7d1392 0x13ea472c8e50d21 0x1d0443245f78bee 0x337465a885a99bb)) (q (w 0x3a7265ac75903ba 0xdbc16586d504ee 0x87c1ce4f238312 0x3e9630e885e9eff) (w 0x18744434fab90ba 0x3dfc1694fad9112 0x51c14382630e86 0x32d44c083950e42))) (q (q (w 0x298407281891c02 0x91445c8d5d076a 0x25ec6634faf9c42 0x3d3478883d70e3a) (w 0x3ebc44486291106 0x35741da8a6101ca 0x22e434880070dfe 0x331e71085bb196a)) (q (w 0x2172710ccb510bd 0x331c710ce210c3a 0x213a663c691000e 0x1f8405548e591ca) (w 0x3ebe0728d0a9e9b 0x23947d68cc311fd 0x7746638cb5000e 0x3b2440148e58d22))))) (q (q (q (q (w 0x216a47fc8b911ca 0xe5425984d10ac2 0x331e45c88e51006 0x1a446638fab000d) (w 0x31542684cb5996a 0x200c1ca84b303ba 0x22e447288ff1056 0x1c7108cb51ee6)) (q (w 0x187445d41dd8d22 0x3b641c64691917a 0x5fe01e817e9057 0x38c438a8031191d) (w 0x22e61d389bf0bd6 0x1494718803118b9 0x178c31a83a7137e 0x15dc2bf842491cb))) (q (q (w 0x216c7a2885e91ff 0x22e43aa88550ea6 0x218442688570c66 0x3d8a62ac1dd0bc6) (w 0x4e441f4c5d8b22 0x315662a8dd0991f 0x29bc65ac03109dd 0x31544304cc78762)) (q (w 0x2f6e2c88bda98ab 0x272425c878116a9 0x16442e5847b1bda 0x1c6c0f88c7e9bdb) (w 0xd2453f4e218cd2 0xe24764c28514ff 0x3eb65e885ca9ec7 0x171465b84b916a9)))) (q (q (q (w 0x3ec613182d2996f 0x16442808f8f1299 0x89c2298bfc9f1f 0xd241c68b530e56) (w 0x153c3b68e210fb2 0x2f6c2e485cb1be6 0x16ec36d88650b22 0xa325edc8531e16)) (q (w 0x1d0442f8e21847a 0x214c4268bdb1f67 0x39aa5edc8530276 0x253425c890d08ae) (w 0x2f146f984fd0a02 0x3ecc4324e6b8b22 0x39409d884d1cd6 0x214c1788f0b17b6))) (q (q (w 0x2f6e36d884d109e 0x37b2735c18d03a1 0x4436482690f2e 0x18d44e08e31050e) (w 0x275c42a85e3074e 0x21943ad8ea910be 0x2f6c62e88570e8a 0x213c0ee85f5109a)) (q (w 0x9a43cb87769f67 0x38c414380110d92 0x213c1d386351382 0x178c0ee8857109a) (w 0x293c10687c09383 0xa146f0841d04ce 0x98408a85550aca 0x270442a84851d26)))))) (q (q (q (q (q (w 0x3aa442f88651eb2 0x1bfc7d9875b0e8a 0x2f6c62e884d109e 0x21524e0c85118aa) (w 0x18443dd86351072 0x24347a98673041a 0x178c3a28865129a 0xa1c14281490296)) (q (w 0x13f4280891f076a 0x21445ed8c5d1382 0x270662a884f109a 0xe325edc22717e9) (w 0x2fd676c83891ec2 0x38c62d480890261 0x3d862f18635137d 0x3ece33583ad0be1))) (q (q (w 0x2e0a7dac1471ec1 0xc9c1c34fb7872a 0x1c6c36882cd0692 0x3ee611e8f310cda) (w 0xc5c1428a7f070d 0x1d6442f823d1f72 0x15ec428884f109a 0x77442b89c110b6)) (q (w 0x315436d82f110a6 0x3d0c4064a7f81ca 0x8f427f8387077e 0x23943ac885510be) (w 0x215c37f82850d92 0x270442d8f0b03ba 0x29fc429884d109e 0x3ddc4278853064e)))) (q (q (q (w 0x1cd40fd480d9382 0x6ea0fdc18905be 0x84c0e848e59aa2 0x27060c48dac8427) (w 0x29ba53fc2391db1 0x295a62ac5e302ba 0xd243398617122e 0x2994360890d0e4a)) (q (w 0x11a447246178b22 0x245c1438831028e 0x23960c482630daa 0x2c0c4e08073001d) (w 0x239636a827911ca 0xb0440a81551a6d 0x295e07a80ef001e 0x1efa532cf7f1c01))) (q (q (w 0xe3a6d6c31b0656 0x14fa53fc38914fe 0x14fe2ca84b90dd2 0x3c2e18f83310f7d) (w 0x2fd453f81c30f35 0x2fd607a8cc08f37 0x18dc1ce89c111ca 0x29ac541439d8bc6)) (q (w 0xe72472c64318aa 0xe7638e84f107d2 0x21546ae83d711c9 0x215c2bd8851073a) (w 0x1d64406884f03ba 0x9dc169439d9ee6 0x18dc30b48e586de 0x99c1424a6b8312))))) (q (q (q (q (w 0x1c6c4b583171e87 0x8e41168657086a 0x29dc3398e0d0d56 0x16242c7858b0a9e) (w 0x18a409d85cb0b9a 0x3dde378885b090a 0x33e47bfca85001d 0x33e632185e318aa)) (q (w 0x1d0442f8f7710aa 0x214453588650de2 0xe7442d81dd10ae 0xe76427880d10a6) (w 0x19cc1a48ba30c31 0x14044a6890d076a 0x1d7442d8c5d09fa 0x1d1443282db0312))) (q (q (w 0x29ac0728dda94d7 0x20344288189073a 0x20fc037800e873b 0x4f452b80f501de) (w 0x121436a89790596 0x216c045886510a6 0x1d5c42f893103f6 0x36c43aa8a690e7e)) (q (w 0x21843208f850ea6 0x214442b8189073a 0xe760ee84f1101a 0xe3a406cf271299) (w 0x25e6192828903aa 0x215252bc63f14d1 0x33c44294a699ec2 0x1d74535c84f073a)))) (q (q (q (w 0x3a4c08a89d69bb7 0x1142804f278b22 0x29a27bbc0e9056a 0x1d1442f88651e4e) (w 0x25940a38a2f0eb6 0x215c5358ddb10b6 0xe761ce884f03ba 0x29a668585870c19)) (q (w 0x35744e080550bf1 0x1aaa2fcc6370bc6 0x11a42124a6b8c52 0x289c1d686150c26) (w 0x1b3c37a86f309da 0x1ac26edc6370bc6 0xeb42124f2788fe 0x3ef60c486169f77))) (q (q (w 0x28841fc4fbf8c7a 0x3f0627885f89443 0x253441c845717c9 0x1541684be58a02) (w 0x13f4106890c9f87 0x35da5f2cbe5129a 0xcac4154fc58292 0x3f12415ca7f047a)) (q (w 0x5a41654a7f84ca 0x3f1e3498fba9f8b 0xec1df8a2109f5 0x10743fa87811072) (w 0x16a42d08425084e 0xa404e45a18b12 0x321c7dc45a9805e 0x16a42fc884d05e2))))))) (q (q (q (q (q (q (w 0x213c367870f09da 0xdec42f83e90af6 0x16a6044885b0932 0x1c6a510c3e91f81) (w 0x3bc0828657060e 0x1c8c718812f0d5a 0x213411e83870692 0x108c04485a91442)) (q (w 0x14fc2d0811109e2 0x3440658113020e 0x217c314884f04c2 0x324432857b10c2) (w 0x4d409b883f073a 0x16a60ee885710b6 0x1de43918f270fe9 0x213411e8e75070e))) (q (q (w 0x130427683951442 0x15ec2d0885f084a 0x3c9e0ee885710ca 0x8e41168ecb0f7d) (w 0x3b2e08381111e1e 0xe8414186c91705 0x1c8c76c86ad03c2 0x1e043ef8ecb0702)) (q (w 0x109c20e87f10fea 0x14fc08885a91e4e 0x3440658113020e 0x217c314884f04c2) (w 0xe74064886510c2 0xe060ee885b026a 0x20e414181490f75 0xd4c71880e5123e)))) (q (q (q (w 0x213411e83870692 0x16a642f88651442 0x1eec23f865d086d 0xe1c3bc83530fea) (w 0x2884426823d1cea 0x109426084ed072a 0x15ec2d0885f0b52 0x16a60ee885710ca)) (q (w 0xefc01d83a107f1 0x1fd43c087df1072 0x2f142d48427083a 0x4d409b883f0702) (w 0x41c29f810f0222 0x98406880cb0226 0x218442f8629109e 0x3240ee886510b6))) (q (q (w 0x43e42d8955073a 0x3a411e822d1bf5 0x25546858d050c1a 0x4442fa810f10a2) (w 0x217c42780d10196 0x43e1ce886510b6 0xe0639186a71b81 0xe046f485a10bf1)) (q (w 0xefc426883f0286 0x1dfc1c4823d0482 0x3440658327051a 0x18a41f480c909e2) (w 0x219442f879b04c2 0x215c430857b021e 0x216c1ce884f03ba 0x165425c84fc8703))))) (q (q (q (q (w 0x1eec3d78a688b43 0xc64192823d045a 0x21441a88389071a 0x213c43285f50702) (w 0x216c4aa810f10be 0xe06579883e821f 0x3240878c8d10a9 0x215c42d857b073a)) (q (w 0x66c0be410f83ba 0xc9c787828313fa 0xd4413287750f5a 0x1d6408745a98c1a) (w 0x197475e410f90b6 0x3b8423f86b30d62 0x44c74945f98fea 0x3ef241cc59113ae))) (q (q (w 0x3e647c74a218c86 0x1b246d7828294d3 0x3aa45348fb50f2e 0x217c2c88a21109a) (w 0x32c06882a710aa 0x43c42f883910c2 0xe74427885710ca 0x12ec72e479783ba)) (q (w 0x1f9c0898cb69443 0x3443ba87811bda 0x21441328f771442 0x20e42c885f50f2e) (w 0x213c432810f10be 0x20dc4e44797873a 0x2f943bb80431cea 0x3242fa80d10196)))) (q (q (q (w 0xa9c2c881dd10ae 0x13c41f4852f0c5e 0xa0a41bc8610b76 0x32c1938a9f0d92) (w 0x21547da863b01a2 0x1d6c42981dd10ae 0xe747df884d106e 0x214a31dc6a1109e)) (q (w 0x3442d488378eb6 0x16447bb8a210bea 0x1e5c31d885104ca 0x213c432839d021e) (w 0x5a457a89c8821f 0x16444d8890d0e56 0x20e442f45a986a2 0xe74432875510b6))) (q (q (w 0x8f4691463b821e 0x216c6d8884d0f2f 0x1d5c429863f0eaa 0x214413285a89073) (w 0x18fc3ab88531072 0x217c31d88551262 0x1d5442d86db109e 0x1d4c43281dd021e)) (q (w 0x5ac4ed410f821e 0x1d0c08745a986ae 0x1e042588fb68c77 0x159420e84e909de) (w 0x17342c7858b0a9e 0x344065813b13ae 0x215c064874510a6 0x14bc242862903ba)))))) (q (q (q (q (q (w 0x43c1ce84f107d2 0x213c430863b10b6 0x77467c88568c7f 0xf2241cc8550de2) (w 0x1f9427e84ff0b1e 0x381c3c284bb0152 0x69c0d6803d00ce 0x3ed46ca823d1ee2)) (q (w 0x20e401ec84d1d52 0x17d442f863f10aa 0x18ec42d86f1073a 0x215c087874510a6) (w 0x43c3a0886103ba 0xd2c2b2896a80cf 0x7542c7858b0402 0x275c1c783890b9a))) (q (q (w 0x994193813b0506 0x70231fc85b090a 0x51c11282411c06 0xc9c09d8283071e) (w 0xf442f884f0c86 0xdec175863f10aa 0x77442b839d0bea 0x18ec42d810f0de2)) (q (w 0x2184033885104ca 0x214c3a0885f109e 0x43c39f810f0e8a 0x8f41208840807b) (w 0x166237805880cf 0x1bcc54083dd1f75 0xf7402c861885d7 0xe7653282ca80b3)))) (q (q (q (w 0x2df231dc0850139 0x13d43c4463f81d2 0x1bac5f382b30e52 0x18fc6d3877f06aa) (w 0x1f045f6478584ca 0x32c068877e8f13 0x34cc4ce48399e16 0x210633183a70c8e)) (q (w 0x29a62bb84c109cd 0x13ea00cc019029d 0x130436c4a818d8a 0x1a466b48690953f) (w 0x6b2579c0b501b9 0x22ea5becb2313be 0x2e0e7c088bd0c42 0x383a5f2c3550f7d))) (q (q (w 0x15942e64bed9b5a 0xe3267cc47d196f 0x2fb65f6834f044e 0x82422b88270791) (w 0x293c15889c90bfa 0xd44074890d0e56 0x20fa413c591131a 0x1fc24c6c85f142a)) (q (w 0x8343564a159bd2 0x34ce5ae896b1a47 0x1b2448f8d7f1051 0x1acc1428f590406) (w 0x170e2e181130d56 0x31ac55f82ff06b1 0x3b9c5c08abe85ff 0x32625c0c41d18d6))))) (q (q (q (q (w 0x3d641428b5d0d86 0x159408985c30aaa 0x1b046e545c38b22 0x1b0447d4c99957e) (w 0x8fc3594d69957e 0x6441654d7f8916 0x8c02d8da89b5f 0xf3c0a38161081e)) (q (w 0xe9c0448f610c6a 0x3a2442e8855084a 0x1fc26d4c1350b22 0x172c6f98b6917a2) (w 0xe3c1c482311db2 0x8341ae4bd18b22 0x37b633a8e109b97 0xe3c1c482390155))) (q (q (w 0x32de2418cb69bf7 0x380e08a81130511 0x3dda707ca211e29 0x28843c08e0f123e) (w 0x120c2b285c49c63 0x3af649488649cbb 0xcac5ed8b6917f9 0x4ec2c88bd11f5a)) (q (w 0x3b2e2c88fac97a3 0x3c561958231071d 0x3b9c635820505fd 0x2536157894c85ff) (w 0x1a0e392820d0d05 0xbfa793c6c1121a 0x11ec3e587d31d12 0xbfe2e485550b96)))) (q (q (q (w 0x13ec27e80431c81 0xfd403083a09c83 0x21427bbc485141a 0x51c48181a7055e) (w 0x36ac7b0803d0532 0x1404072885510ba 0x1c941a486a71e0e 0x1f9c36084b1121a)) (q (w 0x3af417f87c91c82 0x153c2aa848508f6 0xbfe2e485cb10be 0x20dc17f85911d79) (w 0x32dc5e442ff909a 0x1bfc17f8df30b22 0x228c64088aa85ff 0x3aa4640c75b0cc6))) (q (q (w 0xbfc30d86250c5e 0x8d46ab42ff909a 0x2d3401081ad1e5a 0x12ec486878100c2) (w 0x1fc43d9841d1ad2 0x6b41578f5c8f67 0x1845a680211e82 0x1ecc27e841d1c62)) (q (w 0x4542e14ebd84c2 0x17cc2f186548b87 0xe5432b81470be2 0x18c58586b3035a) (w 0x38a211fc3e9047e 0x214417c84fd06ca 0x3ddc1df8ebd0f66 0x155442787bd0fb6))))))))) (q (q (q (q (q (q (q (q (w 0x3a4c1308e5d0b86 0x3aac42688650b22 0xbfc0ee86ff0e8a 0x125c21243bf90a6) (w 0x2e02250c4a10b87 0x19d474488fd1bd2 0x19562c88abf0d82 0xe4c0358b170c75)) (q (w 0x18ee06c8299001e 0x215464785c31b51 0x170c38a8c728b87 0xd8432b863b1306) (w 0x136c13f83410102 0xf40b281610bd6 0x21742f18f610c6a 0xe9c2c88e5d0caa))) (q (q (w 0x217c426885510ca 0x1d1409a86ff191e 0x18d42f545c38eb6 0xefc2e182fe8c77) (w 0x1d6c75442ff90a6 0x18bc64088ac877f 0xefc435862b0c4a 0x140217fc2ff0c36)) (q (w 0x23ec1de86c50b36 0x162c2aa85c8877f 0x1f045ae8d228b37 0x11ec1c6832b0636) (w 0x172c11e89ff16aa 0x2f4443245c39be6 0x37cc42f8741109a 0x164466e465585fe)))) (q (q (q (w 0x213232ac65510be 0x170e2cd86ff0b86 0xe34195831b1a65 0x163c426823d13fe) (w 0x166c32a8cb70b86 0xbfc09d82ff0dfe 0x17ac2f1885c8b87 0x189430d8855074e)) (q (w 0x198c2e1884d0c5e 0x1b641498daa8cab 0x1ece26084248527 0x17ac65d87150526) (w 0x178c7b0803d09b6 0x1db443a83a70de2 0x1b6c32a8fa918f2 0x186c17f837b0b76))) (q (q (w 0x243463842938b86 0x44c51742ff96a6 0x15545aa45c3822a 0x12422aac5cb0b92) (w 0x5347858b5d13fa 0x38c40688965145e 0x3eb45b485550fe2 0x3a943fa414d9be6)) (q (w 0xefc36084b90f5e 0x80411b43bf91f6 0x2da4193828d0712 0x37ec4968dac8aab) (w 0x74c17f46558fe2 0x24340e98c7085ff 0x3bb255fc34906c2 0x36b46fd4b1781ce))))) (q (q (q (q (w 0xfd400b83a09703 0xd2c3db4bd187f6 0x2f443ef8e2698e3 0x17341fa842f18e7) (w 0x1dd425d810c9903 0xfec00b80650f0e 0x1961de8ef107ea 0x1862086c0cb145d)) (q (w 0x32dc32a47878d9a 0x348e00e814e99bb 0x11ec699c59b19b9 0x24a42e5874110be) (w 0x1d04699885e9b53 0x4ec4948da90b1e 0x5347554d339252 0x34cc43285910dfe))) (q (q (w 0x95c55f8392829b 0x1d6c42f898d0282 0x213c1a0895116d2 0xa4c0cc8df3029a) (w 0x34cc432859110a6 0x19d44a68c6a829b 0x21743ad885f1dce 0x21942c8827f021e)) (q (w 0xbfc1b0494d9a66 0x397412b83930692 0x25443ad885f191e 0x6644a6884f0682) (w 0x214c0a681350526 0x53669988650b22 0x17f442e86371cf9 0x3984486872b09f6)))) (q (q (q (w 0xa4c432859106a2 0x217a0a6c14d1a66 0x43c42e875b1932 0x21944298c5d04fe) (w 0xa4c0cc89431252 0x213a087c14d10a2 0x214414988531b16 0x3e82087c10f029a)) (q (w 0xa1406580d11a56 0x8e411687bf04ce 0xa3419387f10d4e 0x103a17fc47b0b36) (w 0x217a2fec64f074e 0x21740a6874105fe 0x172c6f9827f007a 0x15542e542ff821e))) (q (q (w 0x15565e28fad1be6 0x15543cd86751429 0xbfc4328fad077e 0x9fc01e885d1be6) (w 0x43c0a682930332 0xb2632782c885ff 0xb5c1a2880713d9 0x214414987b904e2)) (q (w 0x37cc1df4555829a 0x61c4b88fa2877f 0x20ec16b82d112fa 0x201c5c889e0900f) (w 0xe2a403c83b05ae 0x37cc11b8ad50656 0x1cac47e86810b96 0x201c1a48b53121a)))))) (q (q (q (q (q (w 0x43c0cc8bc5077e 0x21940a688510526 0x8de17f884f0aaa 0x217c11b8fbf10b9) (w 0x21940a688510526 0x8de17f884f0aaa 0x206441f80750591 0xb2616b8d6910aa)) (q (w 0xb2442e81890739 0x155443282370d42 0xbfc42782d704e2 0x43c0a688510526) (w 0x12141de8c80846f 0x1b1427985fe8593 0x37742038d5485ff 0xe321c5c5cd0d56))) (q (q (w 0x1ed40bd822d040a 0x17aa1c5c38b16aa 0x193c1d3847316fe 0xe2c30085df0bfa) (w 0x163c0cc83b5078a 0x1041c5439d8b16 0xbfc1ce84ff0c0a 0x20fc164885500ea)) (q (w 0x77401e885d1b2a 0x163c08782930332 0x1bc453b86730b16 0x21442c4874110be) (w 0x8dc2c88865029a 0x14e45c889708593 0xddc16482d71076 0x1bfc11b859110ca)))) (q (q (q (w 0x4ec0a688510526 0x3d1c142410f821e 0x8de0368c6e829b 0x26fa164c3b50c09) (w 0x20545c842ff8c9e 0x43c41b8fa48717 0xefe01e885c873b 0x1d0442f439d873a)) (q (w 0xefc087861d078b 0x21444138864880f 0xe74087861d0c46 0x2c5c398439d880e) (w 0xefa203c7bb0376 0xe9c7ca439d873a 0x188c149815b10aa 0x2172279c39d021e))) (q (q (w 0x13cc1ce82930536 0x14e67d5810e89e7 0x155642f862910a9 0xcf4139891b0db1) (w 0x1552398c6f11d3a 0xa4c0ad85391ec2 0xe761ce84f3021e 0xf2279c62310a9)) (q (w 0x188c461429b8536 0x188c441480791da 0x19cc4b44819910e 0x3b643eb86bd03aa) (w 0x1fc423982251736 0x37cc1c78389083a 0xc9c2cd8ecb0b96 0x21723ebc5910276))))) (q (q (q (q (w 0x1f5c40344f389e6 0x43c30d88190e82 0xb4a3ebc663106e 0x6be36a8907035e) (w 0x3e542f58815190e 0x1f5c1d38b3107d6 0x198c1ce810f0c36 0x6040dc47d78526)) (q (w 0x1ee419e89ed0496 0xa4c3eb82d702b6 0xa6c1ce810f0c36 0xf2087c5390526) (w 0xf2125cf6102b6 0x92c1f080551026 0x43c7008d5d08d2 0x43e2788293073a))) (q (q (w 0x1dfc6d6424b90b6 0xa6e3ac824a8527 0x1f221cec9550495 0x1eb458f86b1085a) (w 0xd44705817b0472 0x10448c834d06a6 0x2aec3028de90d7e 0x21f413086751b7e)) (q (w 0x47a29cc3bd10ee 0x3ac2b880a9015e 0x1e5440481e303ca 0x5d420e87cb16ba) (w 0x18146f48d15085a 0x98433a8b1f1576 0x2194733885f047a 0x77437f83bd0a72)))) (q (q (q (w 0x2be3a18c79021e 0x12341c780910359 0x2d743ff81e303c2 0x34542168ddf0f92) (w 0x19d411e8de9163e 0x21b445e88c30123 0x43c37f8743015e 0xe74125829b18f2)) (q (w 0x1d7443540af90ba 0x219a075c10f10e6 0x2b942f8871b0b8e 0x47e06486d30d9e) (w 0x109403381431a05 0x47c32b866b163e 0x3234534874310fa 0x149407583a71506))) (q (q (w 0x43c43988770af6 0x102a075c29b015e 0x219208fc4150096 0x43c37f885f0122) (w 0x2464aa8fa907d2 0x2420f2c0f505a5 0xa6c075824b0e86 0x2c3a048c85d015e)) (q (w 0x13e42ff40af96e6 0x3dcc12540eb8d7e 0x2aec15786048537 0x24640758c6a891b) (w 0x3ae33a83511a16 0x8e43e4865d163d 0x1040bd8e0b0f5a 0xef41308abb0c0a))))))) (q (q (q (q (q (q (w 0xd4c1a686751bd2 0x130c66380dc82f7 0x193c5418c8d0da6 0x246229cc57b0a4a) (w 0x21546df86bf02f6 0x217c33a80eb0a72 0x6641ce824b0eb2 0x3ae14d827f0122)) (q (w 0x3eac0bdc75910b5 0x19d41a88da28537 0x2a0c36982fe8a73 0x217c29c8f7285ff) (w 0xd141c5800e8a73 0x20ec3dc82d701b2 0x215429c88511a8a 0x56c3ae885305fe))) (q (q (w 0x92c2bd8759109e 0x244087829b01d6 0x3ae0d984148123 0xaca048c09110b9) (w 0x3302087c9b10b0e 0x6440f2429b990e 0x6ec14a81be83cb 0x43e1a8810e85ff)) (q (w 0xc6c23f853f12d5 0x1acc08a81090656 0x2421c5cabd1a0a 0x17a41514539807a) (w 0x18414945718e36 0x34140d381ad02d6 0x31ec5ce42938c5e 0x171e1d885f08b0f)))) (q (q (q (w 0x34b4175870d0be1 0x8f468242eb8692 0xe744268f7310be 0x92c18b87590496) (w 0xa9c17785870bd3 0xdec29c857b0db6 0x171a2c3c24b073a 0x9c414d465d82ca)) (q (w 0x2fd4007429b90d2 0x21441388a850f97 0x197404885390bc6 0x178c4f687170e1e) (w 0x1c3e2c380910a72 0x321c5428bd9001d 0x9c40e886f506da 0x2442f188690536))) (q (q (w 0x1dd405387ca8537 0x17d40fe817f0f5a 0x1794578417f90a2 0x74437a871b0cae) (w 0x18402f816902fe 0x8f413881ad034e 0x2442f1885f10a2 0xa6c0a3857b0eb2)) (q (w 0x5fe29c816102ca 0x1c3c3ac8b9d18f2 0xdec29c86db0b0e 0xe2a14dc24b073a) (w 0xa4c1c681470a6e 0x217c01c823d04c2 0xd445b0884d001e 0x17a43ac8c791ee6))))) (q (q (q (q (w 0x15ec36d82a705de 0x14e414d80db01b2 0xa4e125839d06f6 0x3c0c68b131c7d) (w 0xa4414b89ed10a2 0x36c06c80910bc6 0xbac16942918a72 0x3c138819101ea)) (q (w 0x3642f1885102fe 0x1d6463c8f7301b6 0x14e414d82930522 0x92c2bd839d0122) (w 0x16c08e417f90aa 0x245c10b81ba823b 0x85e51381d11606 0x21c17f811d0045))) (q (q (w 0x4dc1c3883f044a 0x21941a88389026a 0x200c1ca83170aaa 0x18dc085833d144e) (w 0x8e4f688510bc6 0x9d41398217001d 0x376c0118570823b 0xe747d9857b1a8a)) (q (w 0x47412587590e62 0x42c29c815b1006 0x178c0bf863718aa 0x1c4c36c40238122) (w 0x42c0ad811d0bda 0x6ea08ec5e30c6e 0x4dc112883f00d2 0x37ba10bc389070e)))) (q (q (q (w 0x293c15b84f91ebe 0x1edc3d6810f02fa 0x2af410b832b0636 0x155442f886506a2) (w 0x17d401c815b0332 0x62c40183950c6e 0x3c08e87b910a2 0x1cc401180d909be)) (q (w 0x200c0858c550eb2 0x178c0ad85ed0cae 0x92c0bf85390c6e 0x8e42a839d0122) (w 0x3c6b383d70815 0x14946468a6901b2 0x14e40b2824b0af6 0x8c7b083a70c6a))) (q (q (w 0x11a434d40238122 0x169428f850e8123 0x43e73f82d08217 0x143a08ec6250bfd) (w 0x34720bec4bf0a32 0x5fe16889850692 0x2cf210bc23d0d59 0x3eec273424b8d16)) (q (w 0xa4e07c82cc8523 0x134a14dc2dd13f1 0x1a7c70242eb938e 0xbfe0e5841f093e) (w 0x3ad21c5c015034d 0x156c3fa439d82d6 0x10c432f45378ef2 0x31142288a808a73)))))) (q (q (q (q (q (w 0x142456883e08ae3 0x184c30a82cf0d16 0x184402b81928b0f 0x38cc00745e58c26) (w 0x1a7e01188568bd3 0x6fa387c05705a5 0x1c9a398ce1700ee 0x77442c47cb9dca)) (q (w 0x1ffe615800e8faf 0x20262f18e6b0c31 0x1862409c331029d 0x2e32413c50f0da6) (w 0x1caa435c32f066e 0x394a436c5930cf6 0x14241f248738c3e 0x1a4c1ec861087cb))) (q (q (w 0x241e32d8e08910f 0x246e5718af509f5 0x37ba4a6c231184d 0x1eea4aac32d063a) (w 0x1db24b4cca71766 0x38f24b8c71b0de2 0x3db24becf4f00ae 0x2c2453749858666)) (q (w 0x154c20e498d82ca 0x9e407980c6938f 0x122411f49f9898e 0x1f044118660942b) (w 0x293e2c88d688cc3 0x37fa540c6330bdd 0x72c0c687d9043e 0x31f43398da0957b)))) (q (q (q (w 0x2b463a388d0957f 0x2e5438386e511d1 0x3a0c3554ae58ace 0x12e42ca88fa95e3) (w 0xb7c3208d3695eb 0x27ae01489ea9663 0x51c36189ef0be5 0x27be1948289050a)) (q (w 0x2cf60ee8023118d 0x31fa5b8c5b316e1 0x14d427d4b738cc6 0x10bc0594b7f8972) (w 0x24d649a85988167 0x17c248ec3511239 0x19fc49a4b918cd6 0x33c06b8ef69737))) (q (q (w 0x11bc6cd4bc584ca 0x3c125ecc13108d6 0xf043bc4bf5819e 0x5e41e08604984f) (w 0x311625b84d29857 0x12144ee4c5d819e 0x33ec62b8aba98f7 0x28ec2694c578cea)) (q (w 0x32666068ed89903 0x2f9a3e1c7c30485 0x19644854cc186aa 0x30ec2ff4d03872e) (w 0xc0451e4c3b8c02 0x34762d28a8a8603 0x2b0c309874915a5 0x15b46404d2d8c66))))) (q (q (q (q (w 0xd445098d049a67 0xd941694a138dc6 0x12945504d3781f2 0x340e2b48d029b17) (w 0x1854308821d0d39 0x36863108e889b2b 0x139a22ec52308b9 0x3245764da38a32)) (q (w 0x36a632589e895db 0x20226dfc52909cd 0x3adc27d4ddb9626 0x162c2e24ddf8972) (w 0x167c6704df3890a 0x389e36084fe9c2f 0xf6436c854b0849 0x18c46874e298bc6))) (q (q (w 0x197416a8b9d0bde 0x9c454c83b102ca 0x17c25cec5e31a8a 0xc4a188c2950622) (w 0x2a7a718cd650986 0x18b44774a9f8dee 0x26964d289e891df 0x9c2074e3f8816)) (q (w 0x17ac0fa843d02ce 0x2a8442a4e5393d2 0x345409a847308ee 0x15ac3fa867b1056) (w 0x1c42c88530ab2 0x1566315885b0a9e 0x1f0447483370e09 0x29cc0298af88ad7)))) (q (q (q (w 0x2a3a415c27105aa 0x1afc383413d827a 0x12cc1a188f8951f 0xf6412548f983ba) (w 0x5cc3108f9c8497 0x32d601a8cb49cbb 0x17aa730c3a71a69 0xca429d4e6b8cca)) (q (w 0x3986730899c9cfb 0x39a2744c329136d 0x22044744e69847a 0x3ad62bc89e89d27) (w 0x3af6308846d0a1d 0x3b2e234846d0a29 0x30a22cec59d0b89 0xf645634e4b9c96))) (q (q (w 0x3bb62b98424958f 0x32d665a8ef78af2 0x35566ad87b51aa9 0x356e0f181db071d) (w 0x103a616c4c31859 0x1c2a782c3d700d6 0x123a783c3370cb6 0x123e2e685c908a2)) (q (w 0x33f2243c139090d 0x153c5474cfd865e 0x34c62cf8d30951f 0x186c796c39513dd) (w 0x2a027a0c0071302 0x16bc7dd4a818bc6 0x3d561e98f549e8f 0x3d7626180d909d1)))))))) (q (q (q (q (q (q (q (w 0xa227afc3411a1d 0x25b27b6c1d703aa 0x38c2e6496d8062 0x4243834f738abe) (w 0x3e0605a8d929eef 0x3eec212857f09cd 0xed44bf82d29f1f 0x25fe30085ff02d2)) (q (w 0x2ea42d78c230a25 0x3e7607c84bf19e6 0x142455e8ad31bfd 0x37fe078800e957b) (w 0x315a5cbcb971a99 0x27aa62bc60502d2 0x5742f685ef0886 0x3536135839c93d7))) (q (q (w 0x35627a3c5b51e8d 0x3e8635581cb0cae 0x1aca7d1c0f90535 0x1b6211ac62d046a) (w 0x2d405c85110a8e 0x151e33287c68173 0x195c37185670e05 0x312c68883e29f4b)) (q (w 0x344609d8d1e9897 0x145a7d6c2250d79 0x18a44444fb581f2 0x25f41f04fb79106) (w 0x10ec2c24fb99e9e 0x12dc1ce82b49f7b 0x12fc2874fbf8d92 0x199c3e34fc18a3a)))) (q (q (q (w 0xe9c3698da89f93 0x1c2a7e5c529133a 0x1f7c5e84c5f98be 0x2ed65da8c429f9b) (w 0x1092621c6b50e35 0x7c4f84fcf8b6a 0xe9c611840a9fa3 0x134a7e9c51b19e6)) (q (w 0x3a7e8c4d11fa2 0xb1c28b4f119e22 0x243c47f4fd58dae 0x1852487c4bf1936) (w 0xf4c2f18635043a 0x135234cc6990d3a 0x3f5e0a8839b003a 0x92a528c39714a1))) (q (q (w 0x1a0c394424b8c62 0x1c9422b83f48d07 0xf2a22bc59308ea 0xf2e1fa83fd007e) (w 0x3f662c984750b89 0x38962f186371c49 0xb3a289c3df0a25 0x17f27edc27901e6)) (q (w 0x33422fec06d07a2 0x10924cdcce51336 0xcb41ac4cd18af2 0x2b8c1068f5312d6) (w 0x1fc43ea86e30e52 0x3f763ef83a09ea7 0x2d6a7efc1d70719 0xec45e741038206))))) (q (q (q (q (w 0x32b44cd8c1096b7 0x33d27f0c4bf0a3a 0x19d43e54cf581ee 0x1a727f1c3510f97) (w 0x2ed44834fe5843e 0x32c383870b0d7e 0xcd4132861d145e 0x113e22785709fcf)) (q (w 0x84e18281eb0425 0x15c625c84bb1355 0x3fa650886c31309 0x21343178a1510bd) (w 0x8cc7584feb90c2 0x6b47428ddf03fe 0x1f1c0a386570352 0x120423c83950bde))) (q (q (w 0x178c31783fb07f2 0x1d9442942338c62 0x1852240c23b08f3 0xed424081ab02d2) (w 0x18c43a688650466 0x3fac4ef862f0bc6 0x8c431884d107e 0x215428c885910c2)) (q (w 0x2f7a119c5270a4a 0x145436b83b51dc6 0x305a240c0f90a22 0x3d9a60bc3e108ce) (w 0x150c7994eb187ae 0x58427684470ce2 0x130c06c8a850bd6 0x38cc00783a71ec2)))) (q (q (q (w 0x2f2a771c5e31d62 0x18ac4c088d916a2 0x32443d88f5047a 0x1ee442388f11162) (w 0x7e43338b6f0546 0x17bc2f683950cae 0x233c13885e302c2 0x184a423c6351dc6)) (q (w 0xa7c15f836f1fca 0x1e0a43dc271062a 0x1e0e138829f0586 0x178c0b088471021) (w 0x211e10f82d29023 0x21ea5a8c18d15b2 0xc1421283e11676 0x178c30a82d308d2))) (q (q (w 0x1b3c0e6800d04e2 0x30405d84c70986 0xafc14f487b8992 0x19c2182c271060a) (w 0x110c1d98ee39e66 0xcf414a85ef0bda 0x2c2f183151206 0x131c26186cf039a)) (q (w 0x184a18ac4c90182 0x2ec18a830510f6 0x2cec1f043058bc6 0x11a456980f3084a) (w 0x3430a861305a6 0x1b64503830f0df6 0x73c2f18271060a 0x110c7714315839a)))))) (q (q (q (q (q (w 0xa6444585ef0bda 0x1e0c06c80b51206 0xc2437d830f062a 0xc1436c83130dea) (w 0xc1613885e3039a 0x15b418ac32f1149 0x1b6437087050e06 0x2dbc06c80bb1022)) (q (w 0x17b432b81f90546 0x6340e881611b22 0xc1400582710bc6 0x17b43338fe48df7) (w 0x1b640e882990e72 0x2ec5a882d3059e 0x11a41828271016a 0x178c37d86130c2a))) (q (q (w 0x17b40fc82a28177 0x3bc5a846fb82c2 0xc1405d86fb03a2 0x2c9205dc2710bc6) (w 0x108c15181d10996 0x17b41f0888b0cce 0xc1600481651c66 0x24e462183850bd5)) (q (w 0x2d4434e89ed0cc6 0x1854309805507ba 0x36441388eb10322 0xe1605d800f0bc6) (w 0x18521eeceb10bd1 0x63456c869707c2 0x38cc44582a313da 0x178c1c2800902ca)))) (q (q (q (w 0xcf40e8438584e2 0xebc37d82a30ce2 0xc142f785ed1116 0x64400781651c66) (w 0x178c309861115b2 0x2efa182c0bb04e2 0x1a541b780c513da 0x36441c28dc30de2)) (q (w 0xe1618282710bc6 0x5945388eb10765 0x108433889e90bda 0x178c50386d90996) (w 0x1a241c280bb04e2 0x3ac400745e9860a 0x1bec2f780331116 0x2ec13885e302c2))) (q (q (w 0xecc35a85ea8f07 0xc3c36c84cb0842 0x185402a8ad305a6 0x9c42f18eb10322) (w 0x2ec00783050176 0x17a63c185e903a2 0x17b41d786b50ce1 0x178c2f481650bde)) (q (w 0xe163c18385060a 0x1540078e3307c1 0x63434b8b510c2a 0x2ec13885e3070a) (w 0x39ac2124305860a 0xc3c36c84c11f76 0x183c1f0805505a6 0x2fdc63b81d104e2))))) (q (q (q (q (w 0xe1634583050bc6 0x3a2f4c19114d9 0x6442f4881194de 0x2ec1c286150bd3) (w 0x20421c2c3050bc6 0x184a408c00f02ca 0xc1405d85e30bd2 0x1bec26f85ee8bd3)) (q (w 0x1ce41b786d902c2 0x1545a882d315a6 0x178c40881910c2a 0x17a418280bb04e2) (w 0xc141ee8384860b 0xc1605d85e30bd2 0xe162f180bb1021 0x19c21eec3df1ecd))) (q (q (w 0x17b4212833d0d16 0xcc53883af0546 0x17ba26fc5e3001e 0x7444e184df14da) (w 0x1854308818d0f06 0xf741c280bb04e2 0x19c226fc5e3060a 0x1b640c6813f0e26)) (q (w 0x10944e184c503a2 0x17b444583af0546 0x1e0c00781650bde 0xf741c280bb04e2) (w 0x137c1ec83d30bc6 0xdbc37e40bb860a 0x1084187866f0cd6 0xe167bc85f0860b)))) (q (q (q (w 0x137e05d863110bd 0x2e4205fc4c5017d 0x17a60b28425075e 0x1de43bf855917fd) (w 0x18402f89ab10ca 0xfd423b8485109a 0xe54430885507f2 0x285441f43f9814e)) (q (w 0xfe41c24559909a 0xb541698dc30cd6 0x3f6c07984c7084a 0x178c05f85e9001e) (w 0x18cc31a861b04e2 0x2ec30583b50c6e 0xe1626f83d907be 0xfe632b870510c5))) (q (q (w 0x218c345c32f10a5 0x156442a43f987f2 0x1b841fc85f08ab3 0x3c36c8165075e) (w 0xb4c16a80f30a16 0x182c13885e30596 0xfe61c283df0176 0x1bee42a8feb107d)) (q (w 0x1c4e1fc866f1029 0x1e0e0b283af0be1 0x3f6c13882c11a71 0x131c36c830f0dfa) (w 0x178c3898783001e 0xf7c05d860b04e2 0xb061fc83850842 0x2d240198d0f0be1))))))) (q (w 0x3f6c5de81651532 0x182c31882710bc6 0xb543b340338176 0x109426286d90dee) (w 0x18cc31882710bc6 0xb0401983d90176 0x19c857070a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(12,1315075283132653581),(13,855785096552431751),(17,139102516093015),(25,8523364152535286210741),(30,139103724535895),(44,69823804943402543954854023),(50,257522661221307970811783872528),(51,756683909819277361),(61,109962438246537),(62,1080969475564830864),(65,563003834994483255),(69,616563963369094323335022846103),(70,113260906021007),(72,1080995317645107374),(74,7121298999747529670705),(75,47834460618805),(76,572024230469156911),(80,53332622876737),(85,1819489987813892140),(87,3800421132488084480022),(89,468425493705203782),(92,68312389455026564260602003),(93,127558852468917),(94,1121523314164293729),(95,1139534965237276850),(97,100067639189659),(98,117661972979867),(111,761165517469425716),(112,14228553877),(113,68725181653069),(117,574469467897426503481458761893),(126,563003285574426692),(127,76775645027646455489609894),(128,572010484829167686),(129,986406527840714899),(133,9408852905719624179910),(134,32989040254995),(135,569514685130579030131716055190),(141,21103563449339704488568802540509085702),(142,4464607518428148318249),(143,8560262142083443753095),(158,436884902009708561),(159,8892375605650314879142),(166,222852783929026279072388710420),(182,15089828512194930057237),(189,16980516960),(190,1013431976379195590),(191,534855083523314634201018392686),(199,1121523314298577031),(206,436899746759024661),(215,8375677594009993519254),(227,623994323909180582197724250245),(228,220455974060076),(236,4169432591649823129647),(238,16979255381),(239,572024227247915055),(242,1040435979809603719),(243,391858252457369607),(244,8707908162161353302184),(249,98967322140813),(253,9187518997881305768086),(259,30239925592079),(265,12819341489),(266,4868293345967529398097962876371080),(267,4169459615997977174057),(276,1315111018065862660),(281,8523409191281278386320),(282,4169450593403479105577),(283,905329640121639047),(287,5030631843703525104064300205809681),(290,12080291861),(293,132506655056079),(294,106115355779217),(297,4021858624766025973828),(301,9187334333253415149718),(303,1080987069898621072),(304,572019280922140745),(311,132506319167657),(317,828762948898046100),(318,900799097895395409),(325,69827377856604),(326,35737685065760),(328,8117549295912521187534),(329,968378385838825650),(333,1121502422369714326),(340,12953329760),(342,15101075582),(348,108308070047826),(356,896276805966422054),(372,864792845495894069),(373,414377898989232148),(380,106115288703030),(381,1148555356684542047),(382,68726725247027),(383,628946386297930151885490462885),(384,8338666980381257539644),(386,1130533812356767927),(389,68726725247041),(390,119859586490514),(392,75868433991950390196117685),(393,124258908332187),(394,954868682508107837),(413,139101174472878),(417,68725181661237),(430,4648863265240792809516),(431,106115691372716),(432,12953575596),(436,8006751685094735937600),(439,140200551833772),(440,17114325164),(446,4058752127206894723113),(448,648580473110831136),(453,3837138962656239099909),(462,17531453724441157293981700),(479,139100301344855),(482,17114833008),(485,807168341448901064183173947460),(494,8560329705974398378119),(498,8486479664990051819654),(501,132504305901737),(503,68725181661252),(511,954878033323925636),(513,1062960026334036105),(515,2587126029899132687973755186663384374950854660),(516,623997043771008382165281317033),(521,9187518998432269648040),(526,224306412503116),(537,648580475258634272),(551,468430991934496847),(555,38387896246746154290192452),(556,38387453479846891496267846),(558,1121514518205628585),(559,972895730300788883),(572,16175079488),(576,549710667369923768267649646695),(579,68725986893841),(582,33249297426088228964261943),(583,831929559901807477600748306448),(584,4685981960860726591535),(589,1085494518219399313),(592,119860794826897),(598,77077913330979720920457388),(599,1035937876733272169),(606,14757823148216879308818),(621,1139538264241840329),(623,127005875413104),(633,126457259958377),(641,1126024165750956215),(646,122608969900183),(649,8523368657784918950023),(667,37782363308677425270931460),(668,1639371844329447468),(669,563000534983155748),(670,1139538264241840292),(671,572007736318550042),(675,132506654974148),(676,3837251556495415623687),(680,4685891865225860669488),(682,131954818097257),(684,74962256154074683531993192),(686,70124929224335269256724533),(693,1012672735568818532255474860078),(696,2292127711867563191954186176897030),(705,138553499295956),(707,40047699464045248324207206087781662886),(717,53332421566496),(718,866596112242166784197556568142),(720,69825095983126),(724,571987392802971689),(737,51130982113313),(739,1062973771168907397),(752,563009333223759925),(754,71939646596776408078729384),(756,9335070434673412186245),(763,4095650118955552137298),(764,8032148673972031706720393975250985),(765,4095641109555126394930),(766,7859249837935705792647),(774,571992890495377446),(779,70126220757660545743331415),(796,1148554810352263394),(797,1062976520820695236),(799,391843407506776071),(808,38388006895679902000422967),(810,34155475169369098644021280),(814,1062973771169046661),(816,4575283464424686731308),(833,110621398517234025747955790),(835,38085258954455229361668140),(837,12885925949),(840,1080990367828877417),(844,9372026984761090752713),(847,139096341798996),(861,9298280533713791295624),(886,67623992074276),(887,70126036420842894237401220),(893,1117024662406365328),(900,490925348289396781),(903,7342659925882862485639),(908,9335070436322008604836),(912,127006747730084),(919,201766424133708),(920,574464631308591724591334948998),(922,9408961000904961892502),(952,2804229396311381688324),(953,213856219611140),(954,216055242866692),(955,243207025469734916),(956,218254266122244),(957,414377898519330836),(958,213858904293420),(959,222652312633348),(960,224851335888900),(962,2576145820408806596963043438116868),(963,1130534363857469606),(964,33854018585804027250196524),(965,160950945671151469604966121478),(966,1035923583082487951),(968,3252503),(969,8322285632),(970,3350807),(971,508960088569323561),(972,58035486826500206619902100),(973,14905541230836763238432),(974,1135006070466060309),(976,3219749),(977,3252517),(978,7423676388582859890083266424193084),(980,3350821),(981,17114603644),(983,3252519),(984,418870503500283925),(985,117112150016204),(986,3350823),(987,216057927548972),(988,103366375415977),(989,217707194990636),(990,213861052039244),(991,222105241501740),(992,224854020571180),(993,19344953156848290564997136),(995,132506990731460),(996,216060075294796),(997,4685981958661636341798),(998,3187007),(1003,16980295765),(1004,8523251547150365327510),(1006,3219781),(1007,3252549),(1008,3318085),(1010,3187015),(1012,3252551),(1013,3285319),(1014,3318087),(1016,222657145061452),(1017,14942268070955837972498),(1018,217709342736460),(1019,14647120165776485146642),(1020,26643054691),(1021,27381252195),(1022,33853465129440271045066768),(1023,70125667467947571359662214),(1024,3318097),(1025,127006747828393),(1026,27112816739),(1027,9371981927318366920809),(1028,8781690619463804051628),(1029,1747420847360221188),(1030,574473998380395573308752715798),(1031,3318111),(1032,8560307180827153940614),(1033,10773173287763390537732),(1034,12819292332),(1035,418881500093194260),(1036,8486403092796035375156),(1037,65289853454961072554352700),(1038,18135842856281024290144260),(1043,71939609662750368669941926),(1044,18135842856281025699545094),(1045,1148524020133961863),(1047,1085491219550249096),(1048,8560329705973257527465),(1049,9408969986663807099028),(1050,9408668240540568223894),(1051,16980516928),(1052,274748717414916102),(1053,959367338091946117),(1054,824258248953725061),(1056,9335137987568781041812),(1058,8855301925678172479529),(1059,8818367923833254756502),(1061,6936804533563708219540),(1077,567522276753776686),(1078,572019281593229374),(1081,4169428079254102941764),(1082,8855473075661977755750),(1088,4169432591651031146543),(1091,9408884439714182652111),(1093,8560307180278673342613),(1116,626472924070980610593578713256),(1136,1116981226327769152),(1138,9408681751339047633046),(1140,37783101318059662709833774),(1143,9150665990448251215913),(1147,16911966269),(1148,1143983580423823413),(1149,463922444504809545),(1150,463924093772251215),(1151,139103053717710),(1152,105007051849766),(1153,855785096552554646),(1154,69827377741886),(1155,2535581007850779731441294495596550),(1156,67626139820100),(1157,563009333223923780),(1158,69825297276990),(1159,9408979007059282010313),(1160,3837386676579804168214),(1161,463922444504735766),(1162,2576009637332894140240437096529924),(1163,1071984270166614182),(1164,572024230469492798),(1165,574473999819390250738065793106),(1166,572017630178107414),(1167,51682885394454),(1168,34088551882774),(1169,1008876141358522400),(1170,1013428127551529110),(1171,7969952822025367494789),(1172,17114832960),(1173,8456732736),(1174,508942495712141344),(1175,136897519943744),(1176,119305065365576),(1177,4685981958111276572727),(1178,3542202753600629358668),(1179,4612109407376003186714),(1181,4464621033075656753200),(1182,1148519072331514006),(1183,1148519072331612310),(1184,15637348424),(1185,101709120978984),(1186,1040449725718405270),(1187,8560329705974398525606),(1188,101712879157288),(1189,1121520016703504534),(1190,562985690569449504),(1191,968384434159108228),(1192,101716972797992),(1193,9335025395928628043977),(1194,314474552415622775944287592494),(1195,123709488177287),(1196,1148536666665328775),(1197,81922005590101),(1198,76171182117836391251017861),(1199,572024227046481959),(1200,387322213545590788),(1201,106115355779241),(1202,30240126828564),(1203,5132068656567198261872026636910624),(1204,14610384306913283522592),(1205,3320765255823988736044),(1206,98417364869254),(1207,959370087072440467),(1208,626472622134718654160500687036),(1209,105007722922016),(1210,999917328870719623),(1211,972895731106521223),(1212,292763115857379348),(1213,100617327526020),(1214,140203907670151),(1215,4381532846036382140717100620898402),(1216,47834460618772),(1217,666600918867165236),(1218,562979093835259945),(1219,9335052421375286984858),(1220,382843355748802580),(1221,33854018585810625662386222),(1222,8560248618089079537797),(1223,72845197092194933510815880),(1224,88517196349520),(1225,68727664771125),(1226,68727664812085),(1227,117110136283270),(1228,1144052860663316655),(1229,9187478466036428349572),(1230,972894631594893460),(1231,508942496181854240),(1232,508960090515800137),(1233,69827377725500),(1234,9298240004618700071108),(1235,72544109484064626829803720),(1236,136901613240372),(1238,572010483352526896),(1239,68723839205408),(1240,571992890495352870),(1241,563012082338373673),(1242,572025878327337013),(1243,32989040255012),(1244,68727664771137),(1245,436884902009765905),(1246,508960088569380881),(1247,1044959372659728548),(1248,574474002033391393988452622470),(1249,1017933926738911410),(1250,70125667467947571225436293),(1251,15053106167432971141196),(1252,572010484829143110),(1253,1080932636555747369),(1254,8560307180828496044165),(1255,53332018872373),(1256,16711123008),(1257,563000534983155732),(1258,869295895300423853),(1259,508960090515644448),(1260,51131653275669),(1261,34088551882790),(1262,68725986951200),(1263,109960826789897),(1264,100615448477828),(1265,2140029502323630850052),(1266,7121298997547969544253),(1267,3320792278522472734724),(1268,9298240004618700030148),(1269,76171182117836389304574085),(1270,139100905971886),(1271,8560172024452035813396),(1272,3320765255824928448516),(1273,68723839320112),(1274,81919790981188),(1275,563012080190865449),(1276,968374535534575763),(1277,1080932634408239145),(1278,69822679752751),(1279,508942496047636512),(1280,508966138500735024),(1281,508960090381426720),(1282,4612194960922965778464),(1283,140204578291884),(1284,4169432570756484874248),(1285,4169292959168036388872),(1286,4169401049959085973512),(1287,30240126844950),(1288,563017031214440493),(1289,4686036006802416959543),(1290,614090801233340466804254122001),(1291,8560307153885360521301),(1292,572010483352567863),(1293,563017029805252677),(1294,1747458235386396716),(1295,4132561614353581309996),(1296,51682885427219),(1297,846777897297813668),(1298,6936804533563036868742),(1299,1040433780048076967),(1300,623994323909315716578583052420),(1301,132504910110884),(1302,563009331411722260),(1303,32989040254996),(1304,562985691240636436),(1305,4169432588350818664516),(1306,4058752127206357917734),(1307,563009333223923732),(1308,106115557138606),(1309,68725651431484),(1310,563000536661000252),(1311,1121499673590669445),(1312,53332018855968),(1313,900812295524917382),(1314,828761849185280148),(1315,1139548159443697837),(1316,1121500773102297238),(1317,1139538264241578148),(1318,108311895253074),(1319,4685981958111478079561),(1320,436895898602676297),(1321,53332018872340),(1322,53332622876704),(1323,1121523315104096440),(1324,15100510272),(1325,1148555359906652350),(1326,140203706245310),(1327,2361467000100808409132),(1328,47834460635158),(1329,53332153114677),(1330,9372026980361433440425),(1331,972894631594008597),(1332,1139531116745236676),(1333,4464621033075992297545),(1334,99516876472454),(1335,1044959372659425413),(1336,108312969494662),(1337,1148524020133961878),(1338,572010485164728352),(1339,1148555359906676919),(1340,68723168157716),(1341,572010484829044787),(1342,69827377766453),(1343,1764713253186938012756388855562244),(1344,136904701411492),(1345,1013430876733325513),(1346,1126024165952250003),(1347,53332153114644),(1348,68725181440053),(1349,1013431976379195542),(1350,563017031214342189),(1351,121504424288316),(1352,4649007398023202455628),(1353,508960090381090833),(1354,1017933376647291026),(1355,76169411045734638519992468),(1356,828761849185075333),(1357,138551351550127),(1358,1010193228048634083570570797104),(1359,1148542164492001458),(1360,8302025743298780012704),(1361,68010194893611054185111712),(1362,1067415241476603952),(1363,70125667467947571225600133),(1364,972895731307806868),(1365,1121523314164293758),(1366,68727664713781),(1367,68725315903508),(1368,68725315903541),(1369,1121523864994226360),(1370,136903694819512),(1371,136904298799288),(1372,495453140528291910),(1373,4058752127208035762198),(1374,42207857218949957066952125215829057702),(1375,616564265785070670788873166935),(1376,127558852591782),(1377,136904701427878),(1378,77077544414117043620905126),(1379,8523409190731657134287),(1380,1013430327178879174),(1381,968379483134885942),(1382,972895730301067411),(1383,118209782145156),(1384,1121528812594511956),(1385,1144046262788087982),(1386,38387490413869084560539692),(1387,31435871762645741338026025),(1389,69521019982603231002017926),(1390,4058752127206894788649),(1391,4685981958109665878057),(1392,554003234286264390),(1393,69827377872990),(1394,37783101318063511000547374),(1395,8597155632980245651604),(1396,1071983720074371111),(1397,571985728915503451014106456151),(1398,972894630654484501),(1399,136904701575352),(1400,2292179711696996144672912345350188),(1401,98966181159044),(1402,572013783632502857),(1403,549710364953821236456986525734),(1404,9408708773487305965734),(1405,10847144917140509089798),(1406,1035937873579024425),(1407,10847144930335655264275),(1408,105014636109975),(1409,1044962122310688903),(1410,572025879736934494),(1411,1022420481855627428),(1412,1022418282630906004),(1413,3837283095438514528273),(1414,8523224525002509566087),(1415,463918595878494230),(1416,4058752127208035786790),(1417,1076461478293684399),(1418,828762948898250902),(1419,1787976884513071108),(1420,77077839584549018143350918),(1421,70126220906302428157116551),(1422,455617248347862551842549194846),(1423,4686017992406793510960),(1424,1148555358832672879),(1425,1080943079768596521),(1427,8855301943827497287845),(1428,103912372674645),(1429,131951059410985),(1430,631424986754742959875395158166),(1431,103908211294240),(1432,9187518980837935972488),(1433,14228299911),(1434,1121500773102297223),(1435,131954818285649),(1436,1139534415213011092),(1438,1139533859148005463),(1439,69827377872958),(1440,1135033556780195901),(1441,309519165997544756919897989124),(1442,1080973869852729385),(1443,138004548583588),(1444,846777897163571333),(1445,3136320334185749331972),(1446,4169432588350818648072),(1447,31131979875570177766735876),(1448,8560329682332415287446),(1449,69825498669118),(1450,1837530776884428881),(1451,4538394495273078022217),(1452,1130522268155822230),(1453,990910129816895621),(1454,4575283472122610548780),(1455,490942942623146004),(1456,47832917008403),(1457,968380035106267314),(1458,118210453495989),(1459,53332421550148),(1460,69825498669088),(1461,572010485097603104),(1462,106115690905654),(1463,869298094457921700),(1464,140202699579596),(1465,139104396042404),(1466,8855513621256522236069),(1467,8191322747111268819079),(1468,3837386691973973729321),(1469,65289669037080275546341511),(1470,72542928523082759611424804),(1471,51133398310982),(1472,14905478154053029838880),(1473,1080990367828746281),(1474,869299193969549462),(1475,508960090381459488),(1476,4685981960860727042128),(1477,4648867771589467684908),(1478,4648867771589669011500),(1479,990910129817329812),(1481,68725651243067),(1482,8389361723),(1483,1040453574210543748),(1484,69827176046639),(1485,314470321470442572765213671500),(1486,5111781308203031810006233843400837),(1487,33852284393686771224117264),(1488,136903760986196),(1489,1022421581367271590),(1490,1040453574143418569),(1491,869298094457921684),(1492,999917329072070806),(1493,3837386676580274069545),(1494,30239858483222),(1495,247725470584791078),(1496,68725651152941),(1497,68725651284027),(1498,3837386691972967055367),(1499,15101075580),(1500,3837386691975651647561),(1501,3837386691975785865248),(1502,7342632904285098229892),(1504,8523224525001905701000),(1505,69825297080375),(1506,25995041347460474903633926),(1507,1148557009307435072),(1508,69277554966592),(1509,8781695141208057897161),(1510,1148550411634532553),(1511,990910129817288852),(1512,97926828689898649003040838),(1513,572025876515348512),(1514,468396903785209861),(1515,990910129816895557),(1516,77077212323189069018562710),(1517,571992889958408224),(1518,999917878962077719),(1519,968378385771675814),(1520,972895727079120967),(1521,972895723387936791),(1522,14905541203348301398060),(1523,69826370846779),(1524,37782363340203724858834988),(1525,4132561614353581310013),(1526,1819489987276906528),(1527,136903694680233),(1528,68725651497020),(1529,1819489987478298665),(1530,1787975784867209222),(1531,8892375605650314944687),(1532,1148548762098712766),(1533,999917329072046230),(1534,314465183056012789434441646124),(1535,50583642480708),(1536,571989591960469526),(1537,549710667369743584149977751590),(1538,999917878961037335),(1539,138553499295951),(1540,68725987065921),(1541,68727664812097),(1542,1824027674583752780),(1543,1783495277937418316),(1544,1121517267924459668),(1545,70126220825214540153864254),(1546,1148536114828992690),(1547,77078245336349749439611014),(1548,1130504673687797908),(1549,999917328870326343),(1550,999917328869679127),(1551,70126220933327874010955926),(1552,9297978721614351212598),(1553,981902929958609095),(1554,968391031363379333),(1555,14647178705423942434820),(1556,70126220951332925597876358),(1557,4058752127207096115207),(1558,972894630655205523),(1559,4648867771589668995111),(1560,3837386668332997222436),(1561,8191327264457543311495),(1562,118211661054084),(1563,1148536114828992693),(1564,3837359659931050475552),(1565,807170154911494033511581073480),(1566,33853944681730844303654916),(1567,2271899774345981467347977513771069),(1568,463906499438460975),(1570,50583239294995),(1571,7674638256168252850309),(1572,4132561606655657492524),(1573,631418941461512557183219908808),(1574,5172564151737207253092909745405990),(1575,9408961004756541432034),(1576,563017030878896181),(1577,981902380739747991),(1578,1044962121438535813),(1579,30575955898485086412284305518407376966),(1580,1035950524204638342),(1581,8523368657784315240595),(1582,50583239565331),(1583,8560172045896539406396),(1584,131404995559591),(1585,124255820685381),(1586,569517707998579934010404946054),(1587,69521204589670402100478086),(1588,508963389319012425),(1589,572019281996005438),(1590,1076477972109123721),(1591,905329640121639048),(1592,14499433610549794291756),(1593,2109610787862593415526467190202438),(1594,3732416484562157569832648654241855),(1595,1085495068713197741),(1596,1080973873006977129),(1597,563012082338439200),(1598,9187550532977523703905),(1599,132506990731428),(1600,563000536660934676),(1601,136905037242564),(1602,100615448576132),(1603,12282159236),(1604,959367887847833733),(1605,972895731307823254),(1606,1013430876733251732),(1607,9664471073),(1608,1121523314097315975),(1609,69520245219352135872135336),(1610,455617249159622868925638058020),(1611,136905171460193),(1612,38386973868998526354579500),(1613,120960709206217),(1614,1121523864994128056),(1615,136903627710648),(1616,69827377668149),(1617,7969961830873688367239),(1618,563003285842878496),(1619,563000535318634528),(1620,52232909922324),(1621,137454457340082),(1622,990910679573217413),(1623,7268863942938726662278),(1624,549493036112338997),(1625,69827377725505),(1626,8302007727800624390277),(1627,62128917159968),(1628,1085494518957596873),(1629,9408884439714182586569),(1630,27203967239142594794635270),(1631,35737685082132),(1632,69826370822199),(1633,46733606707253),(1634,1067452079008948356),(1635,8560307184677793996933),(1636,70126220906306276448305288),(1637,2140029502325107499012),(1638,1062977069704093860),(1639,972895731106570390),(1640,1013431426824708302),(1641,8560226109437797523465),(1642,9187451436741075992709),(1643,972894631594926228),(1644,436884902143926289),(1645,1076417492459208774),(1646,34155733477830425617817632),(1647,4686022496006085025847),(1648,999917878962176135),(1649,999917878962151559),(1650,1121518367436087431),(1651,1139543212446990500),(1652,4686036006804967137335),(1653,12080816263),(1654,4686035998007800373303),(1655,65289853454939626171441202),(1656,35737819324436),(1657,1139528917520589001),(1658,999917328870793351),(1659,139105066508434),(1660,53331481927712),(1661,572025879736934462),(1662,68723839205393),(1663,972894630990479507),(1664,571996610465446166234165280937),(1665,563012081533165641),(1666,571992890830938160),(1667,1085485721992159433),(1668,571992890495352854),(1669,571992890495377430),(1670,4169459613796873543697),(1671,1135039063399170237),(1672,103910358917182),(1673,1121523315305283753),(1674,4169459613797343305769),(1675,562985691106394148),(1676,1787976332609732614),(1677,76473745587105729365844137),(1678,1148541614467752086),(1679,103908211408928),(1680,81917643251765),(1681,1315075283132653589),(1682,53330676531260),(1683,569519521424225367597751271558),(1684,1062977070911889577),(1685,31133160660864922755940356),(1686,75264487748621820547678374),(1687,120411020517526),(1688,1013430327178879126),(1689,68725181480980),(1690,8560239617486827618436),(1691,968380035039117478),(1693,1139534415213011140),(1694,8523224525002509721750),(1695,1139548160517439581),(1696,828762948898160788),(1697,10256777048639016419346),(1698,100617462030484),(1699,8560307183028324827285),(1700,65289853509024612403519621),(1701,423386197419933718),(1702,16624611785777595736539140),(1703,3136315825087826083861),(1704,1144046262788145329),(1705,255033179546521786635035754500),(1706,148380394030805228115620728096892037431302),(1707,38386715538020300621275180),(1708,8707908162161353261224),(1709,59927746158624),(1710,127006882062505),(1711,37783433377475084505653318),(1712,1842018980395655174),(1713,563003285440069692),(1714,959366236768223379),(1715,123709689569481),(1716,4685981958111276752969),(1717,2535603286540910613948541442342918),(1718,72846340961463739788607638),(1719,563017029805056045),(1720,16980582496),(1721,8855405520568055570473),(1722,1017926228882333860),(1723,1764713253186827332293595865694212),(1724,563000534513369133),(1725,131957436235919),(1726,391858251249369095),(1727,4169450606599229218833),(1728,572010484829167638),(1729,16980582512),(1730,100061262913589),(1731,129757941899301),(1732,4686036006804967399511),(1733,8302025743298309914769),(1734,34156139369251541522817057),(1735,950360688592978068),(1736,1139538264241643693),(1737,118211795820692),(1738,76775645027646455489872070),(1739,130857387614409),(1740,4021858626415561875526),(1741,77077802650529023699435670),(1742,1130525566757953686),(1743,1004372544080191591),(1744,4685981958111276490793),(1745,8302025743299115630788),(1746,106115422920873),(1747,314454301432251563378183651334),(1748,76171514195258514437906628),(1749,990909030104375444),(1750,222105711386670),(1751,8523251547150365376647),(1752,1121523865061089449),(1753,508960089911697440),(1754,1076487319165960367),(1755,972894631594336349),(1756,563012080190726176),(1757,33539064520742),(1758,468430989786751023),(1759,9187469457737461080260),(1760,4462657519994195737160312458649670),(1762,54432000286740),(1763,4649011904371877331020),(1764,66498779337646440900370566),(1765,4649079440771954163756),(1766,47832447107091),(1767,563017029335531597),(1768,16980582464),(1769,8818399452329718177942),(1770,1148549311787319474),(1771,563003286044188752),(1772,9408852905719624155286),(1773,571988146840934169516193472684),(1774,508963937866604583),(1775,563009333156831302),(1776,307043285955930541509908742220),(1777,999917878961578119),(1778,1040455223477985427),(1779,1040455223679312073),(1780,69826371084375),(1781,8302034716959037333646),(1782,38387564205356124442271766),(1783,38386900045993434027507756),(1784,1022438075987951764),(1785,4169401060405856100425),(1786,136903694672041),(1787,119311306784854),(1788,1121512863770214484),(1789,14905478154053365456928),(1790,3837386691974174916615),(1791,118207634522244),(1792,130857387352233),(1793,51130847756321),(1794,8892402627796626940069),(1795,2656412220204165152772),(1796,18135842874295424141901830),(1797,17531416839961858464342022),(1798,4169459613798484222000),(1799,15089860038491833032708),(1800,4058752127205888040982),(1801,572013781216305199),(1802,999917878961954963),(1803,8302021240249378291847),(1804,549710667369995835210221011076),(1805,1062977068563013765),(1806,4686022496006420889679),(1807,572004986935435337),(1808,508942495577874464),(1809,8560329705974398238855),(1810,127008022798471),(1811,67625804152854),(1812,69823399128564615236436123),(1813,563000536660934709),(1814,8389304373),(1815,9408965508355497320620),(1816,8338887690853832376467),(1817,1044959371854258309),(1818,563003285440184340),(1819,963883583378350217),(1820,178674532204588),(1821,81917307691044),(1822,140203907670182),(1823,623994323909315718777404965060),(1824,252568181091784311385539313736),(1825,459421593857802316),(1826,1040453574143393927),(1827,463904850171043881),(1828,4464575966839121977352),(1829,70126220951332925597876375),(1830,16979525696),(1831,463901001746030614),(1832,4058752127208035786803),(1833,41875550220002216351079281962383638693),(1834,4169459613798484017169),(1835,8191210144476200812679),(1836,1787996129121157170),(1837,4685914399718014181426),(1838,4169428067157797052452),(1839,108312298430598),(1840,574469468081893935421320233092),(1841,9187491977934352736390),(1842,1139534415213011077),(1843,38387232159450402621153321),(1844,4612194960923569856553),(1846,4685936917166730846270),(1847,38387232159441056772317225),(1848,179771359150084),(1849,8560226109437932273797),(1850,3837314620635906121735),(1851,161082346160172),(1852,68726725238869),(1853,9150449853405500694696),(1854,563000535318700068),(1855,1035941177416278183),(1856,70124818818631641123307656),(1857,34156250045217882449068076),(1858,69827377856572),(1859,67103352950408151153942548),(1860,562985691240636452),(1861,30829600855720029130375172),(1862,2576175538225075449395465706487852),(1863,33249297426088229165522985),(1864,4058752127208505663561),(1865,20771479616326887588873453073735303223),(1866,623989487689483388551901577412),(1867,1035941177416278159),(1868,508942496182009897),(1869,8302034750498370273430),(1870,77077581330138582339649705),(1871,810742502202318997),(1872,563003286044237904),(1873,68723436593188),(1874,572024229798355023),(1875,68725584339012),(1876,131952670613609),(1877,16980123760),(1878,69826370871355),(1879,549493036112338963),(1880,8560329705973458854023),(1881,3837206520499544596488),(1882,623994323909315723726549590212),(1883,68726725271643),(1884,1148555359906676929),(1885,68726724976693),(1886,574474002033400409435856822470),(1887,855784546662424726),(1888,27203708975711765798461486),(1889,508942496182009901),(1890,4169459613797343174701),(1891,508967238012370989),(1892,55617339886178502481190932),(1893,1076479072627450006),(1894,436895898468458528),(1895,30829748429675369062522886),(1896,4612235519711716900941),(1897,468426593351049284),(1898,1013431976379195575),(1899,990910679573217301),(1900,1819524072808636460),(1901,4685981958661636407358),(1902,982955826473883111824445194263),(1903,563017029469773901),(1904,1783487578738401321),(1906,554003234286264358),(1907,4685981958661636603942),(1908,222852783929048802568687697964),(1909,4169432579004298559535),(1910,1013431426489106636),(1911,2287643992259836583973),(1912,468430991934283783),(1913,468430992672546863),(1914,19647332235249081842548777),(1915,123709890928846),(1916,563017030140862524),(1917,414377899861377029),(1918,4169432579004164341805),(1919,68725986828350),(1920,53332018733109),(1921,88253614212431009995194372),(1922,70126220870269782511984775),(1923,68727060791341),(1924,508963938873499696),(1925,222105442885678),(1926,468412297619251205),(1927,35738289045525),(1928,1040442026183770246),(1929,46733271162933),(1930,35737148137504),(1931,8781695141206782714022),(1932,69521425837986203972141206),(1933,7969930299079091871753),(1934,572025878461669447),(1935,572025877991931983),(1936,1148557008233562176),(1937,77077581330115492394139817),(1938,68725584339004),(1939,110621398472192531379150926),(1940,314473646016437503046470606892),(1941,106115154485398),(1942,8559852238092166930452),(1943,140204711870528),(1944,1040432681274671254),(1946,68726725025851),(1947,4685936901221664596009),(1948,75260318252965477457862697),(1949,4685981960860659482665),(1950,572024230267854903),(1951,32988905766931),(1952,37783396366882900608983060),(1953,32989308690452),(1954,75264155175732809044598825),(1955,122609976647877),(1956,5132024102214232180264296217116804),(1957,4169450606598088564753),(1958,1463705617251622956),(1959,140203907670214),(1960,4169401049959085973511),(1961,314474552378742799696000426038),(1962,72846304040972139433107652),(1963,4169459609948582707241),(1964,29140078370836),(1965,4169459609948582846505),(1966,990910679572979859),(1967,8855504620655411175605),(1968,127007888842916),(1969,455617248347583299525170954260),(1970,12953043068),(1972,7121271975400583823510),(1973,1148545463831945391),(1974,29140346839060),(1975,1148555358832615535),(1976,468400752277233669),(1977,563003285440143392),(1978,16980582526),(1979,563017029804892187),(1981,119860593500357),(1982,15089765437608407670790),(1983,9224389967480831918212),(1984,968391031363133587),(1985,4169450606598088564777),(1986,136901614182454),(1987,1639378441399410732),(1988,4021858607171692167176),(1989,131948442607689),(1990,1130507972356915350),(1991,9335034404777351594190),(1992,4169459613796068098093),(1993,1139534963693428900),(1994,1139543210366369956),(1995,140204444541135),(1996,243207025671061508),(1997,382836208453361669),(1998,9335025397028340965559),(1999,563000536124137532),(2000,4706078631353063529990995095388240),(2001,1121514517668749490),(2002,130300651741281),(2003,126455112474729),(2004,1080956277666685031),(2005,131956831363177),(2006,8892402629997261094961),(2007,680113367083835445),(2008,855784545655636019),(2009,1139534964834541732),(2010,999917328870719671),(2011,8855337974270226407476),(2012,9408924972110023606472),(2013,119861063303365),(2014,1135030266232520913),(2015,210474894029341685010047090692),(2016,1121518367436087494),(2017,7342659926432953974919),(2018,855785096552529959),(2019,9408915964911037358277),(2020,132506654900397),(2021,76171514195251367612326036),(2022,119989724897865631441428550),(2023,122610177990860),(2024,27808614647920792275877960),(2025,76473118361778427094761673),(2026,8191322751510859112615),(2027,88254721147695765486141477),(2028,572010485164662857),(2029,968375087236694163),(2030,1787975236655292420),(2031,292768064733552672),(2032,1121518367771648213),(2033,38387564205356125113475110),(2034,1144046262788145343),(2035,309521583996816493258520043560),(2036,4612194960922965811241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c416a83650595 0xe1600388588583 0x18cc30d83f990c2 0xce42b80330176) (w 0x2054169805513c1 0x1c4e138816502c2 0x13bc09781430a5d 0xec45ce8719020a)) (q (w 0x88c03e80ef001e 0xf8420f842308d6 0xa5c14a850d00aa 0x73c1b982cb05a6) (w 0x18cc31a82710bc6 0xcc16086070c6e 0x1f605d86310c16 0xf8420f8b9d13c1))) (q (q (w 0xb2c169829700aa 0xcc319863504e2 0x2ec03e89ed0c16 0xa5e11e884c80fb) (w 0xc5c03e8349070e 0x1f626f80bb0c6e 0x137c05d8637052d 0x174c0408214852f)) (q (w 0x290c2978b7d09da 0x2e740a385e702c2 0x107c23082a315ce 0x13fc1f089970962) (w 0x18cc13880e500aa 0x213401182c1076a 0x182c019807d0c36 0x2ec31a86370c62)))) (q (q (q (w 0xd2447b838680fb 0x9c4011807d05a6 0xa5c01980bb0c16 0x216405d863310c2) (w 0x20638985f080fb 0x182c160807d10a5 0x111c212407d8176 0xa5e5ad865d0a86)) (q (w 0x38a41d683050101 0x3c0798d6505a6 0x12fc4cb86d9052e 0xcc03e83df07b2) (w 0x2ec13885e30c16 0x15fc2db86fc8067 0x152c25f83ad09da 0x38c428b854b1f9e))) (q (q (w 0x1b6401980f31aca 0x1f62f18271097e 0xa8c38884471a1d 0x2065ad81650cba) (w 0xb4c23687371fc9 0x3ec0c885170c32 0x20606d8080852f 0x20400780d900f9)) (q (w 0x178c25f86d9052e 0xcc05d863104e2 0x5841a282a280fb 0x20240c688468103) (w 0xa5e019827103a2 0x2942ac870711e1 0x1dbc2a785d50bae 0x176c05282328583))))) (q (q (q (q (w 0x1dbc1608f5d0bb2 0xc5c0f581f700f2 0x291404082a305aa 0x9c4718829702c2) (w 0x18cc31886350c36 0x3400580bb0c6e 0x178c54286e101b2 0xce46ed8a3883d7)) (q (w 0x9c416a8ba7148a 0x376c0e841f78066 0x3bc0f542338612 0xb0637c8ac483d7) (w 0xc1637e84230d39 0x186418286f71f8d 0xc4432e800f0322 0x7340b082a303f2))) (q (q (w 0x18c413885e30396 0x7e60f580330176 0x1bf42108b9d1909 0x9c436c81eb052e) (w 0xc4605d86330bc6 0xb4c1b9c1651909 0xc44184830f0546 0x1b640f580330582)) (q (w 0xa8a160c5e304e2 0x644404830914da 0x2ec0fc82c10c12 0x9c436c81eb0066) (w 0x15fc27641f98bc6 0x74434b8fbb084a 0x1bcc37a80811012 0x9c436c803303f2)))) (q (q (q (w 0x8cc14f40818bc6 0x178c36c8081148a 0x1092040c03304e2 0x130414a83471f66) (w 0x7e41b982a283f3 0xa5c0e88b130d2e 0xcc13885e31012 0x217a0fcc08103d6)) (q (w 0x22ca119c84d1412 0x16ac11988b11d0a 0x17a4169812d02d2 0xc5c32b84c1083e) (w 0x50c02d82a3060e 0x594225803700f6 0x18cc31a852f0c6e 0x197422384ef00fa))) (q (q (w 0x7ac13881e5001e 0xeb42f186310102 0x214a01bc0bb0c36 0x5846ba407b83ee) (w 0x1a741b781e48103 0x9c40c886190467 0x107c01980bb0c62 0xeb404081f9039e)) (q (w 0x217a14ac1f70bc6 0x1ec339884d042e 0x205401b82c30c32 0x3c32e8a990cae) (w 0x9c40fb81f9052a 0x2ec31886370c36 0xeb404081eb0066 0x73c11940378bc6)))))) (q (q (q (q (q (w 0x3d414b407b84e2 0x3c0c8861900f6 0x2ec318803701b6 0x20420f81eb0066) (w 0x3f9201bc5e3075a 0x5845b7407b86de 0x1092040c35f1472 0x7920e7c693153e)) (q (w 0x8c4318b3f0692 0x18cc430885910ca 0x73c339807d0176 0xdc01981910c32) (w 0x7e203ec5e304e2 0x7dc151866d067a 0x36c0b2865d173a 0x178c01b807d001e))) (q (q (w 0x7ac05d863304e2 0x36bc5898080806f 0x64430c827105aa 0x376a03ec0330bc6) (w 0x2d2419c8a39067e 0x1f479580b5001e 0xcc13882d503ee 0x152c6ec86fc80fb)) (q (w 0x27e436c85310626 0x9c442c84c7159a 0x186c2f180ef000e 0xcc05d86330c6a) (w 0x3e41fc41cf806e 0x79605d861b0c66 0xc5c431856d0601 0x7ae13885e30546)))) (q (q (q (w 0x16430c807b05a5 0x69c007805b02d2 0x51c0b28161035a 0x18c430d82710bc6) (w 0x7940f580330176 0x16626f823d039e 0x2ec03dc6371099 0x16601b885700b2)) (q (w 0x218c2b6832f1901 0x16401b88570192 0x18cc430807d10a6 0x1f5c42b40598176) (w 0x21bc0ee8870839f 0xdc07c81ce83cb 0x173c29841eb80b2 0x73c2638acd0a2e))) (q (q (w 0x18cc019803703d6 0x7de02c80bb0c6a 0x64430c8fe505a5 0x73c05f85e9001e) (w 0x18c4019803703d6 0x178c13880590176 0x5847c941f983ee 0x8ce2e8871a842f)) (q (w 0x27b4119866d1029 0x9c4304869705a6 0x168c28a85170d9e 0x1640f581cf03f2) (w 0xa5605d8033006e 0x6ac14bcb231089 0x126404f429f93be 0xa7c42642c18112))))) (q (q (q (q (w 0x97401580250582 0x8cc0b2866d0546 0x6340c889ed001e 0x1b3c14a861902d2) (w 0x73c2d185170a2a 0xcc01b807d03d6 0x186c31a86310c6e 0x178c13880590176)) (q (w 0x1f43b681f903ee 0xae05d86310c66 0x64430c873b05a5 0x2fc2d985e9001e) (w 0xcc01b81eb039e 0x7dc2f1827100b2 0x1d0c298407d8056 0x73c015807d0a2a))) (q (q (w 0xcc01b805903d6 0xae05d86350c66 0xce36c873905a5 0x74201bcfbb0bd5) (w 0x1c847b5815711ca 0x331464140598c6e 0x2ee7dd807d9502 0x31e443c88ef117d)) (q (w 0x1540c8893c83d7 0x7dc03e82f083ef 0x1214585407d8056 0x219c44288430c5a) (w 0x4f20fbc8891106 0x218c41f81f98652 0x7dc42d884d10a6 0x1d2439f81e9013e)))) (q (q (q (w 0xac2f182f10c66 0x11142218439072a 0x10940c8807d127a 0x14402a804b07ae) (w 0x10fc051407d801e 0x1bec12681410136 0xb4c168827705ba 0x10940c8807d06ce)) (q (w 0x14402a804b07ae 0x3eec02c4051801e 0x17b40ab8e9c80fb 0x164019844304ee) (w 0x132c70086370bc6 0xf7c02a805100fa 0x14600784250322 0x1662608ceb09d5))) (q (q (w 0x1f622584451905 0x215442f89df1419 0x7a45ba809e83d3 0x266456941e9909a) (w 0xb4c73d82d083ef 0x116c29a898a8467 0x1ca439382030d4a 0x1b8c6288435070e)) (q (w 0x33f2126c3291346 0xe9c7e442958476 0x804216896a853f 0x2ecc1c783890e16) (w 0x1b0c4d842c1994e 0x1e9421a872e8603 0x14d437189a30e0a 0x241422d86e30e0e))))))) (q (q (q (q (q (q (w 0x1b240f34307967e 0xacc57d82b48613 0x1afc66d873c861f 0x11fc49a43118dc2) (w 0xa2c1cc82528673 0x2b543df80b30efe 0x76c38242538d02 0x20a19ec32d070e)) (q (w 0x94c27a826b0bf6 0x24145b080af0b2a 0x94a041cef1077a 0x1c8c51088fb0972) (w 0xef4778808306aa 0x1fc4130865e8107 0xa2c2168d98815f 0x12e405742538166))) (q (q (w 0x1f046f7882309f6 0x83457140af8f7e 0x27ca1b9c905068f 0x3ea443a439986a2) (w 0x10e631b8c5487f3 0x3b521f2c05507c9 0x36c4c644458b4e 0x137e2628e168897)) (q (w 0x3d52276c1431b15 0xd8c040450d8a3e 0xd8e2dc8bd88103 0x2b722acc3d91d79) (w 0x178c696457f8c4a 0x17463108dec8b9f 0x28522e9c62d0bf1 0x18b411f45d58332)))) (q (q (q (w 0x230431188ea847f 0x289c3b28faa8baf 0x226a19fcda5067e 0x3a2ecc8930c46) (w 0xcfc0dc4237846e 0x56c6d2829d12c6 0x1c30d823704ea 0x1cc637423785c2)) (q (w 0x7744314237846e 0x8dc1228aaf067f 0x179e7548006846f 0x15742f04237846e) (w 0x133e1948395099e 0xcfc1228f4110a5 0x3c4211bc23704fe 0xe541f7455d84f2))) (q (q (w 0x12cc7d5884f1006 0x8dc2f3833f000e 0x3947d886ca846f 0x1b8c59f8a610692) (w 0xfac6b643ef8966 0x2604530839501ca 0xed40c480070c36 0x3b7c72145e79aba)) (q (w 0x165c6f486e307de 0x3f422f4c4b309f6 0x195c3e345f98ada 0x151e1d285468bf7) (w 0x3c9473c8c3f17fd 0x106625984190aae 0x1af430982110bc9 0x3b7c78f8fd08c0f))))) (q (q (q (q (w 0x17ca304c6e30ada 0x182e0ad8d45149a 0xc5c30cc6571d09 0x2b8a305c7b90c16) (w 0x35143ce45f78bee 0x1d34432465d8192 0x182237dc2370deb 0x1a8437d86098832)) (q (w 0xcfc25983e9046e 0x281c1088612846f 0x3544b242118d9a 0x230431488f08df7) (w 0x3edc15c88028e23 0x1a4436d81eb1c5a 0x12cc0f5c7110ada 0x1c11b874d03ba))) (q (q (w 0x1c4e72186ca8e23 0x12cc00381dd03d5 0x200c0ad86ee83d7 0x19cc1f746ef8bc6) (w 0xfbe6ae8e01076a 0x107465e8d611301 0x3c7c2ca83ef1126 0x186c259891b1dbe)) (q (w 0x9a436386c3000e 0x179e32e85e68e33 0xe40ee8719113e 0x17a42f3465d8316) (w 0x357470083b50ce6 0x1fc22f3c5f503ba 0x387c48d85e98b2a 0x1b8c76f86cb100a)))) (q (q (q (w 0x19742f38893113e 0x186c25981dd10ca 0x62c2fa81eb000e 0x246c78f85e88bcf) (w 0x1b8c76f86cb100a 0x17d4003861b0966 0x2bfc08d89808bd3 0x387c13287b502da)) (q (w 0xe5c04b411b8966 0x1fec65886e9083a 0xe42598e1f0236 0x77411b88c10332) (w 0x9940c585f50bd2 0x23e411b87110bce 0x34c4c040978e22 0x21fc1368781197a))) (q (q (w 0x1c4c20e880507de 0x246c70f85950fe2 0x223444186e31dbe 0x62c3778097111e) (w 0x186c25981dd099a 0x17d411b8711000e 0x215204bc0390012 0x213411b80070c5e)) (q (w 0xac4414097812e 0xac433411b9126 0x46e08d862f10d2 0x1c1c3b981e31439) (w 0x15b406980cd0516 0x2c465e416d8dc6 0xfb42ab8a610e26 0x3b7c259898109a6)))))) (q (q (q (q (q (w 0x270442843ed800e 0x8dc003861b09e2 0x46a1f7c5e3012e 0x8dc37183ef155a) (w 0x2704450411b800e 0x18bc0f3811b10fa 0x1c30d84b309e2 0x178c04b8711046e)) (q (w 0x46e30488c2812f 0x7ac35084b3012e 0xfb204bc2370e22 0xfb62598f1f0dc6) (w 0xfb21f7c71110c9 0x17d4350816d82da 0x7ac04b86e31dbe 0x12cc08d83ef046e))) (q (q (w 0x8dc38881eb0d42 0x5b204bc1dd10c6 0x12cc3718edf03ce 0x25c40381dd0bae) (w 0x7ac35080070c46 0x206208dc2370e22 0x46c2ec860b1c5a 0x175c259861b095e)) (q (w 0x1c4411b880703ba 0x17e208dc097000e 0x3b7c78f811b0832 0x25c40385d70dc6) (w 0x8dc38881eb0d42 0x25e00381dd0966 0xccc74281e1136d 0x1074371856a8237)))) (q (q (q (w 0x92c6f38f7a82db 0xb9422e41e78a1a 0x1b9429a870683d7 0xfbe23e8ecc87db) (w 0x1176005800d00f1 0x1e22286cbaf034d 0x2b5410686a308a6 0x15ae4828ae30b8a)) (q (w 0x18d42ecc3ab0bdd 0xbdc17a82b28bcf 0x178c31a894685ef 0x17e618e8be88bd3) (w 0x181a304c5a519c1 0x18440b2815b07fe 0x18c43e38c7f0bc6 0x181e1728d1287ff))) (q (q (w 0x182e0ee80231191 0x3c7232ecca91269 0x44c4d1471188aa 0x2b8a390c1110e33) (w 0x742397c45308a2 0x9be36a827704de 0x1ce6102820d0c09 0x3f8a39dc4471905)) (q (w 0x1c9a3b3c62102e6 0xf846ca43018602 0x2c21084ca8edb 0x192c3698d351b52) (w 0x18940b989108f07 0x13042b98a828f3b 0x62468085868f4b 0x340455e8e368b0f))))) (q (q (q (q (w 0x20c44b18e8108d2 0x1b5413b89171b62 0x9de0c4874b05be 0x30a420f80091451) (w 0x1e023dac5e31b2a 0xac42747d78296 0x202616c86de900f 0x20664db883912c9)) (q (w 0x20c66d58dc91d3d 0x39b22f2c6310bc9 0x210e1de859118ea 0x134c25a84b71979) (w 0x9c4167484589ae 0x219e2b088ce908f 0x10746ab87951a85 0x1e5636484b5096e))) (q (q (w 0x14fc2e481091345 0xdca084c5910aa6 0xbec358453f8b22 0x5bc30042fb8b8a) (w 0x273469a48698cf2 0x4ec4ee486f8da6 0x1cd42848d5c90eb 0x21e623a85ca8e6b)) (q (w 0x21ee34d8a070e79 0x208c20e865f1cf1 0x21fe6ad8e8490fb 0x100c03b80291c35) (w 0x6e45e0825103de 0x18dc02a8f2302ae 0x140a03bc1891aba 0x1cf2201c1d1140e)))) (q (q (q (w 0x1dba281c5170c1e 0x164460446378de2 0x3e42db8ba89107 0x2226227841c910b) (w 0xcbc160c2c10b99 0x80c302488d8ace 0x223e39c838d03fe 0x158c2e2842d0e05)) (q (w 0x22fe2618daa9163 0x21f2460c5310a29 0x162458248c98f82 0xad460e860291cb) (w 0x23ae36484b10d8a 0xe7a477c34f0ef9 0xc0a47ccca9003e 0xc0e375835504d6))) (q (q (w 0x23a2375c65b0469 0x163c2e2491b8b1a 0x4ec446493988f6 0x39bc60282b6911b) (w 0x251e1a881730c4a 0x11fc32c8d8d0e09 0x1ac40ed87c292c7 0xcbc50947c38d56)) (q (w 0x262e13587129303 0x355a4c6c46b1d2d 0x2434392833108a6 0x1b0425a8429145e) (w 0x171406a89cf09ae 0x5ac28644538ac2 0x1a242f185e48a1b 0x266651c884e8bcb)))))))) (q (q (q (q (q (q (q (w 0x286a1a0c341109d 0x5cc18049ab885e 0x8c431430186a2 0x178c3188c769383) (w 0xc26184863e939b 0x27765838d470549 0xb2c69e807714c9 0x20cc42740778312)) (q (w 0x277e1368d4c9067 0x135a4f9c76110bd 0x1d1c43249f98a72 0x284e3ad88629413) (w 0x83a50ac1471c75 0x81c34081771b7a 0x27f41074a1b86ae 0x28761908b92841f))) (q (q (w 0x1c2c513c4311879 0x1b0406b84d11af2 0x9942af8ef913a6 0x1e1e3c3873c9473) (w 0x28dc26b80211879 0x8146a94a4392ca 0x29361328921056a 0x17321e8c3d10815)) (q (w 0x3dcc2474a6188a2 0x29b628d8f9c94cb 0x103216ac2d5109d 0x103202bc0570092) (w 0xcd47424a9980aa 0x215c11b8858953f 0x2ab63b2885e846f 0x2b16024804705a1)))) (q (q (q (w 0x263a56ccd310849 0x2d94427498f85b6 0x3a140f0828895cf 0x2d9442c4afb8666) (w 0x15aa591c5911617 0xc8c084828b1162 0x159c37189a3066e 0x213c5918b0b0213)) (q (w 0x153c6d5456b90c6 0x2ab42b5885a9617 0x2c8e3a788648ad7 0x217c3ad885f0ad6) (w 0x2c96012800e8ad7 0x234a305c60b11a9 0x158c7464b3b967a 0x2d9652f8904967b))) (q (q (w 0x2dbe3b0874b0d39 0x2a042f683ad0ce1 0x2dd60b386330bc6 0x144e1ef8e4b0a25) (w 0x213a5beca690849 0x10243774b919c5a 0x102631985e31006 0x2afa5c9c5670e15)) (q (w 0x316a55fc6330bc6 0x9bc2c34b9d8a46 0x18cc5fb82df0d6e 0x3f0c648426f8bc6) (w 0x220c43245878322 0x39f2441cba10d6f 0x51c015884f0ace 0x218c35a85e30bda))))) (q (q (q (q (w 0x2e9e31985e318fa 0x1cea5d4cf4510e1 0x178c663895d0762 0x2a14007873b8c66) (w 0xeac71f4baf8bc6 0x28f25dfc5e307a6 0x3d5c42a44cf899e 0x58c2014bc1847a)) (q (w 0xeac2f38bbf0f06 0x3dac6fa802b0bc6 0x3dec3c141638c66 0x9e470a8dd50992) (w 0x2ebc5e08163001e 0x1cb4399802b0ce6 0x1dac7cb85e318fa 0x2e9c42f837b0b76))) (q (q (w 0x58e6fa8633109a 0x21340b18eb11781 0x31f43398df510be 0x58e5d386330bc6) (w 0x2ea045c08b03f5 0x2a1418286f71f2e 0x2dd40e681cb0bc6 0x1b7449e40bb8056)) (q (w 0x324402a8ad303f7 0x72c05d800f0322 0xac045852d16ea 0x18cc2f18c7d0b76) (w 0x32aa3c1c163174e 0x96a5dfc6f70992 0xdbc20181670182 0xe946418a810cde)))) (q (q (q (w 0x3e5c7b58bbf084a 0x9e401586330bc6 0x96e3388d588183 0xdec2dd8ba70ed5) (w 0x1e0c758800f0182 0x145a3c1c6330bc6 0x1a740198737017a 0x2d4436c8a29083e)) (q (w 0x2b3c0078279098e 0x1e0c291851d07ba 0x2e9c31985e318fa 0x1b74166403382c6) (w 0xdbc36b8505017b 0x18cc2f18f6b0806 0x8841da81e88e6f 0x31f439b869d1b2a))) (q (q (w 0x269c03e816306f6 0x178c31985bb083e 0x9c641866f174e 0xcc1d78a8102ba) (w 0x20fc19489ba8f07 0x2a040ae806710c6 0xcc1d7802b109e 0x21dc0fc88489377)) (q (w 0x2a040ae89bb11e2 0x2e9c1d7802b109e 0x48405e41f98066 0x1b5c0fc80a5013e) (w 0x634201836f164e 0x1e0c1f086151b2a 0x2a04337815d004e 0x1f41d789a71906)))))) (q (q (q (q (q (w 0x16ec31985e3083e 0x240b18ba706f6 0x131428140bd8066 0x1bdc090852d03f6) (w 0x1a741bb85b1014a 0x16ec23789a7084a 0x48631985e318fa 0x27a0fcc4650951)) (q (w 0x178c63e81f90242 0x213204fc5bb0c66 0x31f4339885f1782 0x27a453880291662) (w 0x2e9c31985e3017a 0xce01980090016 0x215a05ecf6b0805 0xcc29488631722))) (q (q (w 0x3322019c02b02c6 0x179c01381cf0a46 0x178c01986330756 0x3c5ce81ce8243) (w 0x18cc75880330242 0x1cd455e41218bc6 0x6246fa8d5d0116 0x22e31985e305be)) (q (w 0x3cc20b1cc611579 0x7ee3868cab0a0a 0xf7453885ed1496 0x2c2dd8aef0a5a) (w 0xcc045802b1e92 0x7ea254c5e30c66 0x3f542548c830cda 0x18546ca841f08da)))) (q (q (q (w 0x16ec577852d02c6 0xcc31985e318fa 0x9f435741fb8116 0x2c9c033c09f00ce) (w 0x2a0432b81f3004e 0xdec63e86731906 0xcc045802b1e92 0x19a04fc5e30c66)) (q (w 0x17b4525865704ba 0x27c5388029005e 0x11b428b8f49098e 0x634161841f1d96) (w 0x31f433986151b2a 0xac045803306f6 0x18cc2f183dd03f6 0xaf436e8d2e805f))) (q (q (w 0x35643358425017e 0xbc1ec8ad30396 0xcc31985e318fa 0xbe0fd802b0116) (w 0x19e0f28f45116d 0x22c033873f005d 0xac019803d0242 0x19e1618eca805f)) (q (w 0xbe428802f10bd 0x27e0458ba9116d 0x4862948df51171 0x1c545428cc7001d) (w 0x1a740e58d590e1a 0x14741ee84bf0ab2 0x18cc01581210116 0x27c46b41e58bc6))))) (q (q (q (q (w 0x27e0158033007a 0x48404f873f03c9 0x178c63e802b005e 0x1d4c42880330c66) (w 0x32aa017c8510066 0xf745388279098e 0x37d2019c6330bc6 0xbc429409f84de)) (q (w 0x3a090c761005f 0x107c648895d0176 0x18cc2f18b6f15a6 0xf8205dc74b0eae) (w 0x1a5c10f8ac30b0e 0x147452b80bb031a 0x1da05dc2dd15de 0x79616e863304ee))) (q (q (w 0x1b647d18c530535 0x108c12d81cd060a 0xac5898b6f083e 0x31f40f280bb0e96) (w 0x18cc16e87570bc6 0x179c1da8e5283e7 0x216400781010756 0xac2f18eb110ca)) (q (w 0x243b641018c66 0x27a40fa8167083e 0x18cc2f18c831502 0x16ec080852c83f7) (w 0x79405d874b15de 0xb743ab85e318fa 0x4060f982790c66 0x18546ca846d1fa9)))) (q (q (q (w 0x7cc42b810102c6 0x2bbc3a581e50176 0x31f4090802f05ba 0xbe42886330bc6) (w 0x24bc080ce2d118d 0x1d8c015884f06f6 0x73437e8a848243 0xf8412d800f0846)) (q (w 0x18441d683b10322 0x295c05d81fb0c26 0xac31985e30242 0xb743a587570ec2) (w 0x2ec55981008177 0x213c1bd892f0c66 0x2ee16e87630056 0x2194080c32f1d09))) (q (q (w 0x320c32b886310a6 0x142c16941218176 0xdbc55581638dae 0x48438e8f6b0806) (w 0x7d431985e31ae2 0x1452090cc831502 0x1cdc57787330586 0x178c31986110c2a)) (q (w 0x7ce290885a83cb 0x36540f9806715dd 0x48430a861103ca 0x178c6418a8103ea) (w 0x72c12d40678c66 0x2fc698876a8243 0x87e1d7842483cb 0x35640e68d710df9))))))) (q (q (q (q (q (q (w 0xecc26384430db2 0x7947dd821f001e 0x2ec1ee8aef0576 0x2f2c07c80670056) (w 0x18441ec8c4f0c26 0x7960f985e30c66 0x72c5ac872d15a5 0x178c2f68d590066)) (q (w 0x1092019c02b0c66 0x3b2c01984431a5e 0x19c07c81e503e6 0x4ca019c851005e) (w 0x11bc5d786d9018a 0x324415d82bf08da 0x2b4c2e7869d060a 0x96c033c1cb039a))) (q (q (w 0x18cc57785e30eaa 0xf43b540c58056 0x110c06241e591a6 0x3140338d58818b) (w 0x2bbc2f181e50eaa 0x19e01580bb0c66 0x19c062c74910b5 0x2b4c3aa812080cf)) (q (w 0xeac00780c103ca 0x11a402a83e1074a 0x178c03382c31586 0x2bbc31980bb0056) (w 0x105405e81fa80cf 0x1cec210843d0996 0x2c31985e313d2 0x320c0fa8167004e)))) (q (q (q (w 0x234a05eca810056 0x31a060c03d0eaa 0x1324655854b01c2 0xeac1e7800f084a) (w 0x28a2063c3a7074a 0x1b645d784cb0016 0x108c12d81cd0dfa 0xaec06383e1083e)) (q (w 0x184462781910586 0x30405e80670c26 0xac31985e315de 0xb142ed813080cf) (w 0x1bf436c80bd858e 0x96c00581cd0996 0x108c23584670766 0x14ac73181fb083e))) (q (q (w 0x644308802b0a4e 0x1dac2f186330c26 0x32aa05dc0bb00ce 0x2c18284cb017a) (w 0x11bc12d8a29039a 0x63420f842308da 0x18cc2f186151b2a 0x2e29585270056)) (q (w 0x72c6ac844304b5 0x14ac0fd800b15a6 0x216c01586330bc6 0x27fa005c0670176) (w 0x3140054067865e 0x2e428802f0066 0xcc005803d10b1 0x216a005c8510056))))) (q (q (q (q (w 0xbc005802b8ebe 0x1dc758855c8017 0xb7c700809f0116 0x178c31988510016) (w 0xbe606879a8017 0x214a019c43f03f1 0xcb43e0407785ba 0x27e581800e8117)) (q (w 0x200c68d80290d75 0x2ee31985e30dde 0x2f613a80d90545 0x195c060c3351725) (w 0x12fc28e84e6818b 0x178c4f58408818f 0x1d1c42f40e18c82 0x158c32c870a8243))) (q (q (w 0x37ea0e6c329031b 0x162c0e687f10276 0x101a0e6c3290b1e 0xd2c112823900ea) (w 0xe241c78855069e 0xa0c00e814713ae 0x20fc09d8265050a 0x48432081cd137a)) (q (w 0x21943a588530652 0x34a20e6c71d0016 0xc5c2b3870b0cae 0x1a5440184e51096) (w 0xb943038641192e 0x73642b81cd109e 0x21940058ced10a5 0x7ce55f886483cb)))) (q (q (q (w 0x7920fcc15b13b9 0x1c5c68741e5839a 0x7e41d685ed0d6a 0x178c64b880302b6) (w 0x344c293885b0c82 0x7340f941f990ae 0x216c3208ab310b2 0x218c42b8d130a4e)) (q (w 0x2acc42c81f9007a 0x302a0e6c8570c82 0x7ee43281f98dc6 0x1b6c4a4821f8e8e) (w 0x1d4c431425b8332 0x2a12dc25b04bb 0x1cfc43283271432 0x16dc5cb426f909e))) (q (q (w 0x2e843b5843904ef 0x9bc2dd885710b2 0x2524172825b05ce 0x218c0f281990db6) (w 0x1b6c4a482e704de 0x268a0f2c2e50332 0xca41a88a2f13b2 0x3bb2137c84f04b7)) (q (w 0x9bc432427d99ae 0x216c3aa874910c6 0x1b6c4a482e503ca 0x7360e681990016) (w 0x218c42c874b03e5 0x1d8c42d41e58eae 0x217a0f2c1e503e7 0xa6e42d826f8ebe)))))) (q (q (q (q (q (w 0x7340058a89109d 0x181c17280e08577 0x73426682bb01c3 0xa6e14d86a10dfe) (w 0x133414d81cf10c5 0x133c4e9429b839a 0x2f1215dc55f0652 0x38442742bd8082)) (q (w 0x219409086a10686 0x12cc2af832f1346 0x214c0e7885910c6 0x73426681e50536) (w 0x13340f580ba81c3 0xac205dc0e1039a 0x48613282b3057a 0x18340728169183d))) (q (q (w 0x91465f41e59a16 0x2ec42781cd04ca 0x252457740bb8016 0x7ae05d81990db6) (w 0x88439881410261 0x3f9428485070c1e 0x107c6ca8b6f1aa2 0x325c4f5874b1452)) (q (w 0x133432085e31c4a 0x216c0cc86db1292 0x214c3ab81cd0ec6 0x3840f585230176) (w 0x2ee05d88530ec2 0x218c3a4839910c9 0x1d7c42f823d0eaa 0x2ec42688530016)))) (q (q (q (w 0x1a1a070c1f310b6 0xada0e6c351069e 0x3bd20f5c2b313be 0xa6e194824584ca) (w 0x219215ecabf01c1 0x214c15e82bf8e96 0xaf6429875710c6 0x2dbc39d81cb16e9)) (q (w 0x1b6c2c18c071bee 0x38464b85bb0176 0xb0e6e882bd10a6 0xb0c1718ab30b05) (w 0x214c07085bb1ba2 0xb0e31982bd10b2 0x178c3da8fa115a5 0x214a162c85f0ce6))) (q (q (w 0x1d5c16242c78e96 0xfa4429800b054e 0x2ec426862d090a 0xb1c0708c970c66) (w 0x2e400742c590be 0x331c28985591f76 0x37dc25f80c71822 0x2ec00582a70db6)) (q (w 0x32ba05cc6330bc6 0x4c464183911cbe 0x3f9411081330cae 0x2b4c28485070d56) (w 0x2bbc3da83d907be 0xb1417187570e96 0x325c33982c30172 0x217c242862d0c66))))) (q (q (q (q (w 0x2134070800b054e 0x21641f488530176 0x38b443140b9857a 0x214c3b080b88267) (w 0xaf420988588173 0x2e442a80bb054e 0x121443a40b98016 0x21344d980e0857b)) (q (w 0x7ea161c0bb0172 0x38405c85e30c72 0xa6a0fdc2c310be 0x2c0c58d429b86a2) (w 0xb1639f88628587 0x16c0f442e783f6 0x8841da862d035a 0x365442a89a7028e))) (q (q (w 0x136c29e807d0d3a 0x178c1bd85bb083e 0x8f40708c970c66 0x7ec431875310be) (w 0x1f605d884d0172 0x1304655828f0e35 0xeca0d6c6f30aee 0x2c15381cf0826)) (q (w 0x7a60fd88630176 0xd40f483a71781 0x19cc05d884d0172 0x73a01ac0e1192e) (w 0x3d6c42a8413137e 0x18cc2f182a7006a 0x7ec431875310be 0x2c05d80b9109a)))) (q (q (q (w 0x1f40708c970ce6 0x73c2608830806b 0x3d6c42a8413031e 0xa9c211869d1b2a) (w 0x1d4c42f86330bc6 0x2c05d80b9109a 0x2a040708c970ce6 0xd4641866d0e2a)) (q (w 0x2f020c7c1fb10c6 0x3fc6148049081e 0x109434b846908ca 0x217c03e8035031e) (w 0x18cc64b86730ea6 0xa9c42688630bc6 0xb9c0fd80bb01c2 0x73a005c0b90016))) (q (q (w 0x2c0c20840358a46 0x1ba449a407d87ae 0x22940ee88a68173 0x3862c58ea08177) (w 0xacc0f5865b05f9 0x7a633d88e8831f 0x1c120f5c3971aad 0x213a0fdc3330e12)) (q (w 0x33a442e422185ca 0xb967968988851f 0x14ac55a8ce91f09 0x218c005885d10aa) (w 0xb9e3b188530eaa 0x1d54182c9b510c5 0x2194173826e8687 0x3c4288426f8e92))))))))) (q (q (q (q (q (q (q (q (w 0x359c20a42e7898e 0x28aa1ccc3a70f4a 0x3ae24f83a501d6 0x213a1d6c34b11dd) (w 0x1b6c4a442e385c6 0x2e6435843af86f6 0x101e32c8bd087af 0x2112204cf471fc1)) (q (w 0xec4554441398d2 0x32c6be8e088873 0x35e43838a2f0d82 0x10fe2b38265066a) (w 0x213a233cbad1dd5 0x1e94212446b9692 0x213a249c49d0926 0x355c7a944a992a2))) (q (q (w 0x164c2e244c9920a 0x359c2ee44cb8e5e 0x5b2267c7a50a4a 0x3304768859706ae) (w 0x1b8c6f48ae3167e 0x141e07885148a0b 0x1e60518c4700f1 0x94c77c8beb0515)) (q (w 0x164c2c686e30abe 0x142e43f8ed88a13 0x144e3318fbb0f8d 0x213a295c32913a5) (w 0x16b4625452d9492 0x9d4427454b8846 0x8044bc814c84eb 0x7ea0a6c389071e)))) (q (q (q (w 0x84c04d42018d92 0x28fc427455d825e 0xf5e33e83d68b07 0x1bb22c3c1e1163d) (w 0x356c1c78c5103aa 0x11fc1fe45b1864a 0x2c427f45cf9356 0x1de439c85710e26)) (q (w 0x174c76883f107e6 0x18bc33e809907ae 0x18402f82610dc6 0xa2c2b7816c8ae3) (w 0x15c6130857111d2 0x1eec3bf80b11cb1 0x13f41f886eb0f7e 0x165427d8d6906e6))) (q (q (w 0x17c37185710972 0x57c427437380c2 0x54e0a9884e82bf 0x213a14ec29d109d) (w 0x240c42742a18542 0xb6616c884e8ae3 0x213a151c2a3109d 0x9fc06e42a5854a)) (q (w 0x36606c884e81bb 0x213a06dc0db109d 0xb8442742998532 0x5660ac884e85c3) (w 0x213a16bc2d7109d 0x9cc427427184e2 0x56e0ad884e84e7 0x213a0b0c161109d))))) (q (q (q (q (w 0x9fc178416582ca 0xbb613f82ec85e3 0x213a0b3c27f02cd 0x288c4274345868a) (w 0x9ee13d884e8bb7 0x213a061c27f0185 0x291442745e794e6 0x184654b884e8c0f)) (q (w 0x213a316c9ed109d 0x2c1c4274633962a 0x1906584884e8c73 0x213a337cb85109d) (w 0x2cd4427469d924e 0x1aee61b884e8d5f 0x213a36ec27f1a69 0x351442746ed984a))) (q (q (w 0x1bf66a0884e8ddf 0x213a384c997109d 0x2894427470d9076 0x1cb675f884e8e2b) (w 0x213a17cc2f9109d 0x1e6442744ad895a 0x1cce3dc884e8e63 0x213a39acd91109d)) (q (w 0x9fc01e47379c66 0xefe13f83be807b 0x2bca225c44b109d 0x3d74427473b84fe) (w 0x1e0e7af884e8edb 0x213a3cccc2d109d 0x20ac42747b592de 0x206040884e8f73)))) (q (q (q (w 0x162401c811109d 0x9fc675405984fe 0x20ae644884e9023 0x213a10bc217109d) (w 0x211c42743ff87fe 0x211e60c884e9077 0x213a424c27f10dd 0x20f4427484b9b1e)) (q (w 0x2026404884e907b 0x398205ec0bd109d 0x2734427427f84fe 0x6b60d6884e90df) (w 0x24d2427c9d5109d 0x1b8c393890508b6 0x21fe7868b4290ef 0x18a435086db0ba9))) (q (q (w 0x6ac57483fa9173 0x23c60a4828891df 0x3adc17a8b991d81 0x2cfc7428e1d0d5a) (w 0x240e3718ed115c6 0x1b6231bc6370e79 0xa4237cc6f904e6 0x2672148c519097e)) (q (w 0x12c38488030da6 0x249e3cc840b082a 0x1cf2045c31d0115 0x1a4c32188271602) (w 0x1b4c36785151976 0x1dfa287c3d30a1e 0x8a2413c39d0a92 0x3b62114c65b1cee)))))) (q (q (q (q (q (w 0x4ec3f88d251e2a 0x130c4088b24925f 0xe665418399191a 0x24924a8c33513a5) (w 0x15e42b984251f02 0x378c592495d9936 0x12fc1d3899d081a 0x10946b38c230b46)) (q (w 0x326c2bc85730a3e 0x1b8c4c9457992ba 0x24142ad8b9a92bb 0x268a4b7c9a3167e) (w 0x25be197896f0ade 0x20366a5880d0a01 0x3a124c4cd57167d 0x52419981a703b6))) (q (q (w 0x1e4e1a987929327 0x34ec6678d311f75 0x365a4cbc4bf0a32 0x2d7c52149a78d32) (w 0x5247c449b3946e 0x199432385ea936b 0x10c43ca43a5874a 0x197a332c4d309ae)) (q (w 0x56c2f949bb886a 0x39472749bd8c9e 0x26dc1d6880a939b 0x33ea405c0d70242) (w 0x19642c685931aae 0x27565c48b050cb6 0x277624286751a29 0x276a4efc1391525)))) (q (q (q (w 0x332a104c209041a 0x27ae3838d790dce 0x18ac11582090d61 0x288e40a82d093db) (w 0xadc021826d01d9 0x5cc3128bab1362 0xd443dd87890f22 0x7144dd8eba8f13)) (q (w 0x289619388a69377 0x20724a8c56712a1 0x5240a586c710d2 0x76240ec289050a) (w 0x125c5bd41d98456 0x28a60648950892f 0x216c51fcc8f0b99 0x11cc25184a71487))) (q (q (w 0x153c32383a70816 0x26744b68caa8947 0x151c2c284c10a86 0x8c60383e71ec2) (w 0x150e2dd84a309e2 0x341c1d38cf316f9 0x364c514886312db 0x2cea2a1c54310b2)) (q (w 0x150c42d4a458af6 0x94424899c9493 0x214a424c3a700e6 0x218c064876513de) (w 0x20bc424800f19fe 0x191c1d38a451492 0x15e442d48498a86 0x17ca2a1c5431092))))) (q (q (q (q (w 0x9401884150d72 0x1ae66c98647074e 0x364c35c873b0a21 0x3ac0b346b9897e) (w 0x191c3a386df05fe 0x105401388611456 0x15042c28fbd1456 0x15e41e9896d0d72)) (q (w 0x150c2518647074e 0xbfe2a1886081d7 0xf9c3af8753180d 0x128c07582ff0016) (w 0xe94417858481d7 0x210413f86d300da 0x244088059133a 0x16632383a701d6))) (q (q (w 0x1b4c2618cc701b9 0xe9c02c84e709de 0x12542fe40598c8e 0x130c21286dd001e) (w 0xf4206ec647074e 0x3a075c425092a 0x9fe1d380590f32 0x3ae075849f023d)) (q (w 0xbfe39b86d30d39 0xbfc1d380eb04fd 0x290a075c64700b2 0x129c2a787a508e6) (w 0x191c17f800f023e 0xe9c02c84e70f32 0x218a02cc0eb0982 0x11cc2538a3f0ace)))) (q (q (q (w 0x47e011885881d7 0x3ae02c851b01d6 0x9fe29d80c91615 0xbfe1d3832913de) (w 0x216a13fc27f0511 0x3ae02c852501d6 0x296a13fc32904fd 0x11c16943d18d6a)) (q (w 0x10921f3c40f0092 0x1543874495874a 0x199c0b085f2893f 0x164292885a8947) (w 0x198c4318fa509cf 0x23643ad8a248a87 0x22c426445fd9382 0x21742c884b91d4a))) (q (q (w 0x1b8c08d86cb10b2 0x26f413282830bfa 0x1f1c27380590a36 0x17cc0a385eb0bbe) (w 0x132632383a70a86 0x8c2c8810910c5 0x6a466986028bfb 0x2354312869d82e6)) (q (w 0x51c26485fd10e2 0x17ac3e385f30bbe 0x146c32383a70a86 0x132627380eb00b2) (w 0x213442e8fa70d39 0x150e0758647074e 0x158c2a98dbb1d81 0x14343818705034e))))))) (q (q (q (q (q (q (w 0x3e9c431817311fa 0x17ac32b884d10ba 0x1b1c35f86c50bbe 0x139c32383a70a86) (w 0x3cd43db45438046 0x1a143a7882510a6 0x16c0d58dbd03aa 0x18041da83c3081e)) (q (w 0x3e9c431817316f2 0x1a84426886510ba 0x26fc2f985df0cae 0x191c1d38543028e) (w 0x150e01184c901d6 0x1b842a084ad0db1 0x1c0c42984251a2e 0x8642a7874f05fa))) (q (q (w 0x179471e87b31062 0x195c65d897d1e9e 0xa7c431814710ca 0x178c7b085470f8e) (w 0x132432383a70a86 0x216214fc023054e 0xa7c256c0590a36 0x1a3c2dc8bf8853f)) (q (w 0xa7c1f583708a83 0x10922a0c541074e 0x28ac2f9854107a2 0xfac1b886cd0c8e) (w 0x218a1e8c3a7053e 0x56c0cc83eb887e 0x8c14f84e707a2 0x132443243d1895a)))) (q (q (q (w 0x130406e43d187a2 0x26fc1f5815a81bb 0x664256802307a2 0xa7e2738647053e) (w 0x9fc194814718bd 0x13642a78647074e 0x146c42c802310c6 0x2c8c429427f80b2)) (q (w 0x195c13f88630516 0x191c1d38f950be6 0xcd429d427f8a9e 0x9fc0a3854f10c6) (w 0x47e02c851b023e 0x3eb213fc29f10a1 0x5a430081a70ce6 0x189464388150466))) (q (q (w 0x51c0b288710bbe 0x3e54011860b0bd6 0x15ac37787690cc6 0x146c350827f100e) (w 0x138c07585250a52 0x191c08f84a300b2 0x1a2c3854233874e 0x162c50f43d18a9e)) (q (w 0x17246538451085a 0x214c2a7813b0b9a 0x216443186a107a2 0x47c350856b0a36) (w 0x164119874109ce 0x218a08fc29f10a2 0x1d0406484e712a2 0xa7e24f83e68467))))) (q (q (q (q (w 0xed41e8ca7b050d 0x6c451143e790b2 0x2d41f3840f0366 0x16428d80c901d6) (w 0x139c1198865028e 0xe9c2f5866702ce 0x191c13f89bf0062 0x191c4df8031001e)) (q (w 0xbfc4c788a6816b 0x103c1da83d111b2 0x59c05a818700da 0xc443286630cce) (w 0xe9c4df85eb028e 0x9fc27380eb0c8e 0x146c11984dd0192 0x6bc0b340b580b2))) (q (q (w 0x19cc1a480e51c0a 0x16443928729123e 0x191c14386c3095a 0x2d4064827f01d6) (w 0x8cc4328031028e 0x28a4431403189ce 0x139c1d380311f2a 0x3c40a829e8063)) (q (w 0x2cf41be87c0816b 0x154c2b18333083a 0x3aec1458e850c4a 0x272446c88d510e2) (w 0x31642348e2f10ca 0x24013840f076a 0x198c333844d1972 0x1ecc06e815d0cae)))) (q (q (q (w 0x17ac1d286cf0962 0xc46f88dab137e 0x16428d8647074e 0x9fc08f84e701d6) (w 0x1cdc26180b48063 0x47c0758df11b56 0x9c41d386470946 0x1c2205ac27f0062)) (q (w 0x128c0758815053e 0x2d413883a70c8e 0x24c2018c27f0062 0x16401884cd07d2) (w 0x2d6035849680b3 0xb4206ec31713fd 0x19ba075c08105aa 0x364007411f959e))) (q (q (w 0x2b820d7cd930dda 0x6c638587070d46 0x19dc1e18ab909f5 0x164408442338b1e) (w 0x9fe01884ae8213 0x1e0214fc50b0711 0xd1c5a942ff807e 0x208450f877d181a)) (q (w 0x1c0432f8fd9103e 0x1144604434783c6 0x1c1c37285cd111a 0x2b3a1d2c56706fb) (w 0x2d843c543d196b6 0xa0c0f086ac87cf 0x382a1f5c3250472 0xc647a14045808a)))))) (q (q (q (q (q (w 0x1ab40f18386881f 0xbd41a342398472 0x3be42af828b1162 0x26e21a3c6e3120a) (w 0x2fa45f844978ada 0x12146eb44ad92d6 0x130e0ea89b6895f 0x29aa264c45110f9)) (q (w 0x11dc35544d9890a 0xa9c4a182d089bb 0x12dc75744e386f6 0x2b2426f83e289cf) (w 0x377477244df8a42 0xfd2285c67507ae 0xe222a0c39708fa 0x4441f745439fbe))) (q (q (w 0xf040f18845143e 0x157c77c85090516 0x1b8c311858d0b26 0x312422d8eac8a13) (w 0x1f9c61d456b943e 0x2f9c39387b70d7e 0x2e640ff8ee48b73 0x11447628f0883ff)) (q (w 0x17f6558833e8bcb 0x137e005842309bd 0x145a305c681167d 0x2482347c4c701e6) (w 0x202a34ec9db0082 0xca429582651af2 0x17141168f088d73 0x1ef441184750cbe)))) (q (q (q (w 0x53c3cf87a90efa 0x14ec52885e10c36 0x1b0437286e70576 0x14ac06b83291df2) (w 0x8b43618d78845b 0xbaa116c3291df2 0x35c73842bb864e 0x2d341e584b7007e)) (q (w 0xe5c528854109ae 0x2fd442244b7890a 0x178676c8d248a83 0x152232fc9f50545) (w 0x1d5443045498c5e 0x1b7606a88568db3 0x37aa238c67308e1 0x1e422e8047020a))) (q (q (w 0x209c3df40798146 0x1eb41a78c70820b 0x14054830f1242 0x257c4ed400584ca) (w 0x194419f46ed86ae 0x217c50288628ca3 0x1b6c11f46ef90a6 0x201c7d5423f8332)) (q (w 0x3ab41a98dee8e1f 0x19d467d8b051da2 0x21723b4c6e31422 0x1c3c3b48781900e) (w 0x1c3e42988650d42 0x3f322b5c56b1e51 0x11623c5c7f50ffa 0x1166397867f0b2e))))) (q (q (q (q (w 0x1fc414f81370f15 0x268c5bf856708b2 0x188c1de8253065e 0x214c266803110aa) (w 0x218c403885d10be 0x1ccc18b8ef88063 0x1c04b8fa710b6 0x1c3c403803110ae)) (q (w 0xc643288630dc6 0x13c40188023039d 0xa7e6d685e08063 0x12be42b84af10a9) (w 0x1b8c1b289b910a5 0x3a1421a8a1e8b2f 0x19fc2cb85350d16 0xd244828b3f067a))) (q (q (w 0x165e371836510a6 0x214c345c32f060d 0x1ece700884c8e1f 0xd941a485970e1d) (w 0x19d412687808b2f 0x214c1a48597167e 0x2b3c545459786ca 0x1e0653387068e1f)) (q (w 0x2192399c7331099 0x37f22cbc59706ee 0x9a40a5881d169e 0xa1414486c704ce) (w 0x4c17f47bd8c4e 0xbea17fc3fd07ea 0x95612a83fd940e 0x217c41f8b2b1ca9)))) (q (q (q (w 0x202e2af8a368ffb 0x135240ec3510499 0xd4479e86c11a9e 0xd5c08d8be489ab) (w 0x20c66108894905f 0x1852420c56710cd 0x42a424c6131632 0x56c426410b87a6)) (q (w 0x107c211858082b7 0x1abc4f0852c8b03 0x21c62b082ea90cf 0x2132446c4891e95) (w 0x20408f41c18382 0x22c66e788c8914f 0x1dfc5ca8f070f7d 0x9d415048c9819a))) (q (q (w 0x132e265879491ab 0x6923cac5611169 0x3f419f48b5803a 0x23665f7884c81fb) (w 0x159c385893915c9 0x247e315800691fb 0xfe24afc56f1b8d 0xef462b427f84fe)) (q (w 0x189400343f98cea 0x187630e800692db 0x1644313c62715ad 0x1e063c08a2e931f) (w 0x2132326c64d1099 0x1e4c04c41bd837a 0x10b621686609373 0x218a4dec6591711)))))))) (q (q (q (q (q (q (q (w 0x21824dfc0c91a66 0x324a4e0c0970e92 0x288e138846b1536 0x257a40dc3b11035) (w 0x1b1425c8a3b1772 0x149442a8b0f1226 0x126410a495f90b6 0x32d40af8027005a)) (q (w 0x9fc4af881b0e9a 0x36c386874910c2 0x4dc41f89c110ae 0x3bc42c800f065e) (w 0xdec07280f901ea 0x218c42e871d026a 0xb609d885b0e86 0xb43968f1905a5))) (q (q (w 0x4d413885ab06ee 0x1e32016c13b10b6 0x4ec42d415f810e 0xb6403802c842b) (w 0x181a018c03110b1 0x9c401884451666 0x205410a802d06f6 0x217467d885e84ff)) (q (w 0x1d543af886310ca 0xb41a4827f10c2 0x3d41388b0d042a 0x176a13fc0f50ae2) (w 0x165c431862d02c2 0x3e43198571102a 0x181e016837b0062 0x252c2908df515b5)))) (q (q (q (w 0x3e2a396c00b01f2 0x215c13780df0ebe 0xb3c3198709032a 0x2c42e827104f6) (w 0x218c4ad885681bf 0x216436c870d107a 0x1d543088a2284df 0xb3e00582710e12)) (q (w 0x49403f80250ab9 0x205439881270246 0xb3c0e78a231536 0x3bc007846b04de) (w 0x20fc396885901be 0x4d41bd8271026e 0x2184005827f042a 0x57c098407f8c0e))) (q (q (w 0x27206fc0f905a6 0x4ac0f6830d08ba 0x169c044892500f2 0x201c06f40798932) (w 0xb5c09a8271013b 0xb6443080310b4e 0x8541bd802d00fe 0x109206fc137107e)) (q (w 0x1e62be857500f2 0x24344dc8f0912d5 0x134c1cb86c1096a 0x3c3c08a831b09ae) (w 0x217c42a823d1d32 0x1e43ac84ed1d52 0xd2440a836d03a6 0x213409a86ff01be))))) (q (q (q (q (w 0x3e4432813b05ae 0x111442b8137107e 0x8541bd802d0062 0x1e603f82d910c2) (w 0x1e443185970139 0xc42d38137107e 0xdec138821510c2 0xb6416b802d026a)) (q (w 0x1a74422402d80fe 0xc5c32f40318242 0x14a401a4079947a 0x1fe2da8ce2806b) (w 0xcfa04ec5b30a1d 0x1647e540df9dbe 0x48e3108868822b 0xcfa092c62103b1))) (q (q (w 0x80c0ff41278832 0x4de00586368257 0x77a0afc67d03d1 0xf0c22c41d98dc6) (w 0x7a60a58a7e83bf 0xe62041c6230105 0x328419f41ed8a4a 0x80e127884c83ff)) (q (w 0x2132127c2511099 0x54c426415582aa 0x91e123884c82a7 0x2132128c2571099) (w 0x194c426425784b2 0x9be324884c84b3 0x213213fc64f1099 0x190c42642cf8c7a)))) (q (q (q (w 0xb7e16f884c861b 0x213216dc2db1099 0x92442642e185c2 0x1d603a884c8493) (w 0x2132037c06f1099 0x1b4426406980d2 0x5660ac884c80db 0x213216bc2d71099)) (q (w 0x60442641b5836a 0x60e0c1884c8303 0x21320c2c1851099 0x624426418b8316) (w 0x55e0ab884c8313 0x21320aec15d1099 0x6cc426407380e6 0x61e0c3884c8367))) (q (q (w 0x2132110c2211099 0x6dc42641b98372 0x6fe0df884c836f 0x65a0ddc1bb1099) (w 0x6640c941978332 0x6560cc81948327 0xbba0b3c19902cd 0x66417842ef8332)) (q (w 0xbb60cc82ec85e3 0x17520ccc19905d1 0x1a8411f42e98d42 0xdb6040866e847f) (w 0xe6619989b51d09 0x17ba1e1c5b717f5 0x7d40b3441982b6 0x6fa0b3c5ef0bd6)))))) (q (q (q (q (q (w 0x62430a445984ae 0x1a04779872688bb 0x143e10c81928933 0x17ca2aec26f0831) (w 0x62427145758c32 0x11441f682c089c7 0x55c0dd42c18b9a 0x6cc7ed800e8b67)) (q (w 0xb6c22c41b3804e 0xde434a813688b3 0x145c20085108bab 0xf5e1eb896a8803) (w 0x1b8c2b185930b7a 0x1846005885c8c0f 0x71e0ae83ab038d 0x18560c482db15f1))) (q (q (w 0x1f6230cc4bf1b45 0xd7c16d83e100aa 0x2140ca435f88ba 0x137633b84dc87c3) (w 0x2a7c4d1855b11d1 0x18f66f885f08c6f 0x18da321c69f10c5 0x348c1424637866a)) (q (w 0x1edc19082671d46 0x5740dc46498f42 0x61c07d82d08c9f 0x322c667810e8ca7) (w 0xc94761410f897e 0x119416187fe8cdf 0x365c31a85e30d32 0x66464f42c387a6)))) (q (q (q (w 0xb2a34fc2a70d33 0x237a386ca9b032a 0x240439e472d93fe 0x2b745bc86730d8e) (w 0x3194645473182e6 0x178c0ae8a6e8f1b 0xd9c08f47a180f6 0xf540238c8a823f)) (q (w 0x1ffe656873a8fb3 0x339240dc3af193d 0x5a4601483d91ca 0x19d458e817f0b12) (w 0x14544c6813082ff 0x31ac5f08eda909b 0x23960ad82a090d3 0x24065de8ca3001d))) (q (q (w 0x8820bfc0f902fd 0x1b7a3b3cab50ece 0x1e3236fc2df04b2 0x9d4472478d897e) (w 0xb3410c819491cb 0x86613c80f31fb6 0x1fd2215c42b1b8d 0x8c464a490d89ba)) (q (w 0x1bf24adc1d30292 0x1a741f346fd82b6 0x9161a78265048a 0x6fe0c482cf037d) (w 0x25921f3c5c7001d 0x3d0a2e3c021003e 0x115427e495f8642 0x1f5c20e49b589fe))))) (q (q (q (q (w 0x1f5e47486591d46 0x1a1e37586870d55 0x1fd40008fdd1ce9 0x31223ebc6590fae) (w 0x1ec56049c1886a 0x84c0dc4a238312 0xd4c3054a258596 0x1b7e29486de8c17)) (q (w 0x23020aac1550375 0x194a460c3e317f6 0xf1a514c36705b6 0x1dc43f38603082e) (w 0x31143ba86c5169e 0x1dec0a589cf09ae 0x3541758331063e 0x27343c64a378c4a))) (q (q (w 0xb3c0c2813e939b 0x28d60b98a34827f 0x28fe137815b0be5 0x290e2d286091a4d) (w 0x13a2522c2e1109d 0x215213ec70904fa 0x215a524c85d1d1e 0xf82525c8631c5a)) (q (w 0x199c63f43e1810e 0xcc04d466782ae 0x35ec49d82250146 0x55c2f640338ce6) (w 0x7d40e0409b8cda 0x54c2ed40a383de 0x7d60ac82a082af 0x176e2db83771659)))) (q (q (q (w 0x127c460466d81f2 0x29dc28a86d708d2 0x127e2db83770a22 0x3e436d85310de2) (w 0x73c42886db0ede 0x20ea0e7c6db0ede 0x3ee16b818701f6 0x55e16b834502ad)) (q (w 0xd1644f88310459 0x1c2af822d116d 0x22540038896845b 0x8b611688c49063) (w 0x3bf244ac2d70d75 0x157c35c489783ae 0x6de0ad81b68d73 0x19844b8834b1a3d))) (q (q (w 0x116c2f286ab0cae 0x173429a854f1522 0x1b6c1f789d7125a 0x1c744318485000e) (w 0x217c10a8691039e 0x179610a85cc839f 0x217c2af88b7890a 0x19820e7c855039e)) (q (w 0x19cc3558ec7086a 0xd241a5834f0e7a 0x73c42b4a518b12 0x224a0e7c85b10a6) (w 0xe5451f4345868a 0x1d040e74a578cae 0x16dc6ce849e94b7 0x218a533c6db01f2))))))) (q (q (q (q (w 0x218a35cc0070d72 0x1ae41a28a67045a 0x296c00386db0a62 0xd1644a889e845b) (w 0x2a447538a571cf1 0x17242288f73000e 0x1cf235cc55f0b9a 0x128c36683710d6a)) (q (w 0x9bc2db8419147e 0x218c10a86b88d6b 0x73c52d822d0e3a 0xc541be422d89e6) (w 0x1d04467813b0ace 0x2ed20e7c22d039e 0x73c429422d8d7e 0xc563a088e2839f))) (q (q (w 0x216a1bec3950d69 0x1ae63d581cf839e 0x1c046e2489f9c5a 0x26fa467cc6909ba) (w 0xb5c39986fd062e 0x83433b8ee8937f 0x223468683870cb6 0x2ed4464420d8482)) (q (w 0x34c36186bf1882 0x15b46998497147f 0x217c42e89bf10a2 0x227c19786910dfe) (w 0x1ae642b88530d72 0x113c6e38a210a6d 0x2dfc059820d00ca 0x26dc122801d13d6)))) (q (q (q (w 0x196c7a6420d945e 0x227e244888d080e 0x73e35c874d039d 0x33c5fa89071219) (w 0x1ae61328f25145e 0x99435c822d1df1 0x80c12383fc845b 0x218a1fec393044a)) (q (w 0x1b4424f46b98e8a 0x214416d8b6301f2 0x127e36d8531039e 0x3a4a483c6b9039d) (w 0x202c6e28ca9119e 0x824615490d8abe 0x4845268961171a 0xc8448680cf01ae))) (q (q (w 0x217c2578d03045a 0x216c132855f1af2 0x5e4464422d90aa 0x320462681fd01a6) (w 0x4d41fe83171332 0x12141b585b70b9a 0x216c2af82e110be 0xdec38e822d10aa)) (w 0x241c24f885d09e2 0xbcc1cf0d22 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,252559415088166876883751968787),(3,66527433515093),(5,2040039),(12,1315075283132653581),(13,855785096552431751),(17,139102516093015),(21,16712081504),(22,100609676443681),(23,314470925711986937148620578848),(24,227806962269929498546589327413),(25,2676414771986299827947284596106957898243694672),(26,139104932798665),(27,8707908162163903733966),(30,139103723774005),(34,21460573363691889757585447),(40,5172608729973542731650409788752004),(43,7969930299079092658311),(44,16174981321),(50,257522661221307970811783872528),(51,563012080190693408),(52,79723788034088),(54,110510113611816),(55,79723788017704),(57,110510113595432),(58,110510650499112),(59,136901614297152),(60,53803250067907711668355124),(61,15638257704),(62,70126220951342822477824135),(63,118761685901447),(64,106115691372596),(65,2576175541247685173355517024067628),(69,1842040971433844782),(70,113260906021007),(72,1080995317645107374),(74,7121298999747529670705),(75,123703179010133),(76,572024230469156911),(77,1139538264241578024),(78,9408879927867479810249),(79,8560329705969767489668),(80,53332622876737),(81,8744801627218558124072),(85,1819489987813892140),(87,2576135916889267167259876921819180),(89,468425493705203782),(90,7969925795479465107591),(92,38387933104204405648506956),(93,1139528367697559616),(94,959370085729984564),(95,1139534965237276850),(96,68726725287989),(97,100067571884085),(98,130300517294133),(99,1121517267924459716),(108,117107988783156),(109,117107988668468),(110,851242456342405152),(111,67076048461901),(112,563003285842878544),(113,68725181653069),(117,869295344537747508),(125,968374534258720808),(126,53332153114692),(127,76775645027646455489609894),(128,69827377856577),(129,986406527840714899),(130,17281444704722641977908873823422398468),(132,69827377766487),(133,9408879932815282159817),(134,32989040254995),(135,4665489063924477499872734055162006),(138,9298280526568509481108),(141,572025875844210733),(142,4464607518428148318249),(143,9408807857626910064692),(144,3173222820734921252885),(145,508963389318750249),(146,508963388110790697),(147,504453191883726920),(149,572014334193311791),(153,16912130101),(155,631421964366411451708906930366),(158,436884902009708561),(159,1085494518957334568),(166,222852783929048800919285923860),(169,95118829191208),(170,70124191570776442023223336),(171,1139511322648936488),(172,90718635196456),(173,11073388584),(174,11074052136),(175,38388006967750691788636218),(176,11611185204),(177,7933050320630641516710),(178,11074052148),(179,8560307171478016008233),(182,314474553079719074496963362862),(188,42374010713469195699938767849518702632),(189,16980516960),(190,1013431976379195590),(191,534855083523314612758058434663),(192,100617059360808),(193,96218475716648),(194,127005338427432),(195,100616522227752),(196,127005875298344),(197,127004801294376),(198,563012082338471996),(199,309519165370229344977742381060),(201,819750800901324841),(202,1035923583015108649),(203,1035927981061619753),(204,864792845494951977),(206,436899746759024661),(214,76473265994280010949894196),(215,968391031362994228),(216,309519165813135870675143671868),(217,64986515060305552884154408),(218,128105521127464),(219,6789194543928124538920),(220,8560118009300832780328),(221,8560081975006121230376),(222,8560118003803140194344),(223,72846303856306410151280680),(224,8560118009300698333224),(227,623994323909203091398962749480),(228,220455974060076),(230,274853519207739438184538759212),(231,77077507457579601332477992),(236,572025876515356719),(238,16979255381),(239,572025879065714767),(242,4706091023448653364388929567383605),(243,1085494518890553545),(244,215419098289421144135301373970),(245,2576088874563385199977861585756204),(246,8560302681077965201461),(249,16711688288),(250,6789203541231573303336),(251,76776087835077566113988807),(252,69827377766465),(253,563017027187785773),(255,69824827531317),(256,563017029201076269),(257,106114751766568),(259,30239925592079),(260,61026586763311),(262,6328084881606346793054085626727592087407784921908756833697798),(263,38387453335714109019439118),(264,77078282337941882249027756),(265,12819341489),(266,15032918049),(267,1139534963693428788),(268,69521167556555819269013545),(271,1121528806755803201),(272,136901613223976),(276,309519165997400627436425879556),(281,4169432591650964299855),(282,4169450593403479105577),(283,1013427578131259513),(284,4169459613796336648237),(287,4464621016580968751121),(290,3210026235790281318447),(291,106114751782952),(292,97318524297256),(293,132506655056079),(294,4686036000755103023157),(295,97318390079528),(296,106114751537192),(297,4686036001855420047430),(298,2843607742372672732278157533796014086779699248),(299,132504104607784),(300,136904835670056),(301,572025876515315765),(302,16712081532),(303,1080987069898621072),(304,572019280922140745),(311,16175145000),(312,12282388532),(313,12550823988),(314,12013690932),(315,1148544913069760644),(317,828762946817654836),(318,68010047306144916779876404),(319,15638011944),(325,69827377856604),(326,35737685065760),(327,8486074299786130366519),(328,8302025744948517314766),(329,968378385838825650),(330,68723839148049),(331,1080969473349263401),(332,101715899752500),(333,4686035980413466746921),(334,846777896962129972),(335,14905541222040670158892),(336,828760198978109492),(337,846774597487591476),(338,846777896022474804),(340,12953329760),(342,15101075582),(348,108308070047826),(349,414377899324776468),(350,563012082338439233),(351,16711688318),(352,37782510959200007860224032),(353,76775645023134608787054738),(354,17114800252),(355,17114800192),(356,896276805966422054),(359,132506789404712),(362,106115288719412),(363,101717106917416),(364,136901614297140),(365,106115288719400),(367,136901614297128),(368,106115287646248),(369,136902151184436),(370,70122309606508626002223124),(371,122060287959187),(372,9150094024497334394897),(373,414377898989232148),(374,1116994424627699753),(375,1116998273120780329),(376,1116998273119723561),(379,33539064520726),(380,106115287662644),(381,5172633476378964512527236532404272),(382,68726725247027),(383,123616502338691271628070930),(384,4685968447310448222249),(385,571990141984759834),(386,1134976931260276789),(387,38388006963242141405921340),(388,391853303446970375),(389,68726725247041),(390,128108608430120),(391,88859811125191751070040070),(392,77077212210552893074104390),(393,124258908332187),(394,1148550411164024928),(412,279803466603453438483109625929),(413,139101174472878),(414,563017027993190445),(415,8322211925),(416,139101174472756),(417,9187491928448677978165),(418,77078319127787852731416616),(419,38388006963239394573197385),(430,4648863265240792809516),(431,38552297673994586739378987887391768616),(432,12953575596),(433,9408807865323961450646),(436,8006751685094735937600),(438,106115154231348),(439,140200551833772),(440,17114325164),(441,2576175541247758888266520236204041),(446,9408924963304198537256),(448,648580473110831136),(450,117655865196629),(453,3837138962656239099909),(460,38388006927186405009727496),(462,17531453724441157293981700),(466,563003284097826848),(470,1751935993403334700),(471,136902151184424),(479,139095066730549),(481,1148536116775272598),(482,17114833008),(485,807168341448901064183173947460),(488,8117535783462357885076),(491,21103969166863069256719845256314961964),(494,8560329705974398378119),(496,1035919733248090153),(498,1035947224730230935),(499,8707881133415689502854),(501,34156213156219589218418733),(502,68725852823612),(503,436895898267099168),(508,3732416491514292774933750411354185),(511,72846562344937013403631668),(512,8191322758109136986262),(513,9408857406568660320428),(515,6571810230749138825169523169632326),(516,1121517267924459717),(519,35738087759892),(521,279805582334327235175384252422),(524,1044959371517657128),(526,224306412503116),(533,38084705520616069168504910),(534,4575283467173465800748),(537,648580475258634272),(540,972895731307413637),(543,4612122915423690072104),(546,123709488275639),(549,1044952223887433780),(551,468430991934496847),(553,4685909895568832258101),(555,38387896246746154290192452),(556,72846340790326953545629736),(558,8560329705973257527336),(559,972895730300788883),(563,34155991687203214269472790),(565,846777896961876020),(568,8191291231262276173935),(572,16175079488),(576,549710667369923768267649646695),(579,68725986893841),(582,33249297426088228964261943),(583,831929559901807477600748306448),(584,4685981960860726591535),(585,123709354025161),(586,1085491769641648329),(587,68727664713793),(588,4686022491058282971183),(589,1085494518219399313),(592,119860794826897),(593,1085495066699866164),(596,101709120962600),(598,309510702373046261654355296300),(599,7822320275905384816734),(603,153824911881255357140351893032896446406709),(606,14757823148216879308818),(609,270246217769164845),(612,1010196855121231822689615314988),(613,21104029974474172029588672571012210732),(615,8302034753247149367456),(618,4685968437415044980791),(620,4464621033075992436809),(621,1139538264241840329),(622,4169450606599632183369),(623,1121520016971981000),(625,8523265061247782141992),(627,549493036313665555),(630,1013430876867469457),(633,126457259958377),(641,5172633488774476053746941877870742),(642,38388006967750141697253431),(643,999917878962077843),(644,2576175541247722066849163477950537),(645,4685981958661636489263),(646,3837170492802037260324),(647,860287595594170409),(649,9335137995815453892814),(661,563000535318700052),(662,1121500773102043188),(667,37782363308677425270931460),(668,1639371844329447468),(669,563000534983155748),(670,1139538264241840292),(671,572025878663061551),(672,119989282180510362326441990),(673,35738289020960),(675,132506654974153),(676,4464440855001540378631),(677,9408875425917187055816),(680,4685891865225860669488),(682,131954818097257),(684,70126220951342823417462991),(686,1085491768163991592),(693,21103969164388700815083983805457219628),(696,855785096552300596),(698,8560172045896673894460),(700,123709488275657),(703,4464607518426269147177),(704,123160135106767),(705,1121499673590276148),(707,38387859393793699971702821),(715,12819292285),(717,53332421566496),(718,866596112242166784197556568142),(720,69825095983126),(724,571987392802971689),(728,562985691106353184),(729,8560081978854546145320),(732,21103725755664602350500046195415957548),(737,51130982113313),(739,37936842579973),(743,37783433377475084505653256),(744,4685981958108659130390),(745,980486898678163469707078221865),(746,77077876478042664596930735),(747,9298194951023394496617),(748,1044959371854119045),(749,631424986754742956026634698902),(752,14905541222040670273580),(754,1008859649019609153),(755,1148524020133707828),(756,127008023060646),(763,38388006931717495716503634),(764,309513120482948917892873568300),(765,132506654900333),(766,5839167541),(771,21104030014091880470053096371689832492),(772,9408852906269715611783),(773,572025879065534511),(774,571992890495377446),(776,2039910),(778,9408879915220948369448),(779,70126220757660545743331415),(780,1013430876867567812),(782,544997684231725141),(787,3800452665382795665449),(790,139100905914420),(793,828762948495392820),(795,38388006967732546423922734),(796,1022420481855488052),(797,1062976520820695236),(798,8707854111820072910996),(799,391843407506776071),(800,1022418281489924148),(801,68177841807444),(804,14499703821029274386472),(806,16712015912),(807,8560118009300832526376),(808,4685909891720541708343),(809,7932955736791659372584),(810,34155475169369098644021280),(814,29017724939481407440912404),(815,56826081301418733940015156),(816,4575283464424686731308),(818,2576135918400793430707230954848276),(819,132506654711848),(822,77078245453459833499345056),(823,508942496181952557),(833,110621398517234025747955790),(835,1405117107468425925369971755242266612084359209),(837,4686036006255144214590),(839,999917328065290387),(840,1080990367828877417),(844,75263565276291451664637993),(846,34088551882759),(847,75263565276291443141812265),(855,1121500773101920308),(858,9408924963312721362984),(859,1143983031339114561),(860,17114341500),(861,1148536114828992564),(876,16980385912),(878,14227513365),(879,1121513418693992488),(885,4612194969170645196841),(886,572024226576769071),(887,9298239982616856305696),(890,16175079550),(892,1148542163887808564),(893,46732935602212),(894,828762946682650664),(900,117107988676660),(902,41875347296860095916383173524595982377),(903,8302034750498370150532),(904,69827377619015),(905,36876001039406278252265522),(906,6936804524215376068660),(908,572025876179591189),(912,69827377242133),(918,72543813750604074743832608),(919,69827377635407),(920,631424986090092654239806840873),(921,103366374359080),(922,1139538264241578036),(923,1044959371853865012),(924,468430990793498671),(925,83023128199221),(947,5050854842159445637434847351201844),(948,38388006967746843095261249),(950,990910679572701236),(952,2804229396311381688324),(953,213856219611140),(954,216055242866692),(955,243207025469734916),(956,218254266122244),(957,414377898519330836),(958,213858904293420),(959,222652312633348),(960,534854480019374285745644036149),(961,8855504620655411175476),(962,2576145820408806596963043438116868),(963,77077802691065268636467366),(964,1416262035383727805107925148599386072104140841),(965,18611301549299293467516058235602255888),(966,69521204589672051367919750),(968,3252503),(969,572025328839942191),(970,954873078675644488),(971,508960088569323561),(972,972894630654926900),(973,14905541230836763238432),(974,4464575975085928947734),(976,127007888285736),(977,3252517),(978,123709756711113),(980,3350821),(981,17114603644),(983,3252519),(984,418870503500283925),(985,130857387352104),(986,959370087072161844),(987,216057927548972),(988,1148524020133584948),(989,217707194990636),(990,279805581411845898707698786324),(991,222105241501740),(992,224854020571180),(993,2292184663456304618860934349520912),(995,132506990731460),(996,216060075294796),(997,4685981958661636341798),(998,3187007),(1003,11419241682131789795780449785863671153231011323922),(1004,7969961830873889316999),(1006,3219781),(1007,3252549),(1008,3318085),(1010,3187015),(1012,3252551),(1013,3285319),(1014,3318087),(1016,222657145061452),(1017,14942268070955837972498),(1018,217709342736460),(1019,14647120165776485146642),(1020,26643054691),(1021,27381252195),(1022,8855085734207045771305),(1023,66498890031626626620629045),(1024,3318097),(1025,8560307180824805031988),(1026,27112816739),(1027,15503646772),(1028,1121523865061089332),(1029,563009333559468052),(1030,70126220505419381507285014),(1031,3318111),(1032,10000326709),(1033,10773173287763390537732),(1034,12819292332),(1035,418881500093194260),(1036,247727119650816006),(1037,1121514518205702184),(1038,4686036000755102965813),(1043,67294276837966923028887300281303449604),(1044,18135842856281025699545094),(1045,959367887646138420),(1047,14905541237433698803765),(1048,7896161326732369788982),(1049,9408969986663806828596),(1050,9408668240540568223894),(1051,16980516928),(1052,274748717414916102),(1053,828762947891413044),(1054,616559127185844694395246223463),(1056,138552692973661),(1057,455617247499208736162452267081),(1058,3394583758416736583686),(1059,1130504672546816052),(1060,631419546256495281921452195974),(1061,950360687451996212),(1062,569519521424225362099119063190),(1063,869295895099056180),(1075,1121500773101895732),(1076,534855082268683806469490794558),(1077,567522276753776686),(1078,572019281593229374),(1079,132506654711860),(1080,436895897126084628),(1081,4169428079254102941764),(1082,68725986951233),(1083,38388006891177951707627582),(1084,436900846203641888),(1085,631421964071223004235155488940),(1086,123315045791160495952724012),(1087,20771479616326887109168025268530839593),(1088,4169432591651031146543),(1089,76775977001427505076928577),(1090,1148536116775297207),(1091,9408884439714182652111),(1092,123314270987379752888311884),(1093,8560307180278673342613),(1094,4169450606597618802705),(1095,3837386676580475330592),(1098,1148536114760810536),(1099,508963937866719277),(1103,20771479603941441459990818221829054481),(1107,968380035038740532),(1112,2535603291679103700820683603165228),(1114,1771072099552969424901),(1115,8264650305112260550721),(1116,544997682218082321),(1119,990909029499961491),(1120,5030607101831722761240515745857670),(1124,309519165370332922820027269124),(1127,2535581006341209021044480258056212),(1130,828752501322965044),(1132,136903694680104),(1136,1116981226327769152),(1138,828743705162055720),(1140,37783101318059662709833774),(1141,67103315556994605969236006),(1143,4827785482275393497908434744713224),(1144,270245117720600596),(1147,16911966269),(1148,97926496680033268401766469),(1149,463922444504809545),(1150,4612194978517433679918),(1151,139103053717710),(1152,534855084593230303423527796868),(1153,4686036006805437251688),(1154,69827377741886),(1156,67626139820100),(1157,563009333223923780),(1159,9408979007059282010313),(1160,3837386676579804168214),(1161,463922444504735766),(1162,2576009637332894140240437096529924),(1163,1071984270166614182),(1164,572024230469492798),(1165,2576175538829759720132764454305838),(1166,572017630178107414),(1167,544997683157966889),(1168,34088551882774),(1169,1008876141358522400),(1170,1013428127551529110),(1171,70125667490469417988948020),(1172,17114832960),(1173,8456732736),(1174,508942495712141344),(1175,314466089750377500406322790441),(1176,119305065365576),(1177,4685981958111276572727),(1178,3542202753600629358668),(1179,4612109407376003186714),(1180,508960090381541455),(1181,4464621033075656753200),(1182,1148519072331514006),(1183,1148519072331612310),(1184,15637348424),(1185,101709120978984),(1186,1040449725718405270),(1187,4503229787092090940668270696914985),(1188,101712879157288),(1189,1121520016703504534),(1190,562985690569449504),(1191,968384434159108228),(1192,68725986730004),(1193,9335025395928628043977),(1194,314474552415622775944287592494),(1195,123709488177287),(1196,1148536666665328775),(1197,455617248347758942659417579561),(1198,69827377725493),(1199,68723436593172),(1200,387322213545590788),(1201,309521886228275892270311940129),(1202,30240126828564),(1203,5132068656567198261872026636910624),(1204,14610384306913283522592),(1205,3320765255823988736044),(1206,544992185599828009),(1207,38388006922706447634014270),(1208,626472622134718654160500687036),(1209,105007722922016),(1210,999917328870719623),(1211,972895731106521223),(1212,292763115857379348),(1213,100617327526020),(1214,140203907670151),(1215,4381532846036382140717100620898402),(1216,572025879736623159),(1217,666600918867165236),(1218,562979093835259945),(1219,9335052421375286984858),(1220,314474552969038610054706028588),(1221,302088200514816231442559230007),(1222,126457260597391),(1223,38387195238940657974698025),(1224,88517196349520),(1225,38388006927186405009727526),(1226,68727664812085),(1227,1139534415213011094),(1228,106115557081140),(1229,9187478466036428349572),(1230,972894631594893460),(1231,508942496181854240),(1232,508960090515800137),(1233,69827377725500),(1234,9298240004618700071108),(1235,9372026980363044241609),(1236,136901613240372),(1237,68727664648261),(1238,572010483352526896),(1239,68723839205408),(1240,571992890495352870),(1241,2535578526833688850093398754164756),(1242,47834259382294),(1243,32989040255012),(1244,4686031508153813434415),(1245,13429792697192867651637),(1246,38388006967746843095203917),(1247,1135007717115985960),(1248,4132561616001506328620),(1249,1017933926738911410),(1250,70125667467947571225436293),(1251,15053106167432971141196),(1252,572010484829143110),(1253,1080932636555747369),(1254,38219686411669319678705191261942751273),(1255,53332018872373),(1256,16711123008),(1257,563000534983155732),(1258,314474553079782138637051363383),(1259,508960090515644448),(1260,51131653275669),(1261,34088551882790),(1262,314470925970277394522982326313),(1263,62128917282833),(1264,100615448477828),(1265,2140029502323630850052),(1266,7121298997547969544253),(1267,3320792278522472734724),(1268,9298240004618700030148),(1269,2535528999559530187260511503294468),(1270,36574175367821401210085417),(1271,8560172024452035813396),(1272,3320765255824928448516),(1273,16711688304),(1274,81919790981188),(1275,563012080190865449),(1276,110016382146546708460699668),(1277,1080932634408239145),(1278,69822679752751),(1279,508942496047636512),(1280,508966138500735024),(1281,508960090381426720),(1282,4612194960922965778464),(1283,140204578291884),(1284,16712081534),(1285,4169292959168036388872),(1286,4169401049959085973512),(1287,30240126844950),(1288,563017031214440493),(1289,16174817404),(1290,90719708962869),(1291,8560307153885360521301),(1292,572010483352567863),(1293,4685941425712012869679),(1294,68725651234869),(1295,4132561614353581309996),(1297,127006882062376),(1298,574461306762619314506298589224),(1299,4132561604457372418052),(1300,9408807857626910089256),(1301,132504910110884),(1302,563009331411722260),(1303,32989040254996),(1304,562985691240636436),(1305,4169432588350818664516),(1306,4058752127206357917737),(1307,20106662764624204788161484387416088582),(1308,309518863323345474196097916981),(1309,68725651431484),(1310,563000536661000252),(1311,20771682450326444419833710398025424917),(1312,53332018855968),(1313,631418941572179510276503748808),(1314,869292596227637288),(1315,1139548159443697837),(1316,69520613820923800820572201),(1317,16913170485),(1319,4685981958111478079561),(1320,347129555149524108090932582295737228320823),(1321,53332018872340),(1322,53332622876704),(1324,15100510272),(1326,140203706245310),(1327,2361467000100808409132),(1328,436901396831920160),(1329,53332153114677),(1330,6815199145690284639452817552310288),(1332,1139531116745236676),(1334,1139528917520556215),(1335,1044959372659425413),(1338,572010485164728352),(1340,68723168157716),(1342,69827377766453),(1347,53332153114644),(1348,68725181440053),(1349,1013431976379195542),(1350,563017031214342189),(1351,121504424288316),(1352,4649007398023202455628),(1354,1017933376647291026),(1356,65289669010055925983150215),(1358,1010193228048634083570570797104),(1359,69827377856565),(1360,8302025743298780012704),(1361,68010194893611054185111712),(1362,1067415241476603952),(1363,70125667467947571225600133),(1364,972895731307806868),(1366,15101075568),(1367,68725315903508),(1369,1121523864994226360),(1370,136903694819512),(1371,136904298799288),(1373,4058752127208035762198),(1376,127558852591782),(1378,855785096552194183),(1379,8523409190731657134287),(1381,968379483134885942),(1382,972895730301067411),(1383,118209782145156),(1384,1121528812594511956),(1386,38387490413869084560539692),(1388,8302007728900136337558),(1390,4058752127206894788649),(1391,4685981958109665878057),(1393,69827377872990),(1394,37783101318063511000547374),(1395,118210453495860),(1397,571985728915503451014106456151),(1398,972894630654484501),(1400,2292179711696996144672912345350188),(1402,572013783632502857),(1403,549710364953821236456986525734),(1404,9408708773487305965734),(1405,572025875709927444),(1406,1035937873579024425),(1407,10847144930335655264275),(1409,1044962122310688903),(1410,572025879736934494),(1415,463918595878494230),(1416,4058752127208035786790),(1419,1787976884513071108),(1422,455617248347862551842549194846),(1423,4686017992406793510960),(1424,1148555358832672879),(1425,16174817406),(1428,103912372674645),(1431,103908211294240),(1433,14228299911),(1435,131954818285649),(1436,1139534415213011092),(1439,69827377872958),(1440,1135033556780195901),(1442,1080973869852729385),(1443,138004548583588),(1445,3136320334185749331972),(1446,4169432588350818648072),(1449,69825498669118),(1450,1837530776884428881),(1451,4538394495273078022217),(1453,990910129816895621),(1454,4575283472122610548780),(1457,968380035106267314),(1458,314474552378625695109095997484),(1459,53332421550148),(1460,69825498669088),(1461,572010485097603104),(1462,106115690905654),(1464,140202699579596),(1465,139104396042404),(1467,8191322747111268819079),(1468,3837386691973973729321),(1471,51133398310982),(1472,14905478154053029838880),(1473,1080990367828746281),(1475,508960090381459488),(1476,4685981960860727042128),(1477,4648867771589467684908),(1478,4648867771589669011500),(1479,990910129817329812),(1482,8389361723),(1483,1040453574210543748),(1484,69827176046639),(1487,33852284393686771224117264),(1488,136903760986196),(1489,1022421581367271590),(1490,1040453574143418569),(1493,3837386676580274069545),(1496,68725651152941),(1497,68725651284027),(1498,3837386691972967055367),(1499,15101075580),(1501,3837386691975785865248),(1505,69825297080375),(1507,1148557009307435072),(1508,69277554966592),(1510,1148550411634532553),(1511,990910129817288852),(1512,97926828689898649003040838),(1513,572025876515348512),(1514,468396903785209861),(1515,990910129816895557),(1517,571992889958408224),(1518,999917878962077719),(1519,968378385771675814),(1521,972895723387936791),(1524,37782363340203724858834988),(1526,1819489987276906528),(1529,1819489987478298665),(1530,1787975784867209222),(1532,1148548762098712766),(1534,314465183056012789434441646124),(1536,571989591960469526),(1539,138553499295951),(1541,68727664812097),(1542,1824027674583752780),(1543,1783495277937418316),(1544,1121517267924459668),(1545,70126220825214540153864254),(1546,1148536114828992690),(1547,77078245336349749439611014),(1549,999917328870326343),(1550,999917328869679127),(1553,981902929958609095),(1555,14647178705423942434820),(1557,4058752127207096115207),(1559,4648867771589668995111),(1560,3837386668332997222436),(1561,8191327264457543311495),(1562,118211661054084),(1564,3837359659931050475552),(1565,807170154911494033511581073480),(1568,463906499438460975),(1570,50583239294995),(1572,4132561606655657492524),(1574,5172564151737207253092909745405990),(1576,563017030878896181),(1582,50583239565331),(1583,8560172045896539406396),(1585,124255820685381),(1587,69521204589670402100478086),(1589,572019281996005438),(1590,1076477972109123721),(1593,2109610787862593415526467190202438),(1597,563012082338439200),(1600,563000536660934676),(1603,12282159236),(1607,9664471073),(1612,38386973868998526354579500),(1613,120960709206217),(1614,1121523864994128056),(1615,136903627710648),(1616,69827377668149),(1618,563003285842878496),(1619,563000535318634528),(1620,52232909922324),(1621,137454457340082),(1622,990910679573217413),(1625,69827377725505),(1627,62128917159968),(1631,35737685082132),(1632,69826370822199),(1633,46733606707253),(1637,2140029502325107499012),(1638,1062977069704093860),(1639,972895731106570390),(1640,1013431426824708302),(1642,9187451436741075992709),(1643,972894631594926228),(1644,436884902143926289),(1646,34155733477830425617817632),(1647,4686022496006085025847),(1648,999917878962176135),(1650,1121518367436087431),(1651,1139543212446990500),(1652,4686036006804967137335),(1654,4686035998007800373303),(1655,65289853454939626171441202),(1656,35737819324436),(1657,1139528917520589001),(1658,999917328870793351),(1659,139105066508434),(1660,53331481927712),(1661,572025879736934462),(1663,972894630990479507),(1665,563012081533165641),(1666,571992890830938160),(1668,571992890495352854),(1670,4169459613796873543697),(1671,1135039063399170237),(1672,103910358917182),(1674,4169459613797343305769),(1676,1787976332609732614),(1678,1148541614467752086),(1680,81917643251765),(1685,31133160660864922755940356),(1687,120411020517526),(1689,68725181480980),(1691,968380035039117478),(1695,1139548160517439581),(1697,10256777048639016419346),(1700,65289853509024612403519621),(1704,1144046262788145329),(1706,148380394030805228115620728096892037431302),(1707,38386715538020300621275180),(1711,37783433377475084505653318),(1713,563003285440069692),(1715,123709689569481),(1717,2535603286540910613948541442342918),(1718,72846340961463739788607638),(1719,563017029805056045),(1720,16980582496),(1721,8855405520568055570473),(1723,1764713253186827332293595865694212),(1724,563000534513369133),(1727,4169450606599229218833),(1728,572010484829167638),(1729,16980582512),(1730,100061262913589),(1731,129757941899301),(1732,4686036006804967399511),(1737,118211795820692),(1739,130857387614409),(1741,77077802650529023699435670),(1743,1004372544080191591),(1744,4685981958111276490793),(1747,314454301432251563378183651334),(1750,222105711386670),(1753,508960089911697440),(1754,1076487319165960367),(1755,972894631594336349),(1756,563012080190726176),(1758,468430989786751023),(1759,9187469457737461080260),(1760,4462657519994195737160312458649670),(1762,54432000286740),(1763,4649011904371877331020),(1765,4649079440771954163756),(1766,47832447107091),(1767,563017029335531597),(1768,16980582464),(1769,8818399452329718177942),(1774,508963937866604583),(1775,563009333156831302),(1776,307043285955930541509908742220),(1778,1040455223477985427),(1779,1040455223679312073),(1783,38386900045993434027507756),(1785,4169401060405856100425),(1787,119311306784854),(1788,1121512863770214484),(1789,14905478154053365456928),(1791,118207634522244),(1793,51130847756321),(1795,2656412220204165152772),(1796,18135842874295424141901830),(1797,17531416839961858464342022),(1798,4169459613798484222000),(1799,15089860038491833032708),(1800,4058752127205888040982),(1801,572013781216305199),(1802,999917878961954963),(1804,549710667369995835210221011076),(1806,4686022496006420889679),(1808,508942495577874464),(1809,8560329705974398238855),(1811,67625804152854),(1813,563000536660934709),(1814,8389304373),(1815,9408965508355497320620),(1818,563003285440184340),(1819,963883583378350217),(1820,178674532204588),(1822,140203907670182),(1824,252568181091784311385539313736),(1826,1040453574143393927),(1827,463904850171043881),(1828,4464575966839121977352),(1830,16979525696),(1831,463901001746030614),(1832,4058752127208035786803),(1835,8191210144476200812679),(1837,4685914399718014181426),(1838,4169428067157797052452),(1842,1139534415213011077),(1843,38387232159450402621153321),(1844,4612194960923569856553),(1847,38387232159441056772317225),(1849,8560226109437932273797),(1850,3837314620635906121735),(1852,68726725238869),(1855,1035941177416278183),(1857,34156250045217882449068076),(1858,69827377856572),(1859,67103352950408151153942548),(1860,562985691240636452),(1861,30829600855720029130375172),(1864,4058752127208505663561),(1866,623989487689483388551901577412),(1868,508942496182009897),(1869,8302034750498370273430),(1873,68723436593188),(1874,572024229798355023),(1875,68725584339012),(1877,16980123760),(1878,69826370871355),(1880,8560329705973458854023),(1881,3837206520499544596488),(1882,623994323909315723726549590212),(1883,68726725271643),(1884,1148555359906676929),(1885,68726724976693),(1891,508967238012370989),(1892,55617339886178502481190932),(1895,30829748429675369062522886),(1896,4612235519711716900941),(1897,468426593351049284),(1899,990910679573217301),(1900,1819524072808636460),(1901,4685981958661636407358),(1902,982955826473883111824445194263),(1904,1783487578738401321),(1907,4685981958661636603942),(1911,2287643992259836583973),(1912,468430991934283783),(1913,468430992672546863),(1915,123709890928846),(1916,563017030140862524),(1917,414377899861377029),(1919,68725986828350),(1920,53332018733109),(1921,88253614212431009995194372),(1922,70126220870269782511984775),(1923,68727060791341),(1924,508963938873499696),(1925,222105442885678),(1926,468412297619251205),(1927,35738289045525),(1929,46733271162933),(1930,35737148137504),(1931,8781695141206782714022),(1933,7969930299079091871753),(1935,572025877991931983),(1936,1148557008233562176),(1938,68725584339004),(1939,110621398472192531379150926),(1943,140204711870528),(1944,1040432681274671254),(1946,68726725025851),(1947,4685936901221664596009),(1948,75260318252965477457862697),(1949,4685981960860659482665),(1950,572024230267854903),(1951,32988905766931),(1955,122609976647877),(1959,140203907670214),(1960,4169401049959085973511),(1963,4169459609948582707241),(1964,29140078370836),(1968,127007888842916),(1969,455617248347583299525170954260),(1970,12953043068),(1972,7121271975400583823510),(1973,1148545463831945391),(1974,29140346839060),(1975,1148555358832615535),(1976,468400752277233669),(1977,563003285440143392),(1978,16980582526),(1979,563017029804892187),(1982,15089765437608407670790),(1983,9224389967480831918212),(1985,4169450606598088564777),(1987,1639378441399410732),(1990,1130507972356915350),(1991,9335034404777351594190),(1992,4169459613796068098093),(1996,243207025671061508),(1997,382836208453361669),(1999,563000536124137532),(2001,1121514517668749490),(2005,131956831363177),(2007,680113367083835445),(2009,1139534964834541732),(2010,999917328870719671),(2012,9408924972110023606472),(2013,119861063303365),(2014,1135030266232520913),(2015,210474894029341685010047090692),(2016,1121518367436087494),(2018,855785096552529959),(2025,76473118361778427094761673),(2026,8191322751510859112615),(2027,88254721147695765486141477),(2028,572010485164662857),(2029,968375087236694163),(2032,1121518367771648213),(2035,309521583996816493258520043560),(2036,4612194960922965811241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e2116c9bf10a1 0x73c3a881cf0e9e 0x38345038b2082f3 0xe4c1128203048e) (w 0x540098964839f 0x2bc21fec5c7169a 0x127e2a985630e02 0x1a0bcc17910ad)) (q (w 0x215c0bc885909e6 0x22045da89e282f3 0x1b14198831f0b8e 0x273c7898c4509ae) (w 0x22ac45680d50ac2 0x35e44d9470184ca 0x3c04429488184ca 0x1c745e4490790b6))) (q (q (w 0x3244f7490d8d42 0x9fc03981c70756 0x218c6198e15001e 0x1d0c28f85a510a2) (w 0x5e4483874d1986 0x234a0e3c85710a6 0x3c0442d48d39e02 0x26fe04b88589367)) (q (w 0x4ca4d9c1c71366 0x215c0e389b30176 0x11ac0c0862c8177 0x20d41b78acf0596) (w 0x55e13882d702ae 0x2ec1a280bb10a2 0x172419782c08303 0x216c01681c78abe)))) (q (q (q (w 0x60605d818110a2 0x2ec0c088951121 0x1a9c4b9873c8303 0x17343f68c3b0ce6) (w 0x24b400385611702 0xe5420c42c19776 0x114454885df16ce 0x158405082c10b9a)) (q (w 0x1c1f4871d04fe 0x1002160c5b71b66 0x106439b800f01ee 0x9fc36a86d704ea) (w 0x1bc410a82c0868b 0x218c0c080bb02f2 0x3a9a160c85d10b6 0x11443ef896b11f2))) (q (q (w 0x17246dc85cd12d2 0x157c5d9892d1b66 0xb0442d83e9042a 0x218a0c0c18102f2) (w 0xdf475342c1878a 0x17242e684511522 0x157c003871d1ee6 0xb06160885f042a)) (q (w 0xd141ca856d00f1 0x238c0ad85b70d6a 0x60416088df0e82 0xe1442980bb02f2) (w 0xcbc51f8d3280f3 0x21740c0c56d092e 0x1e43a18863045a 0x1b5432f40bb8176))))) (q (q (q (q (w 0x8b62f985ed072a 0x2ec42942c18cae 0x2ec3a6885e8177 0x2ee7d5807980f2) (w 0x218c42d8215038d 0x2ee42980bb0e82 0x71e2af8a3b1c69 0x2ec03c874d1f55)) (q (w 0x28f41ca8c5e80f3 0x1e603c88568177 0x238a1a2c13b0b35 0x1d14099437d9c5a) (w 0x1d40e043c580f2 0x323c219407584a2 0xb02219c8410803 0x10cc42d42c1862e))) (q (q (w 0x9fc0ad874500ea 0xf14170817910be 0x215c03c875100f2 0x257c1998cca82f3) (w 0x1de21e2ca2f12ca 0x25ac3fa831f021a 0x1e43a78178821b 0xdbc0b1840280f3)) (q (w 0x2b047b585e30136 0x214a0b1c18900f6 0x58c09941799b0a 0x241c4df817900f2) (w 0x5e671688630e8a 0xdbe30a86d508b9 0x11ae25880d51c69 0x212224bc33f10b1)))) (q (q (q (w 0xd9c168836f00aa 0x185436a82db0312 0x343c152436f80f6 0x17b42f7888b0886) (w 0x12c62f1807b02b6 0x285a2cdc80710a1 0x74230ac5e302b6 0x16b426286f90baa)) (q (w 0x26c443853d084a 0x5e403d85e302b6 0x3a262c86300f2 0x1952036c06d00e6) (w 0x36cc2b080a114c2 0x16b603d86148143 0x15b42d646158abe 0x197e0bc80790b5b))) (q (q (w 0x1d0443144c5898a 0x13140bc86150d4f 0x16b447146b580f2 0x131403c81790e82) (w 0x1e430a84970d6a 0xa92262c85b02f2 0x17bc44584430f06 0x178c03d815b0bda)) (q (w 0x5e426285ad85c2 0x9d4036461580f2 0x110c3388a450146 0x178c0ad85ed0bde) (w 0x1ae437f830d05c2 0x1e40bc84c50c2a 0x1e63a184c50e9e 0x1e603c865f10c5)))))) (q (q (q (q (q (w 0x195423d858f0b95 0x28e09d8345196e 0x88a03cc07910ad 0x6141bc80870492) (w 0x110c68741798d2a 0xdd46e98e2e8447 0x2447ea42498396 0x92416882cd0e7a)) (q (w 0xddc07c85b70123 0x24617880908493 0x3c0444c82f10491 0x1bc41bd80790db6) (w 0x1b6c3b781dd11a6 0x135a124ccc306f6 0x3d421a2c2871b0e 0xddc04843758782))) (q (q (w 0x1d142db8acb1122 0x1e437882490db6 0x24431587008123 0x1e412481dd10b2) (w 0x2461248bc70e8a 0x3c34784051c29 0x232035c07100d6 0xd8c0988f8d07c2)) (q (w 0x4ca038c0f90bb6 0xed4398408d8122 0x24628885150d9e 0x393c1ba83fd12c1) (w 0x3c841be43638c56 0x1c2046c08d0492 0x1eac046407186ee 0x394048408d9c5a)))) (q (q (q (w 0x86c0ca40919c9e 0x17c1dd83fa8437 0x225c5c6424988ee 0xc843738ef886f3) (w 0x24f436b85028777 0x2b2c1f0c377182a 0x1bc43a2889105e2 0x1b6c78088630b6e)) (q (w 0x1dba202c079011a 0x183c69b44c586f6 0x144436786d70e7a 0x14c442880f90a2a) (w 0x3ed2281c5b70db6 0x140c1e9885108d6 0x1bfc2db876f16da 0x23438e86db080a))) (q (q (w 0x16dc07c83e0880b 0x1b6c378874505e2 0x101444c8079011a 0x330c046c40506fa) (w 0x13121f0c8631252 0x381a202c6ff0db6 0x3d5c0d5848b0076 0x2e2c104822b13da)) (q (w 0xe744ed8a0f080a 0x157c1dd898518ba 0x994315871d07c2 0xf8603c808d1f36) (w 0xf841be8cc31e5d 0x218c3a1885f011a 0x18d426d408d9c5a 0x23442c437d8bc6))))) (q (q (q (q (w 0x23642f8079123e 0x160434d81fd0cc1 0x19cc35686570e36 0xc5c18d83490e7a) (w 0x32dc4ff8f15071a 0x1e4315823d0276 0x218c2db885b0de2 0x3c4a7897487c3)) (q (w 0x1c741f0892a88d7 0x10941be885487c3 0x153c2e48a910a66 0x1a4c35686570e36) (w 0x4dc242847b0ce6 0xe3418b834912ce 0x13c438e89ff1b66 0x18ac11e837b07c2))) (q (q (w 0x24ac10a86f100f2 0x218c42d85b70e3a 0x1aea1f0c40506fb 0x381a202c85105f2) (w 0x2b7472480a90086 0x39e435186a91c22 0x38d42688bd513e2 0x157c315817311d6)) (q (w 0x21742458483090a 0x10142e485cd08a2 0x214a262c55f10a6 0x101604683e1080a) (w 0x38d41b581111899 0x18ac42e817311d6 0x131442984050abe 0xf841be808d00f2)))) (q (q (q (w 0x1aa443f43e18b6e 0x12142af880b09ae 0x178c31d44c58c56 0x3a9c73c83950cae) (w 0x121424188551522 0x1c742e485cd08a2 0xdf41f0855f09e2 0x38d425a84c489b7)) (q (w 0x318c73c44c588f6 0x318c35545039d4e 0x140c548845b1da6 0x3c145a582b88a07) (w 0x1a545ea81930072 0x17a46cb863502d2 0x59428142b9854e 0xfa4681853104ee))) (q (q (w 0x18ac278871d0db6 0x64a281c5e300f2 0x19cc34a87fd16ee 0x140c42a85e91b2e) (w 0x4ec429836b026a 0x136c2e28405054e 0x1e4315808d07c2 0x20fa26dc37d0abe)) (q (w 0x122c26288550572 0x11cc242847b0906 0xdf4315855f09b6 0x16dc1f0840500f2) (w 0x17c0d442b990b6 0xb4033437d873a 0x19e428886310a6 0x1e21f0c6391115))))))) (q (q (q (q (q (q (w 0x214415c85a500e2 0x1eaa202c08d0b36 0x18ac42e88530302 0xae420280790ea2) (w 0x131613989c28303 0xd3c06680d30209 0x8f41978e991a66 0x18ac2b68f07172a)) (q (w 0x140e3a8885289b7 0x1e442a886309b6 0x136e15c84050e86 0x3c01280271095) (w 0x1774220840d008e 0x131c6b3842505de 0x379c04e87510a2a 0x136c28f83d30216))) (q (q (w 0x1b6c20282a70302 0xae42d2808d00f2 0x27fc3a188f6804b 0xae4012813510a6) (w 0x9415c814500f2 0x247c42c402590be 0x3bea04ec079004a 0x383c3f1410b9ee2)) (q (w 0x27c41cf858f136a 0x2a1c4f4801f084e 0x227409384d1072a 0x157c47385e3100e) (w 0x237c30d86250c5e 0x1c19f84b303ba 0x9404e88d7012e 0x2e1a012c079011a)))) (q (q (q (w 0x9442b408d8ac6 0x9942868818804b 0x5160a58e06813b 0x13f2027c04f0435) (w 0x3e0c500870b0856 0x284432d86c10dca 0x6aa0c0c23d065a 0xabc76e421b8716)) (q (w 0x39a4016838c8573 0xe2e3538024865b 0xe2a202c90d0049 0x2f3444d442b9c5a) (w 0xfcc51344419126 0x6ac5b38e79002a 0x11441028a91034e 0x329c7b985c906ba))) (q (q (w 0x2ecc428802d0b9a 0x1e401286a10e3a 0xe2c21584f10abe 0xe3c4038b4087e7) (w 0x18943178441005a 0x1e437f802507e6 0x12521f9c38b0856 0x3d3c2f18a5d079e)) (q (w 0x18bc44d88930d12 0x9403c88310c4a 0x1e43128b40879f 0xb41c78385100e) (w 0x1bfc1a483f3079e 0x26ba1c2c42b0716 0x10ac1c28899005a 0x1d3c01243858716))))) (q (q (q (q (w 0xe141f9c853079f 0x358c29c870a870b 0x13242e6442b8abe 0x10ac1bf8f730b92) (w 0xd2c1d687c1103e 0x329a1bfc55f069e 0xe2c2af837f0276 0xdfe01286a1070a)) (q (w 0xec4b043ad880a 0x110662e8f9b080b 0x18bc51c82811101 0x283c22081ab034a) (w 0xeec62e8985073a 0xeee2af8f9b04ca 0x1df43d48fd70a19 0x1b9c40f8823144e))) (q (q (w 0x1c2c51d8f710d86 0x32043838d630856 0x27e440544418abe 0x17424744518abe) (w 0x4443b988271ee6 0x20044118451019a 0x5443cf87a70f52 0x157c61781a70356)) (q (w 0x135a02ec44105ea 0xad2220cf0d1ee2 0x172136c26d0152 0x1762af84410776) (w 0xd6c3e780cd0ee9 0x1c2c0f081a702e2 0x7142af84411902 0x38c2ce41718386)))) (q (q (q (w 0x5c2071c39f082e 0x289a02ec05d066e 0x71c6b1870b003e 0x24c53241718abe) (w 0x208c22881170222 0x5443d387a91002 0x24e317855f0346 0x157c4058a2709ad)) (q (w 0x134451382fc822f 0x9b42028fbf056a 0x82c04981a5022e 0xeec2af8c2f1716) (w 0x174317817105ea 0x207c06984508127 0x5c0d241178efa 0x4c45a41a38042))) (q (q (w 0x45c0b581a309ae 0x157c0b882f50126 0xd6a049c05d0c5e 0x10c41cf87db0f9a) (w 0x157c38e8d630e16 0x38a08bc0790c5e 0x1f3c3ea87dd101e 0x78c73c890b06b6)) (q (w 0x13c42af871d022e 0x70c0e280790c5e 0x71c00f8d6281c7 0x202c00f890a822f) (w 0x24c071811703c6 0x1a8438e84f100ba 0xdfc1c28079004a 0x3dca02ec3ad0abe)))))) (q (q (q (q (q (w 0xbf431f87710222 0x5c46178a271b9a 0x157c01286a10e3a 0x3f400f80070c5e) (w 0x18fa049c079150e 0x13fc06f83c90d86 0x1fac58b839f136a 0x1f3c3e987d10fba)) (q (w 0x24c0e281c306b6 0x3f4312862f003e 0x216400384b3150e 0x1c741bf83ad00ba) (w 0x1d3442d838500f2 0x1d3c429405d804a 0xc5409d838c8127 0x1741c3832f004a))) (q (q (w 0x366a02ec3cf10a6 0xadc33983b501ca 0x37e0b98a351756 0x38e71e897d0a1d) (w 0x1c0a07ec2651309 0x17208bc70703c6 0x21f202ec0250e9a 0x3dcc2e6848f08ea)) (q (w 0x200440f842b0706 0x2ecc3df877d0f82 0x89c118885b0abe 0x1e411d80250d42) (w 0x1761f9838b00ba 0x17203cc2fd0561 0x17642b80250e9a 0x25c432b84dd19b9)))) (q (q (q (w 0x14d45288389062e 0x1b6c4eb85cd0a9e 0x85424286f10dfe 0x214442e885f0d22) (w 0x218c10a8c7a82e3 0x2f420b8c85f02e2 0x36f46d641a38fc2 0x216c0b88854834b)) (q (w 0x146c487417190a6 0x17436d876f038f 0xc9c0a6417182e2 0x53642f80c9196e) (w 0xfd41da83d10a2d 0x12fc0a68bcf072a 0x17342a789d70a6a 0x23020a6c85f090a))) (q (q (w 0xe5407c8bcf1022 0x153c0a6844d1872 0x215424286db0b9a 0x1a440ab805d10be) (w 0x53409a866c829b 0x1b6c3b785b70de2 0x2214429885b02e2 0xe920a6c05d02e2)) (q (w 0x14c28b4157865e 0x1b843c041719cfe 0x214449083490e7a 0x39428c84bf0652) (w 0x1740be84691a3a 0x1c1a0f0c74310c6 0x165c19483111b6e 0x784567885d10c6))))) (q (q (q (q (w 0xed428c8d1d097e 0x214c02e817d0e86 0x146425f8a430d22 0xcbc0d841e180ba) (w 0x215442f885d07ea 0x13a42a788630d22 0x18243848aa9072a 0x82e02e8519097e)) (q (w 0x2b3c13882d703e9 0x784105885283eb 0x5340be83b50e86 0x82e35c81e180ba) (w 0xbd6517895f093d 0x2a3417a80c9179d 0x1745198311072a 0x4c217ac54f090a))) (q (q (w 0xf8c02a82f51322 0x121442e83b5131a 0x153c5e7405590aa 0x26dc1d880c913d6) (w 0x3c0bb8379078a 0xbf60788a0f1242 0x1541e180e501ee 0x9941fe848506d6)) (q (w 0x215442f885b10ba 0xdec02e871d10a2 0x156105869103c2 0x17ac5a381b5039d) (w 0x1c1c32b8135062e 0x2fe41ca87030b9a 0x28cc18882f50e7a 0xdac24283b508d2)))) (q (q (q (w 0xf0c07282fc836b 0xff42428cf5036a 0x215442f885b10ba 0x82c02a885104ca) (w 0xdec02e84bf0e3a 0x7843a8869103c2 0x12fc1f18fb480ab 0x17402a81e11452)) (q (w 0xb341f28e94836b 0x28cc39e83950da2 0x107c25f83b508d2 0x216c0da8fb50846) (w 0x215416d8367097e 0x1540f0874510be 0x7843a8869100ba 0x91c1b5887a80ab))) (q (q (w 0x12c0db41b58406 0x6da025c3e31cfe 0x12c28b8171008e 0xdac019873c8097) (w 0x121c1c8883f00de 0x3c0ac8847054a 0x6d4025870911ca 0x1c747b2805d097e)) (q (w 0x216c242885d05c2 0x11c2019c85510be 0x8941288e0d04be 0x14c0268047036e) (w 0x17425f83db0a2e 0x2d6a023c2e10d22 0x1c24472800f180e 0x17442d8033008e)))))))) (q (q (q (q (q (q (q (w 0x217c42a82e10e8a 0x7843a881e100aa 0x1c245eb8a328067 0x159c7f34047876a) (w 0x1ae442f885110ba 0x216c02e8579029a 0x2214019805d0af2 0x33840d7805d0066)) (q (w 0x17425f80330a36 0xc9c3f68dfa8067 0xe5410a8c390796 0x13c467880c9179e) (w 0x1792025c85b090a 0x214c242804b0a9e 0x216c42a885f10a2 0xcc5d2805d0bea))) (q (q (w 0x4ec0ab404d80ba 0x216c02ac85300a7 0x1094335803680df 0x23fc65580c3130e) (w 0x221c3b785e30de2 0x1b6c026861b0bc6 0x13602e8033097e 0x32ac01b80c30a99)) (q (w 0x30e32b807b0bc6 0x53635586731d71 0x178c2f584e1172d 0x195c061807b0f42) (w 0x215424284bf029a 0x17ba061c05d174a 0x1ec7dd8bcf142a 0x109403d8037088e)))) (q (q (q (w 0xcc06186cd0dee 0x1e1a061c85f00ba 0x2484507834902d2 0x1a4c1ec851701ca) (w 0x30c0a6c05d097e 0x216c019804d10a2 0x1740198ba50aaa 0x1743d08276809b)) (q (w 0x17402680330a32 0xb4c1ef897a809b 0x30e0c48acf0a2e 0x1dbc01981630099) (w 0x1e8406141578db6 0xcc25f815706ce 0x2b3a061c05d009a 0xcc0618d1d0f42))) (q (q (w 0x2a42026c05d009a 0x32dc1ca85351da6 0x8545e789d70b9a 0x214c2428e450e12) (w 0x23fc42d885510be 0x2e9425f871d09e2 0x30e02e804d0066 0x30c431805310b5)) (q (w 0x54c15140c390a6 0x33d41b8862d0e12 0xacc131876f0baa 0x4dc28b834901ca) (w 0x2144061869307b2 0x13401984bf0db6 0x26640e740c380ba 0x173409a836b02f2))))) (q (q (q (q (w 0x121417085670802 0x215438e8f6510be 0x1740198ba5009a 0x7d2061c0c310b6) (w 0x3f6c41d800f01b6 0x4de0c482d701f6 0x14643048ac704f9 0x62c7114153897e)) (q (w 0x32ac13a800f02af 0x221c2f78fbb0dee 0x186c3d0815b0bc6 0x13409b81530186) (w 0xce02e84bf0066 0xcc3a780550d4d 0x287c75d404d90b6 0x1d3402640c3838a))) (q (q (w 0x307439840338066 0x1bc4428885d1c9e 0x2bf402e84bf10c6 0x1b6c3b7404d8066) (w 0x20a209bc04d0dfe 0x121413689ed06f2 0xd8c0b98e4706ea 0x3f442f885d10aa)) (q (w 0x1c74278885115fa 0x4dc42d837b0066 0x24442e404d809a 0x33840cb8d7310a2) (w 0x17425f804d0a36 0x12c429404d8066 0x2d140a688ff0bea 0xcc02e804d174a)))) (q (q (q (w 0x2e94428886310aa 0x217c35c804d00ba 0x1efc124877e8097 0x3045ca8ae50196) (w 0x27b419a856712a2 0x2d1407e83fd090a 0x2154019805d174a 0x1745d288510096)) (q (w 0x12e42d885f009a 0x1bc42428f6f1a29 0xcc431885510a6 0x1ae40198b450096) (w 0x71c431404d90be 0x13442d413780ba 0x3c24548404d826e 0x171432c86e50342))) (q (q (w 0x159c06087070a76 0x3ed41da8a0d066a 0x12fc38e8855090a 0xcc5a2805d09e2) (w 0x221442f804b009a 0x12e42d804b00ba 0x14c049404d8d4e 0x12e42d804d0096)) (q (w 0x8f410a80dd12cd 0x1bc442f892b090a 0xcc317871d10c6 0x6ba026c8550d4e) (w 0x13406ec51b19c2 0x136025805d097e 0xdac06f413780aa 0x4942b38b951716)))))) (q (q (q (q (q (w 0xcc375837b0e3a 0x89412a40df890a 0x3ef402d8449014a 0x21c2a28a0d0b0a) (w 0x145c098812d076a 0x2e2a052c36b090a 0x3c008818f08ce 0x11a008c0e501e2)) (q (w 0x39140088517014a 0x31ec09a8567172a 0x20fc37580df10ba 0x214442f84851172) (w 0x1bfc02e84bf0e3a 0xdec0198b45009a 0x4642a804b026e 0x46008874f026d))) (q (q (w 0x47a023c4bf01b9 0x9c409b82d51056 0x17402580470022 0x11e3d5801190b6) (w 0x2b1c5188ef71dad 0x146425f885d10a6 0x2443a8805d0022 0x4428c804710a2)) (q (w 0x11e019862f00ba 0xbbc42e88330e61 0xed456388510db6 0x13a42b98cd7084a) (w 0x14640be86090e12 0x443178047097e 0x443a8805d0066 0x174008857910aa)))) (q (q (q (w 0x16dc008805d088a 0x218c67988548023 0x11e02c88548067 0x1cc21d873b09d1) (w 0xf4c4a284110816 0x12e1d1851b097e 0x287a026cc0d13ad 0x2342048c28b1ade)) (q (w 0x158442b40a58ac2 0x37e008886481bb 0x3543bd881305d5 0x164c3718090823f) (w 0x408f40918b1a 0x1e9c52085bd0a82 0x164c1f787f1181e 0x215c52a80df0b1a))) (q (q (w 0x254358411f90aa 0xd5c104872a812b 0x23c1cb8b4c826f 0x3b1c35887c31aae) (w 0xf2a0a6c35506ae 0x20bc28483970fda 0x532048cfd90122 0x17142c680310e46)) (q (w 0x284a0a6cfd9090a 0x3f642e080310122 0x1c8c04a409190be 0x35474340958692) (w 0x16ec36d80f90a62 0x47c2df88510b12 0x4cc755885282a7 0x4ec2b085c5090a))))) (q (q (q (q (w 0x54e42a8153023e 0x54a0acc13b023d 0x7aa0b1c11f0b86 0xc426b84b50662) (w 0x3f6406a89cf1e26 0x24422940319146 0x58c0188855029a 0x54c08f84f101be)) (q (w 0x6e2018c85702b2 0x95c22c83dd0366 0x17ba048c5e305b6 0x135c4b28395028e) (w 0x1a442f1856101aa 0x198c2eb411f8c36 0x158406a8e2d068a 0x51c37d414d8c36))) (q (q (w 0x47c0a6886316e6 0x54c06f8a7d04ca 0x104a018c8570062 0x23cc4768dc506ea) (w 0x29646180a501aa 0x12d418f839707ad 0xbac26b8fd90d82 0x3542b08f59139e)) (q (w 0x25aa06fc0a5090a 0x12d418f83970932 0xbac26b8dc50d82 0x3547ac89cf1fb2) (w 0x29406f88e70ac2 0x1b140ba860081bf 0x273c51b8675023f 0x37c3ca88bd1176)))) (q (q (q (w 0x4401884f1014a 0x34546e58e68814b 0x12dc18f83d681bf 0x3f6417586c1096a) (w 0x158406a8f59139e 0x29443285f5090a 0x217c008803109e2 0x1afc08e40a590aa)) (q (w 0x476752867f0772 0x53602f81750351 0x29478088370265 0x19f41158f56814b) (w 0x1f841d0845682a7 0x3a8c410814b143e 0x1b8c0e28ebb1376 0x21820acc5530ac6))) (q (q (w 0xb7c64e416385be 0x187c42a417184b2 0x326c3c6417590ba 0x32b40bcc73b1022) (w 0x5f625f851d1822 0x153c430800b01ba 0x65e03d85ec831f 0x31e2a78409018d)) (q (w 0x5f20d0cb0510bd 0x3ebc434417d8016 0x3410c41b386a2 0x16dc03841b58016) (w 0x19340ae85d880e3 0x71e16f88d8836f 0x1cb20e7c17d10ad 0x3d8a0f0c3270ea6))))))) (q (q (q (q (q (q (w 0xb7c517889901f2 0x218c0f08a2f1132 0x35410a856d064e 0x7ae3aa886283c3) (w 0x153c0e7856d03c2 0x2b34161418f831e 0x63c43041cf87a6 0x7863ff84e8831f)) (q (w 0x3720fac14716e5 0x2362063c85b018e 0xccc478420b875e 0x8be11786b08433) (w 0x3a063c0c710c1 0x12fc72282478f42 0x38644708aa284ab 0x13a40f088110a2a))) (q (q (w 0x12fc2dd854f195a 0x15b446685190af2 0x63c457875d11ea 0x168c148425f818e) (w 0x23342a782778b3e 0x22bc3ae88f50ada 0x97e063825f031e 0xf640078d510c9d)) (q (w 0x11741ee8fdb0c26 0x9f603d85e30312 0x97a148c3b90b31 0x7aa166c0c70ec6) (w 0x153c0be88a50ada 0x31c12f818f059a 0x5f62b68856818f 0x10540138aa50be5)))) (q (q (q (w 0x11cc35840278756 0x9e290864b004e 0xd5c1038ddd041d 0x81e0788516831f) (w 0x1eea0aac07302a9 0x287a107c3210666 0x135c38184b5072e 0x13c169425f89a6)) (q (w 0x13e4c68fb50dae 0xb3628f892515b1 0x1bb4198831f1995 0x99406a8f13050e) (w 0x333c6978f8e85a7 0x13c09842d5897e 0xbae1938a18809f 0xbbe42a8a0310bd))) (q (q (w 0x1b7417782bb118d 0x31c15dcdd1042a 0xbbe43085210a3a 0xbd61778a7d10c5) (w 0xbd44638ca111c5 0xbbc43085210a3a 0x4944b542ef90ca 0x26f424289d30642)) (q (w 0x196c2c686e31d4a 0x21742428b051712 0xbd41ba8bf485eb 0xbd658289bd181e) (w 0x6aa027c0f9009d 0x214a095c16f0256 0x14843a2885f116e 0x13c40998ba082df))))) (q (q (q (q (w 0x3b4727413382de 0x282c02f87750f1e 0x216c099885482df 0x2184063852105de) (w 0xd9407c810e8267 0x4cc1058860821f 0x58c0d988508417 0x214c0ba813311b2)) (q (w 0x217442f88650416 0x21820b1c8610016 0x82e0b181b38e7e 0x37fa177c439001d) (w 0x3eec5b88ccf19ca 0x32421c84eb19ae 0xbf643184bf0a56 0xca417e8e2b10ad))) (q (q (w 0x152c06388d91292 0x2184005813302c6 0x43a0b1c20b10c6 0x3e416a410f85ba) (w 0x1d5c4298f3710a2 0x82e7ba800b10ba 0x2c42e883d1399 0x43e005810e85ab)) (q (w 0x214c0d08c9919f5 0x196c16a8851021e 0x2e0c43289bd1712 0x217c242800b10ba) (w 0xb1a087c20b10c6 0x43c005854b05fa 0x16ec15d410f8416 0xbd442e41a1821e)))) (q (q (q (w 0x35c0b7420b890a 0x1d2c429852b019e 0x219442e84f102e6 0x1c206bc00b0416) (w 0x1d2c038c6ef026a 0x82c43280d710a2 0x43c42b81a110c6 0x31c0b18b8310be)) (q (w 0x215409988610016 0x43e222885081af 0x266a099cce910a1 0x58e732857b04ee) (w 0x5be2d18cd104ed 0x3f842bd895d10c5 0x219426f885b02de 0x218406b80c710b6))) (q (q (w 0x218406b8d708343 0x218c1948e2a8417 0x215c0f988530416 0x218406b80c70342) (w 0x1d2406b885a8343 0x1daa06bc8610342 0x22920d0cdd11036 0x1d5443185791942)) (q (w 0xb7c55b41f38ec6 0x1d8c0f988b28417 0x118c7e041a18342 0x29a447f8fd31846) (w 0x12fc4a983a71936 0x1b7467841f38a46 0x218406b825903e6 0x1dac43080d70342)))))) (q (q (q (q (q (w 0x218406b81a106f6 0x5c60b8885083e7 0x7ce0f980d710c2 0x2282147c28f10c9) (w 0x218c14783430416 0x31c0d081f30eaa 0x217c06b88610016 0x5a412781548343)) (q (w 0x39415a84ab0ce2 0x1b4c2f98511087a 0x5741d58415079a 0x3c0398cd5036e) (w 0x1d242db895905ce 0x99429182590e7e 0x1ce43080d70342 0x25640aac2e7001d))) (q (q (w 0x1cc0b841a18b6e 0x2182039c86101ae 0x2d544de417193a2 0x1f046d0858d181a) (w 0x261470983550f7e 0x217443286211c8e 0x99442f88610016 0x6620b8c17100e6)) (q (w 0x5c442d8c9f0ec6 0xa9c06b807310c2 0x214416e8c9e82e3 0x12944e241b790a6) (w 0x148c1d58027052e 0x6da013c64b0c42 0x5c606b886102e2 0x1a620dbc37b0d3d)))) (q (q (q (w 0x367c24041f386f6 0x1c9c1a4820b8cea 0x25fa147c6750c42 0xe341a486750d7e) (w 0x854147823d0c42 0x16ec291861101f2 0x35c039885f03e6 0x7ce432817110c2)) (q (w 0x2b3c4a589571869 0x217433a837b004e 0x6dc42d88510016 0x218406b807302e2) (w 0x14ac431402783e6 0x232c06a88df0eaa 0x31c01388df0af2 0x7cc43080d702e2))) (q (q (w 0x1cfc038402790ca 0xdec0058c9f0332 0x35c0398027058e 0x1d84429402790c2) (w 0x1ce430802700e3 0x31c43287530609 0x1d1c039802710c2 0xd7a013c02710c2)) (q (w 0x3fc30981cb0d2e 0x1ce2f1807b0312 0x195c063c5e3032d 0xb3c5d1845c81af) (w 0x35b20b8c2db0312 0x1b9c60541978312 0x1a4c78b419992d6 0x72e1da8a22836f))))) (q (q (q (q (w 0x7042f682030ce1 0xa0c41c828683e7 0x217c52788548407 0x22ac52788a2850f) (w 0xa1c42e428f915a 0x9c42c88650016 0x22ca143c85b10c2 0x6cc143428f851e)) (q (w 0xa5e01388588367 0x1d2c43182bd10a5 0x217c0d9828710c2 0xa1e69581b08367) (w 0x6ce42d81b310a9 0x218c72682eb10c9 0xb1443042bb90a2 0x8ac24842bb8576))) (q (q (w 0x1dc55a42c596ba 0x218419f83e91262 0x215c71086de80ef 0x218419f807710be) (w 0x1dc09d89d080ef 0xa5c0d988610576 0x18446c4886480ef 0xaee430885f058e)) (q (w 0x108422386d3006d 0x4544ce84ef083e 0x1bfc1d389510192 0xfa4498885704b2) (w 0x217a08aca6310c2 0x6cc15d8115140a 0x218208ac29700ee 0x217c6c48865058e)))) (q (q (q (w 0x218408a813b0c22 0x1c1203bc077052e 0x1dc42d41158d82 0xb7c29388d880ef) (w 0x1dc3b188608367 0x19d42468cfa84b3 0x96612c8852852f 0x218215dc76310a5)) (q (w 0x4cc30841eb83d6 0xb563a488648267 0x17f442b41338266 0x218409981ea85bb) (w 0xb72099c25900ee 0x9c42c88610366 0x15bc6f78b048367 0xd4c38c89d30432))) (q (q (w 0xc9c67d89ff069a 0x9c42c886105aa 0x7ac0d988610c22 0x217c12c80770266) (w 0x4ce15d886080ef 0x10920d9c54f03d9 0x26da05aca69016a 0x1d8c45541eb829e)) (q (w 0xd3462442598016 0x2c12c88dc8577 0x1dc038886084b3 0x1dc12e886085bb) (w 0x9c42c82dd0d6e 0x9e43080770e8e 0x216c430875f00ed 0xca41724027804e))))))))) (q (q (q (q (q (q (q (q (w 0x976023885680ef 0xfc0ea80a71c11 0x2d3451986b304aa 0x17b41ca86571e8e) (w 0x121403d85e30bde 0x155442f885d10b6 0x9941f486db0a5e 0xfe01389b7028e)) (q (w 0x178c2ac88ff09d1 0x12fc42e886300f6 0xa14064803f10b2 0x35c742403f84ca) (w 0x51c053c85d10ca 0xfe01f80d7936e 0x133401f80a70c85 0xfe01389b7028e))) (q (q (w 0x19ec10786430795 0xe543f284d90cfa 0x17bc3cf87a30cae 0x225c0a3814f0bda) (w 0x178c03d8027090a 0x4640ce40a790ba 0x133405389650233 0x217c1fe848510ca)) (q (w 0x9c1f4855510b6 0x13667c804c814f 0x63e1328209031d 0x216201fc0a7007d) (w 0x216c42b8007014a 0xfa4013803f0aaa 0x8246de8e0c807f 0x3e42053c0270c46)))) (q (q (q (w 0xff4781419d83ae 0x7ac08c87bb0f46 0x3b1c3dd87a307fa 0x19d40538cc1090a) (w 0x188c42f885b10ca 0x1c9201fc027007e 0x9f2053c67b0b26 0xf2a039c07305b6)) (q (w 0xbc2c987ed085e 0x5a41648fd4805f 0x3e458e82d10b12 0x46633a836516c6) (w 0x138c57580f910b1 0x216c4a1885306ca 0xfc428818910ca 0x17342c8802e83af))) (q (q (w 0xbe24289d70f36 0x217c42e81d70276 0x21941f4855510b6 0x46442941d7804e) (w 0x13208cc8511286 0x46475687bf0276 0x19d428588591d8e 0x219424281d7149e)) (q (w 0xfc2aa885f10b6 0x33da01fc02707d2 0xe545238bcf016e 0x262026c33b03a2) (w 0x43205bc22b1d66 0x50404a869d196e 0xc5c44b823f107e 0x164c2c68153145e))))) (q (q (q (q (w 0x1b6c17689d7090a 0x9c317885107fa 0x174c0728c00821b 0xf2c1da87e90a2e) (w 0x3245e783951466 0xefc42c84bf021a 0x214c2c9858d0b12 0x17342a7862f005e)) (q (w 0x99401389d7090a 0x29442b402f90a2 0x32479f40a5804e 0x30345e787791e16) (w 0xe5402f8061181e 0xed451983fb0166 0x16242a7802f1f6a 0x54c24289d70b9a))) (q (q (w 0x9c31780a5097e 0x218c1df885907d2 0xf2c7778a9c805f 0x1fb43e0858d012a) (w 0xc7c42989a11fb2 0x54c3cb85c31e16 0xbc09a8863077e 0xc5c4b286db05da)) (q (w 0x12144288a2f112e 0x1a72086c0270c5e 0x369c3f987fb1cb6 0x5242c687bf0f82) (w 0x41c4db89a10606 0x54c08881130196 0x294266810d04ca 0x218c1f483bf10b2)))) (q (q (q (w 0x9c3178851005e 0x28cc47f804c821b 0xed41ec80870626 0x12fc28b8131025a) (w 0x51c7d9404d8bc6 0x16d44d084251c06 0x178c02685890b5e 0x323c4298365026a)) (q (w 0x18bc052885f0f2e 0x218c07c83e9004e 0xbc086803f10b6 0x219443183bf10b2) (w 0x217442f803f10b6 0xbe42d886514fa 0x9b40a089e5145d 0x391c0b983630692))) (q (q (w 0x293c36d885105da 0x89431789dd10a6 0x13601386751eae 0x26842e5819b1c05) (w 0x50402785891dce 0x21647ab85f5090a 0x1341b283e9149e 0x277442986750ffa)) (q (w 0x18bc42d8865005e 0xbe42f8027007e 0xfe1e582ff0fdd 0x1364af8aed1439) (w 0x217a043c4b91b8d 0x4442c864318f6 0x9c0178025099a 0xdbc428410d90b6)))))) (q (q (q (q (q (w 0x1334321885b087e 0xbc0088859004a 0x214c42e802707d2 0xbea086c10d042a) (w 0x159c47e86e10456 0x37ca08cc335132a 0xedc5e8412d8aa6 0x214c1b581188337)) (q (w 0x4442c84850c86 0x4340298027099a 0x1334321885b10be 0xbc0088859004a) (w 0x43601383e90aaa 0x5e1fd801713cd 0x1040cf80651c15 0x19e45d8808f0c06))) (q (q (w 0x1aac35986bf1c4e 0x19640468d5f143a 0x21cc1fd80170ac6 0x4b40868233077a) (w 0x216c42c84850c86 0x44266855510be 0xfa4013802f004a 0x96162896a802f)) (q (w 0x11dc23f80b918d5 0x18a428587931372 0x3db42c38288805f 0x1ba41484041804e) (w 0x19d41a88f3d1db6 0x17fc0228600811b 0x19d40ce8040808b 0x12e41f684fc8083)))) (q (q (q (w 0x100c12785b2811f 0x38dc00680510982 0x288c4248f6b0d26 0x178c3d0807b0f66) (w 0x3914007400d8312 0x6e0c8801a80a3 0x2b544b58739167d 0x77c57a825315f6)) (q (w 0x9c4af83bd0c46 0x4076830e8173 0x1cc42840038006 0x146425f878080e7) (w 0xcd406b410d866a 0x1cc00b8bb70e3a 0xab41f4885d0e3a 0x1ba419c4073802e))) (q (q (w 0x26e40c781371e12 0x41c1c440d793fa 0x3b3c18c8303145e 0xd44337869d01ae) (w 0x3fa06bc2651362 0x1ecc05f853d1b6a 0x51c0c485e300f6 0x44142828904c6)) (q (w 0x214c4318327004e 0x111436e885d00e6 0x5c2dd80d710a2 0x1cc42983e90aaa) (w 0x2164008886510be 0x35403b40bf804e 0x214403d844510ae 0x4443280bf103a))))) (q (q (q (q (w 0x214c42e801710b2 0x2ba03bc02700e6 0x284442886590396 0x207474281d9069a) (w 0x217c42e824d0dc6 0x1dc1df88630652 0x35da057c07310a6 0x3cd433881d3000a)) (q (w 0x31c2f786570886 0x51c00e85e300f6 0x9945188e89048a 0xefc431832910ba) (w 0x19cc686883e800b 0x217c1f487b3001a 0x2bc432800510a2 0x1dc278809710ae))) (q (q (w 0x5c42e807310a6 0x1601383e90aaa 0x1efc635880f0119 0x994620835107d6) (w 0x2edc4298ead0b76 0x19d41f48555002e 0x9c42c801110ca 0x265a006c00510be)) (q (w 0x11200ece65159e 0x19d436186c71372 0x3ab42dd8041197e 0x19d42aa8bb710a6) (w 0x217c013801110ca 0x214400e885701aa 0x216400b8863001a 0x432006c3e9000a)))) (q (q (q (w 0x9c00888650dc6 0x19744678a2e8083 0x1eec020885717ea 0x99450d8cc11856) (w 0x2c1476880170b76 0xfa42aa86e3151a 0x216400888650cea 0x292a020c85f004e)) (q (w 0x1bfc0208851088a 0x1442c8017001a 0x21444a183f8801b 0xfa42aa82970ed2) (w 0x217c30e8643077a 0x1ce0068027000a 0x83203bc751002d 0x3bc403b88530652))) (q (q (w 0x155400b85bb04ca 0x187432183bd07d2 0x34013800510be 0x5a03bc07310ca) (w 0x23603988650a06 0x257c1428e831ca1 0x7c01d8f98815f 0x19dc76983fb1576)) (q (w 0xee1de8dc708ee 0xec74886a31b81 0x2dfc05780c90077 0x31446af87070a9e) (w 0xca42d58311151a 0x1dc4288597011a 0xfa42aa80170b76 0x18743218857077a))))))) (q (q (q (q (q (q (w 0x34013800510be 0x2eda002c07310ca 0x2b1c77b8ed714f2 0x3944cb400d897e) (w 0x214c40e8d0910c6 0x219442e8265001a 0x3628c80270022 0x4443283271a09)) (q (w 0x2edc429823d004e 0x1ce42f8005002e 0xc9c03bcec91d31 0x1b7407c800510be) (w 0x9c36d800505e2 0x214400b8853088a 0x1ce00b8bb700e6 0x350c25a82491aad))) (q (q (w 0x1fe427386cb122a 0x25944af820f0f22 0x9943718a8d145e 0x2367cd8d030b52) (w 0x9240d482810959 0xd543bf839d00be 0x2340678121105e 0x3442b8d031f36)) (q (w 0xfa42aa80170b52 0x4443286e3151a 0x9c002885900e6 0x32b4387400d90be) (w 0x12fc5638ef704ee 0x344288a4b0a32 0x5c42c80730dfe 0x1684389400d90ba)))) (q (q (q (w 0x1e1425d80e700e7 0x3a144db86590296 0x98419a86e304ca 0x1442f8851055a) (w 0x341df8863002e 0x2dc6f78b64811b 0x1b8c54683730b9e 0x12ec03940af804e)) (q (w 0xe5473a85371f32 0x195c32c85e30be2 0x3aec50e81470296 0x2bc133895f1d46) (w 0xfa42aa82610dc6 0x218c42e800510be 0xdec013800d077e 0x5c156808d054e))) (q (q (w 0xd4c1a6863680e7 0x32c0f4408d84c2 0x3a24518834b069e 0x3bc0a383e6815f) (w 0x28b403b82890cae 0x21c28040778652 0x15241f88f9909fe 0x11dc23f82050356)) (q (w 0x39a47f480df06ba 0x21e013823d1ee2 0x1dc04381131439 0x23405788510036) (w 0x1bbc73483490bc6 0x1b6c039885305e2 0x217c1f485550b76 0xefc431885d000a))))) (q (q (q (q (w 0x5c006809710ae 0x256c330400d804e 0xbc42dd802f01f2 0x214411e8b1f0db6) (w 0x345423f8ead1e6e 0x216400888650cea 0x214c1f48555001a 0x9c0028017176e)) (q (w 0x1874321401b90be 0x3442f80270036 0x20fc0a1804e8037 0x165c58288b90b12) (w 0x104008885110ca 0x217c1f4801710b2 0x9c00685f5000a 0xcd46b5402f8036))) (q (q (w 0x19dc35f86c511f6 0x5cc5248b791b9a 0xfa42aa82650612 0x217c00d85f5000a) (w 0x3401783bd004e 0x1ce405487d68083 0x19d467d89031576 0x18741308af50172)) (q (w 0xea027c3bd004e 0x1c14064854f16fe 0x357c19a87bd0e0e 0x16ec2d58311151a) (w 0x187442b83bd002e 0xbc02788650b2e 0x217c002800d0036 0x214401383e90aaa)))) (q (q (q (w 0xb3c04840058082 0x106c793400d8312 0x1a0a00bc7f7097a 0x10d415d401b8e5e) (w 0x15ec0bc402f9346 0x2e2a01dc5191cca 0x9c7238e491b7a 0x303443c87f08083)) (q (w 0x53a027ccf916d2 0x1e443d187af0006 0x218c37186ed041e 0x25940a38b73145e) (w 0x44432885d000a 0x2144132802710b2 0x217442c8853001a 0x2dcc4314003800a))) (q (q (w 0x259408d8073828e 0x344288003000a 0x219442e800510a6 0xe01388590022) (w 0x1efa03bc13b009d 0xa3403b86c31732 0x44432813b197e 0x1d640024087804e)) (q (w 0x234043885a811b 0x98c5ef4087881e 0xca42cb82850123 0x2a404388628153) (w 0x217467888510312 0x1ca043c8590006 0xc94002828915f6 0x219442e8003010e)))))) (q (q (q (q (q (w 0xe01388590022 0x1fe436580ad002d 0x74417987bb0392 0x1b7435084cd0cce) (w 0xc3768649104a 0x4fc006885104ca 0x1d6c43186e30bc6 0x44432800510ba)) (q (w 0x5e429802710b2 0x5c3ad811b10c5 0x14429800d10a2 0x2164008886510ba) (w 0x1dc2f0400d804e 0x1ce42d8017864e 0x216400888651672 0x9c00680030192))) (q (q (w 0x76401740878dba 0xc942618d04805f 0xb3c07c81968153 0x2b60e980a910a2) (w 0x3142001c0870005 0x9341a9834d1382 0x218c37183291346 0x3400286a10006)) (q (w 0x9c42c801110ca 0x44432800d015a 0x2174002802710b2 0x5c463689168007) (w 0x6241b281bf0596 0x95c16788511286 0x6c1fb400d90a6 0x1b2c18784f709ea)))) (q (q (q (w 0x1fe400085c7002a 0x25944af87bb1aee 0x1eb457f882504ca 0x637186ed0c92) (w 0x1cbc2e3801307ed 0x1a0c3dd8b170e22 0x1b8c3768bc3101a 0x6e3b2885a8027)) (q (w 0x209400080130b22 0x1a8437186ed0c92 0x214c1df8863059e 0x1442e84f1001a) (w 0x12000c00307d2 0x46c00040138126 0xfa4006801310ca 0x218c278885d000a))) (q (q (w 0x91a000c003077e 0x74c0cb80f501de 0x216c04b88571892 0xd3421a81890c2e) (w 0x268c74281d910a2 0xb3c350881d049a 0x218c194800510ba 0x9c0018001077e)) (q (w 0x4e3a6885a801b 0xefc431800500aa 0x2194001800106f6 0x284c4294001801a) (w 0x29f44324003800a 0x3601388590022 0x3442d87650009 0x219202ac00310a6))))) (q (q (q (q (w 0x1ce013801100e6 0x1cc01dc03b1671 0x1ce43180010bea 0x1cc018c03102f5) (w 0x216400283e910c6 0x2f4a039c02700aa 0x154c5fe896b0b7e 0x216a043c6e31d4a)) (q (w 0x3c942b54093888a 0x2144043809310ae 0x268c628843504b6 0x182c3718329010f) (w 0x14350805500e6 0x216400888650002 0x9e47b44055804e 0xa42ba407381e6))) (q (q (w 0x3c137815d0382 0x250c1b2865300e6 0xc199811b10a2 0x2194002885304ae) (w 0x74c01388590022 0x309c301402980aa 0x2f7c75281690fea 0xa0c13186c30d8e)) (q (w 0x2da406580d103aa 0x4ec4bc828d19f2 0x20540138623064a 0x17d401d885b03a6) (w 0x402a80a910a2 0x9c00888650052 0x141f4803110b2 0x1ec2018c02710b2)))) (q (q (q (w 0x268c7428afb03b6 0xa4192803110c6 0x2164008886500aa 0x20c4c44029804e) (w 0x2bd41de825303be 0x6a018c0270c46 0xee42889431086 0x1c32180050062)) (q (w 0x9c00086230052 0x214c0028b2310a6 0x1408d803a8063 0x1c321803110a6) (w 0xa401380010c46 0xc600288531646 0x2e43f88ed913b1 0x77c1298af51346))) (q (q (w 0xca40138623077a 0x158c7cf83f48077 0x14c018405588fa 0x188c01480070c86) (w 0x4c039c0270002 0x190c002803b10ca 0x43118029000e 0x272201dc031004e)) (q (w 0x2e2049c6e30402 0x1cc42d86f50e42 0x190c018803b0b62 0x43118029000e) (w 0x26da000c005004e 0x12014c00503ea 0x20dc00240318eb6 0x15dc3798a468077)))))))) (q (q (q (q (q (w 0x18c45b9803703e2 0x3e479886690bc6 0xa441f88510936 0xdec1788005027a) (w 0x18bc1f480a50db6 0x144a014c0270002 0xc9c01440738496 0xc046885b0053)) (q (w 0x217453e800390c6 0x2a6013801110ca 0x3bdc0f082771515 0x92c52584bf0a32) (w 0x1442e80030dfe 0x218a001c0a910b6 0x5c43240318062 0x140bd80270022))) (q (q (w 0x2164431803110a6 0x18bc0ac8a1c802f 0x29f400b4031804e 0x9c42c801110ca) (w 0x2a642980050036 0x2a4194860b010d 0x1b8c00180050d42 0x21640088865002e)) (q (w 0xa401d4003804e 0x218c42c808d10b6 0x5a42c48af6802f 0x3e41ac8d370e52) (w 0x1dfc3ea885110a6 0x32c13186c30d8e 0x3d6404e820301a2 0x5240a681c3038a)))) (q (q (q (w 0x12fc00888650006 0x9c000862f014a 0x2edc42d885907d2 0xa600b885d10a6) (w 0xa0c1a481690121 0xc944288387034e 0x444328f370462 0x524013862f10b2)) (q (w 0x217401480010006 0x165c5ef4017802e 0x264c428826302d2 0xc00b80fd130a) (w 0x18bc42c801110ca 0xfd2001c0270002 0x287c1ca87110e5e 0x195c21a855b0f8e))) (q (q (w 0x1a8419a8a9f1346 0x18bc00180070c86 0x217400280270002 0xa63a78004802f) (w 0x9a402f80611d15 0x70c1cc80fd1326 0x2194371801703f6 0x1c32188530052)) (q (w 0x9c000862f0006 0xc1c0178e84802f 0x190c0298016805f 0x9c000862f000e) (w 0x4e00280130006 0x21444c982631f89 0xa6c01781fb0692 0x4c43286e3060e))))) (q (q (q (w 0x5c1bd832905e2 0x190c00286a10db6 0x43178003000e 0xc43df4013804e) (w 0x9c31780070a7e 0x18c095896a802f 0x18bc129878b0186 0x94c3f88017004e)) (q (w 0x18bc0038af503be 0x222200bc3bd004e 0x1c6248bd11bbe 0x1f043f183bd004e) (w 0x208422781a2805f 0x2cc5bf89bb143e 0x18bc0038a1d1d76 0x1e2a018c3bd004e))) (w 0x5c1cc809300c6 0x1c57a81df04a6 0x5e1de80270c5e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4899381288),(1,5771960373),(2,16106725429),(3,66527433515093),(5,2040039),(6,68725987000373),(8,17114521721),(9,6845702197),(11,314474553042884138092301033513),(12,1315075283132653581),(13,16174817376),(14,1139534415213011127),(17,139102516093015),(18,21104009731682276560051684850843090985),(19,983093),(20,140200685150261),(21,16712081504),(22,100609676443681),(23,170159794762035861278715279953921977991212),(24,2535578530158308645515722473439273),(25,968391031631347784),(26,139104932798665),(27,8707908162163903733966),(30,139103723774005),(31,2109623164542644893753822012416018),(32,20937450559246197817931262079388688392),(34,2231322579063310783884993268908072),(35,16174981192),(37,574474001627558523517201195048),(38,7969952814323684827189),(39,1824027674583572512),(40,8523395679382683140228),(41,8389402689),(42,37782769222615993248432188),(43,7969930299079092658311),(44,16174981321),(46,17114497145),(50,257522661221307970811783872528),(51,9298023766404100423721),(52,79723788034088),(53,8191322753160126275721),(54,110510717607976),(55,15033958525),(56,16712081472),(57,9335137995815453909205),(58,70125113998062017532010536),(59,1824027674583572545),(60,4612172457768839995430),(61,15638257704),(62,70126220951342822477824135),(63,118761685901447),(64,106115691372596),(65,2576175541247685173355517024067628),(69,1842040971433844782),(71,562999987039338518),(74,32071438946926878123630532403470663743),(75,123703179010133),(76,572024230469156911),(77,1139538264241578024),(79,8560329705969767489668),(80,34155733477834273908514848),(81,508960090045816887),(83,572024230469443663),(85,1819489987813892140),(89,468425493705203782),(90,626462949731893429312716677255),(91,38387896287282397079478280),(93,8560027909265772159036),(94,959370085729984564),(96,68726725287989),(98,130300517294133),(99,129757875568680),(108,117107988783156),(109,117107988668468),(110,14227873885),(112,563003285842878544),(113,9408924972108479905833),(117,869295344537747508),(125,968374534258720808),(126,562980193548214313),(128,69827377856577),(129,986406527840714899),(130,17281444704722641977908873823422398468),(132,69827377766487),(133,31435465893736024822325253),(135,123709488275510),(138,68726725173308),(139,68727664771117),(140,42372996332988053079298246352713457705),(142,38387859348754407243718697),(143,4058752127207767089159),(145,508963389318750249),(146,508963388110790697),(147,504453191883726920),(150,4612194978517702336585),(153,15100477504),(159,1085494518957334568),(162,178279385437004310549113151494),(166,3837386678228132069383),(169,4685981954811332255785),(170,999917878961553540),(171,8560329705974397984808),(173,11073388584),(175,38388006967750691788636218),(176,11611185204),(177,9335174021313736646805),(178,11074052148),(179,8560307171478016008233),(182,314474553079719074496963362862),(183,1013432526336352469),(186,126457259892841),(189,16980516960),(190,14228103261),(191,534855083523314612758058434663),(192,20937876514618765949010588148533895190),(193,96218475716648),(194,127005338427432),(195,100616522227752),(196,127005875298344),(197,127004801294376),(198,563012082338471996),(201,819750800901324841),(202,1035923583015108649),(204,309514329593235979306726178860),(205,802216580738348213673103294537),(206,508967238012215341),(208,1148536666665328772),(210,122105345167751378073215025),(214,76473265994280010949894196),(215,968391031362994228),(216,309519165813135870675143671868),(217,8560302677228868313141),(218,9187446923794593243177),(219,9408884439712907468966),(220,8560118009300832780328),(221,8560081975006121230376),(222,8560118003803140194344),(224,8560118009300698333224),(227,136903694671912),(230,274853519207739438184538759212),(231,76775645023134608787054775),(238,16979255381),(239,572025879065714767),(242,4706091023448653364388929567383605),(243,1085494518890553545),(246,8560302681077965201461),(249,41875550220002216461737221808360325160),(251,76776087835077566113988807),(252,69827377766465),(255,69824827531317),(259,999917328870719635),(260,61026586763311),(261,4381532846036382037140906865131623),(264,77078282337941882249027756),(265,12819341489),(266,15032918049),(267,1139534963693428788),(268,562979093499682836),(269,468400752277372933),(271,1121528806755803201),(272,136901613223976),(273,1135039063399112893),(276,309519165997400627436425879556),(278,71335183493280218613456948),(279,4169459613797343158289),(281,4169432591650964299855),(282,4169450593403479105577),(283,1013427578131259513),(284,4169459613796336648237),(293,132506655056079),(296,106114751537192),(297,4686036001855420047430),(299,132504104607784),(300,136896043548736),(302,16173924424),(303,2535603291679361968748515425615892),(304,572019280922140745),(310,30239120072723),(311,16175145000),(312,12282388532),(313,12550823988),(314,12013690932),(315,1013432526470570197),(317,828762946817654836),(319,15638011944),(323,1393950399820065471732721576715842022499565572),(325,69827377856604),(327,628946083992553156790731857984),(329,968378385838825650),(330,68723839148049),(332,101715899752500),(334,846777896962129972),(335,14905541222040670158892),(336,828760198978109492),(337,846774597487591476),(338,846777896022474804),(340,12953329760),(342,15101075582),(348,982955826473919144470224642071),(350,563012082338439233),(351,16711688318),(352,70123748560647611488903220),(353,76775645023134608787054738),(355,17114800192),(358,1013428127350202518),(361,38387896161154669880868868),(362,16711950462),(363,101717106917416),(364,136901614297140),(365,106115288719400),(368,106115287646248),(369,136902151184436),(371,122060287959187),(372,9150094024497334394897),(375,7969961830870332620934),(376,1116998273119723561),(379,33539064520726),(380,106115287662644),(384,4685968447310448222249),(388,391853303446970375),(389,68726725247041),(390,128108608430120),(406,55312968442330208312623145),(414,563017027993190445),(415,8322211925),(416,139101174472756),(419,38388006963239394573197385),(430,4648863265240792809516),(432,12953575596),(436,8006751685094735937600),(438,106115154231348),(441,2576175541247758888266520236204041),(442,4169428084751191056391),(446,17281444704722641830312398836019027972),(448,648580473110831136),(496,574468258676400430279296196660),(508,3732416491514292774933750411354185),(511,72846562344937013403631668),(512,79172421296220),(515,6571810230749138825169523169632326),(524,1044959371517657128),(526,224306412503116),(534,4575283467173465800748),(537,1135023663994511457),(540,972895731307413637),(549,1044952223887433780),(559,972895730300788883),(565,8191322758109136568452),(572,16175079488),(579,68725986893841),(585,123709354025161),(587,14362312789),(592,119860794826897),(593,1085495066699866164),(596,101709120962600),(599,7822320275905384816734),(600,623994323872359171437967605800),(610,1017933926738911284),(613,21104029974474172029588672571012210732),(615,8302034753247149367456),(618,4685968437415044980791),(623,1121520016971981000),(627,549493036313665555),(630,1013430876867469457),(633,126457259958377),(641,17114603584),(642,38388006967750141697253431),(643,999917878962077843),(645,4685981958661636489263),(646,3837170492802037260324),(662,1121500773102043188),(669,563000534983155748),(673,35738289020960),(675,132506654974153),(680,4685891865225860669488),(682,131954818097257),(686,1085491768163991592),(696,855785096552300596),(700,123709488275657),(703,4464607518426269147177),(705,1121499673590276148),(715,12819292285),(720,69825095983126),(726,72544072527512889412976680),(732,21103725755664602350500046195415957548),(739,37936842579973),(743,37783433377475084505653256),(744,4685981958108659130390),(755,1148524020133707828),(756,127008023060646),(763,38388006931717495716503634),(764,309513120482948917892873568300),(765,132506654900333),(771,21104030014091880470053096371689832492),(773,572025879065534511),(774,571992890495377446),(776,2039910),(780,1013430876867567812),(782,544997684231725141),(787,3800452665382795665449),(790,139100905914420),(793,828762948495392820),(796,1022420481855488052),(798,8707854111820072910996),(799,391843407506776071),(800,1022418281489924148),(801,68177841807444),(806,16712015912),(808,4685909891720541708343),(810,34155475169369098644021280),(814,29017724939481407440912404),(816,4575283464424686731308),(818,2576135918400793430707230954848276),(835,1405117107468425925369971755242266612084359209),(837,4686036006255144214590),(839,999917328065290387),(840,1080990367828877417),(855,1121500773101920308),(876,16980385912),(878,14227513365),(885,4612194969170645196841),(887,9298239982616856305696),(894,828762946682650664),(900,117107988676660),(902,41875347296860095916383173524595982377),(904,69827377619015),(905,36876001039406278252265522),(906,6936804524215376068660),(912,69827377242133),(921,103366374359080),(922,1139538264241578036),(923,1044959371853865012),(924,468430990793498671),(947,5050854842159445637434847351201844),(948,38388006967746843095261249),(950,990910679572701236),(954,216055242866692),(955,243207025469734916),(957,414377898519330836),(958,213858904293420),(959,222652312633348),(961,8855504620655411175476),(964,1416262035383727805107925148599386072104140841),(965,18611301549299293467516058235602255888),(968,3252503),(972,972894630654926900),(974,4464575975085928947734),(976,127007888285736),(977,3252517),(978,123709756711113),(985,130857387352104),(986,959370087072161844),(987,216057927548972),(988,1148524020133584948),(989,217707194990636),(991,222105241501740),(992,224854020571180),(993,2292184663456304618860934349520912),(995,132506990731460),(996,216060075294796),(997,4685981958661636341798),(1004,7969961830873889316999),(1008,3318085),(1014,3318087),(1016,222657145061452),(1018,217709342736460),(1020,26643054691),(1021,27381252195),(1022,8855085734207045771305),(1025,8560307180824805031988),(1026,27112816739),(1027,15503646772),(1028,1121523865061089332),(1034,12819292332),(1035,418881500093194260),(1045,959367887646138420),(1050,9408668240540568223894),(1051,16980516928),(1053,828762947891413044),(1054,616559127185844694395246223463),(1056,138552692973661),(1058,3394583758416736583686),(1062,569519521424225362099119063190),(1063,869295895099056180),(1075,1121500773101895732),(1076,534855082268683806469490794558),(1077,567522276753776686),(1078,572019281593229374),(1079,132506654711860),(1080,436895897126084628),(1081,4169428079254102941764),(1082,68725986951233),(1083,38388006891177951707627582),(1089,76775977001427505076928577),(1093,8560307180278673342613),(1094,4169450606597618802705),(1095,3837386676580475330592),(1103,20771479603941441459990818221829054481),(1107,968380035038740532),(1112,2535603291679103700820683603165228),(1119,990909029499961491),(1124,309519165370332922820027269124),(1130,828752501322965044),(1132,136903694680104),(1140,37783101318059662709833774),(1143,4827785482275393497908434744713224),(1151,139103053717710),(1152,534855084593230303423527796868),(1153,4686036006805437251688),(1154,69827377741886),(1156,67626139820100),(1160,3837386676579804168214),(1161,463922444504735766),(1164,572024230469492798),(1165,2576175538829759720132764454305838),(1166,572017630178107414),(1167,544997683157966889),(1169,1008876141358522400),(1171,70125667490469417988948020),(1175,314466089750377500406322790441),(1176,119305065365576),(1177,4685981958111276572727),(1178,3542202753600629358668),(1179,4612109407376003186714),(1180,508960090381541455),(1181,4464621033075656753200),(1183,1148519072331612310),(1184,15637348424),(1187,4503229787092090940668270696914985),(1190,562985690569449504),(1192,68725986730004),(1194,314474552415622775944287592494),(1199,68723436593172),(1200,387322213545590788),(1201,309521886228275892270311940129),(1202,30240126828564),(1205,3320765255823988736044),(1206,544992185599828009),(1207,38388006922706447634014270),(1211,972895731106521223),(1214,140203907670151),(1216,572025879736623159),(1217,666600918867165236),(1218,562979093835259945),(1221,302088200514816231442559230007),(1223,38387195238940657974698025),(1226,68727664812085),(1230,972894631594893460),(1231,508942496181854240),(1232,508960090515800137),(1233,69827377725500),(1234,9298240004618700071108),(1235,9372026980363044241609),(1236,136901613240372),(1237,68727664648261),(1238,572010483352526896),(1240,571992890495352870),(1244,4686031508153813434415),(1247,123709420413013),(1251,15053106167432971141196),(1253,1080932636555747369),(1255,53332018872373),(1256,16711123008),(1258,314474553079782138637051363383),(1261,34088551882790),(1262,314470925970277394522982326313),(1263,62128917282833),(1264,100615448477828),(1268,9298240004618700030148),(1271,8560172024452035813396),(1272,3320765255824928448516),(1273,16711688304),(1274,81919790981188),(1275,563012080190865449),(1277,1080932634408239145),(1279,508942496047636512),(1281,508960090381426720),(1284,16712081534),(1288,563017031214440493),(1291,8560307153885360521301),(1292,572010483352567863),(1293,4685941425712012869679),(1294,68725651234869),(1295,4132561614353581309996),(1297,127006882062376),(1298,574461306762619314506298589224),(1301,132504910110884),(1303,32989040254996),(1305,4169432588350818664516),(1306,4058752127206357917737),(1307,20106662764624204788161484387416088582),(1309,68725651431484),(1316,69520613820923800820572201),(1319,4685981958111478079561),(1321,53332018872340),(1322,53332622876704),(1324,15100510272),(1327,2361467000100808409132),(1332,1139531116745236676),(1334,1139528917520556215),(1335,1044959372659425413),(1338,572010485164728352),(1342,69827377766453),(1348,68725181440053),(1350,563017031214342189),(1351,121504424288316),(1354,1017933376647291026),(1356,65289669010055925983150215),(1360,8302025743298780012704),(1363,70125667467947571225600133),(1366,15101075568),(1367,68725315903508),(1369,1121523864994226360),(1370,136903694819512),(1371,136904298799288),(1373,4058752127208035762198),(1378,855785096552194183),(1379,8523409190731657134287),(1383,118209782145156),(1384,1121528812594511956),(1390,4058752127206894788649),(1391,4685981958109665878057),(1393,69827377872990),(1395,118210453495860),(1402,572013783632502857),(1404,9408708773487305965734),(1409,1044962122310688903),(1415,463918595878494230),(1416,4058752127208035786790),(1428,103912372674645),(1431,103908211294240),(1433,14228299911),(1435,131954818285649),(1436,1139534415213011092),(1439,69827377872958),(1442,1080973869852729385),(1449,69825498669118),(1451,4538394495273078022217),(1460,69825498669088),(1461,572010485097603104),(1465,139104396042404),(1468,3837386691973973729321),(1473,1080990367828746281),(1477,4648867771589467684908),(1479,990910129817329812),(1482,8389361723),(1483,1040453574210543748),(1487,33852284393686771224117264),(1488,136903760986196),(1490,1040453574143418569),(1493,3837386676580274069545),(1499,15101075580),(1511,990910129817288852),(1513,572025876515348512),(1514,468396903785209861),(1517,571992889958408224),(1518,999917878962077719),(1519,968378385771675814),(1521,972895723387936791),(1524,37782363340203724858834988),(1526,1819489987276906528),(1529,1819489987478298665),(1539,138553499295951),(1542,1824027674583752780),(1545,70126220825214540153864254),(1547,77078245336349749439611014),(1549,999917328870326343),(1553,981902929958609095),(1557,4058752127207096115207),(1560,3837386668332997222436),(1570,50583239294995),(1572,4132561606655657492524),(1587,69521204589670402100478086),(1593,2109610787862593415526467190202438),(1603,12282159236),(1607,9664471073),(1613,120960709206217),(1615,136903627710648),(1618,563003285842878496),(1620,52232909922324),(1625,69827377725505),(1632,69826370822199),(1638,1062977069704093860),(1644,436884902143926289),(1647,4686022496006085025847),(1648,999917878962176135),(1650,1121518367436087431),(1651,1139543212446990500),(1652,4686036006804967137335),(1654,4686035998007800373303),(1655,65289853454939626171441202),(1657,1139528917520589001),(1660,53331481927712),(1661,572025879736934462),(1663,972894630990479507),(1665,563012081533165641),(1670,4169459613796873543697),(1671,1135039063399170237),(1672,103910358917182),(1674,4169459613797343305769),(1676,1787976332609732614),(1680,81917643251765),(1695,1139548160517439581),(1697,10256777048639016419346),(1700,65289853509024612403519621),(1706,148380394030805228115620728096892037431302),(1707,38386715538020300621275180),(1711,37783433377475084505653318),(1715,123709689569481),(1727,4169450606599229218833),(1728,572010484829167638),(1729,16980582512),(1732,4686036006804967399511),(1737,118211795820692),(1739,130857387614409),(1744,4685981958111276490793),(1750,222105711386670),(1756,563012080190726176),(1758,468430989786751023),(1759,9187469457737461080260),(1763,4649011904371877331020),(1766,47832447107091),(1767,563017029335531597),(1768,16980582464),(1776,307043285955930541509908742220),(1778,1040455223477985427),(1787,119311306784854),(1788,1121512863770214484),(1791,118207634522244),(1795,2656412220204165152772),(1800,4058752127205888040982),(1806,4686022496006420889679),(1811,67625804152854),(1814,8389304373),(1820,178674532204588),(1822,140203907670182),(1824,252568181091784311385539313736),(1826,1040453574143393927),(1827,463904850171043881),(1828,4464575966839121977352),(1831,463901001746030614),(1835,8191210144476200812679),(1838,4169428067157797052452),(1843,38387232159450402621153321),(1844,4612194960923569856553),(1847,38387232159441056772317225),(1849,8560226109437932273797),(1857,34156250045217882449068076),(1858,69827377856572),(1864,4058752127208505663561),(1868,508942496182009897),(1869,8302034750498370273430),(1873,68723436593188),(1874,572024229798355023),(1878,69826370871355),(1880,8560329705973458854023),(1882,623994323909315723726549590212),(1883,68726725271643),(1885,68726724976693),(1891,508967238012370989),(1896,4612235519711716900941),(1901,4685981958661636407358),(1904,1783487578738401321),(1913,468430992672546863),(1915,123709890928846),(1916,563017030140862524),(1919,68725986828350),(1922,70126220870269782511984775),(1923,68727060791341),(1927,35738289045525),(1930,35737148137504),(1933,7969930299079091871753),(1935,572025877991931983),(1946,68726725025851),(1947,4685936901221664596009),(1948,75260318252965477457862697),(1949,4685981960860659482665),(1955,122609976647877),(1959,140203907670214),(1968,127007888842916),(1976,468400752277233669),(1977,563003285440143392),(1978,16980582526),(1979,563017029804892187),(1982,15089765437608407670790),(1983,9224389967480831918212),(1985,4169450606598088564777),(1987,1639378441399410732),(2001,1121514517668749490),(2005,131956831363177),(2012,9408924972110023606472),(2013,119861063303365),(2028,572010485164662857),(2035,309521583996816493258520043560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613987 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xee1138739070d 0x20b4383868516ad 0xbc3e084170166 0xef4013862f0062) (w 0x1ddc587402f802e 0x53436482691ee2 0x86407e89850462 0xca401d802f0292)) (q (w 0x5c432802910a6 0x1c3218013077a 0x1a84000862f0006 0x8ba000c027000a) (w 0x122c12140038916 0x1edc35586ad0f8a 0x12c21240058cc2 0x4e5d285b50b5e))) (q (q (w 0x7940b485891825 0x4a00bc3510c1a 0x16d40984029861a 0xbe6cb89a708de) (w 0xa2a018c63503d9 0x24145a9815f0c0e 0x9fc666403b967e 0x18e0a386570097)) (q (w 0xb0a043c563138d 0xe9c75a408d9bca 0x18f2018c5e30062 0x3aec2a781470cae) (w 0x59a048ca1d1d46 0x3d842f18635154e 0x26143618a8c8127 0x3e451582cc813b)))) (q (q (q (w 0x2a241448851028e 0x21542bc88570dba 0xcd442f80a58002 0x217c77c825c8153) (w 0x4443286e30002 0x2a6054885b004e 0x2a2056c001008d 0x218a054c859066a)) (q (w 0x1b7443840af8eb2 0x216c05680b390ae 0x2b642f80a9015e 0x2a44318327106d) (w 0xe02054c0ad10be 0x127455084ed026a 0x215407c82cd0afa 0x218c5db88530002))) (q (q (w 0x1b7451788511c5a 0x442a857910ae 0x4e0098faa815b 0x16d403f8507001d) (w 0x15dc47f83a91846 0x12fc28d8b8f09d6 0x4e30d80128173 0x29b44288d210171)) (q (w 0x2cc00688630066 0x442a80ad10b6 0x9a006c0a910b2 0x216400088550026) (w 0x2152009c0a90d42 0x10da014c0010052 0x120c2b285c70cae 0x140a780190096))))) (q (q (q (q (w 0x19d450d877d0f3e 0x25940a3802910ba 0x214406482650026 0x21540198a6d0172) (w 0x216400888650002 0x216c43180a9004e 0xe4a002c853176e 0x2142009c36505b6)) (q (w 0x9440a0801305a6 0x277c3608021107e 0x15843bd8a5309ae 0x216c00288570dba) (w 0xc9c1988853176e 0x3418b8335063e 0x9c42c801110ca 0x16411b40058152))) (q (q (w 0x13c4000885510b6 0x2654006c005004e 0x1401e88630dc6 0x2194023805c8027) (w 0x401380130033 0x1c25985f68027 0x42c8825d067e 0x14006801310ba)) (q (w 0x9c0008019004e 0x3ac40fb8f7e801b 0x1ecc51187a10f4a 0x8c38e830d0bc6) (w 0x9c00284f1046e 0x4e0008855001a 0xc340db8ef703d9 0x13c401382370312)))) (q (q (q (w 0x21940008855000a 0x3bcc02240138026 0xe9c2f5804d0bbe 0x2a34481865704fe) (w 0x217c67d86e30cea 0x215427882370a4a 0xa9c04b86430002 0x340098fab10ba)) (q (w 0x1b2009c027000a 0x359c064841519fe 0x14941d387a513de 0x442a84f1046e) (w 0x9c00280970c86 0x9fc00988650a06 0xc2009c00110aa 0x1427882370046))) (q (q (w 0x442a830d004e 0x6cc7f34019801a 0x442a84f1046e 0x217401380970c86) (w 0x216c00988510032 0x9fc002800d10be 0x17aa009c00110aa 0x662f183a7018a)) (q (w 0x442a830d0026 0x215c0ff88648043 0x9c002802100ba 0x304031853a8043) (w 0x442a83350ace 0x8442e861d10ae 0x3442f8013004e 0xcfc321400d800a)))))) (q (q (q (q (q (w 0x9c002800d0027 0x2bc19480a4800b 0x3642f8aad10a6 0x165c0e7820b10b9) (w 0x1a8400088550dc6 0x4443280050c56 0x5fc42e4021804e 0x845db82f1039e)) (q (w 0x1b6c00686a10c56 0x215442d851f000a 0x9c00888650002 0x217479b8478801b) (w 0x14000885503ce 0x86013801110ca 0x2b72014c51f0119 0x19d46d08e4f17c6))) (q (q (w 0x217c315802910ba 0x219400688510042 0x442a80110a3e 0x3642d8027000a) (w 0x9c0068047046d 0x8642d800110aa 0x1e946b383a70125 0x3411b80050a4a)) (q (w 0x216c0008855004e 0x2dc78d87388063 0x1b8c67d876914be 0x1e946b3809d0c56) (w 0x8442f83a7009a 0x149400288590026 0x2154013800d046e 0xc442e885b0002)))) (q (q (q (w 0x48c54784ce8067 0x13404e835d0b56 0xc442e8525074e 0xca4734803310ca) (w 0x217c377813510a6 0x8dc01180050026 0x2164000885510b6 0x860108027001a)) (q (w 0x216c01080330559 0x99419a8cee8043 0x4c29283a70042 0x216c0068859046e) (w 0x36013800110aa 0x86008886514fa 0x189478f8dcf1c81 0x1c25985910dc6))) (q (q (w 0x17442b8865024e 0x217c0548013008e 0x3401380050002 0x1ac739800e8063) (w 0x64423687fd0d1e 0x17a44d3867308ca 0x21541e986351b2e 0x44350800d0002)) (q (w 0x1401380310c56 0x8601080268067 0x117c2508d49001d 0xe9c53480b51846) (w 0xf628d8cf31b26 0x15844e7811f146d 0x19d43fe803d10ae 0x2194350803310ba))))) (q (q (q (q (w 0x14018862b0022 0x215442c802110c6 0x86013800d0002 0x50407b8349005d) (w 0x214c3fe819313b6 0x5c339869702d2 0x18d46cb85e9134e 0x34000885507a6)) (q (w 0x216400888650d42 0x1401380310c56 0x215a00bc02110a2 0x1b1428a851b139e) (w 0x18040728589076a 0x393c33a8da10c0a 0x214400b885d02e6 0x216400888650042))) (q (q (w 0x18ac006800110aa 0x5e00280270062 0x442a86350031 0xc448f8857001a) (w 0x9c00b8013000a 0x1b9432c82868033 0x30406880cb0232 0xcd42b3899512a2)) (q (w 0x21746c488650b2e 0x9c31580130032 0x5c018800d000a 0x257c06480908043) (w 0x247c42b83a70026 0x140138031002e 0x512017c00110aa 0x2e2c104850d0006)))) (q (q (q (w 0x391c6e6802f0082 0x6442e81731b12 0x2144132863f0146 0x5c009809d0042) (w 0x1400680310c56 0x26e2000c0270002 0x4e402740038d82 0x366d6892e800b)) (q (w 0x1e3c118821b0ee9 0x9ac05880ed0f12 0x1a044d882b70782 0xc0433f81731cde) (w 0x131200bc3510c5e 0x3eec00cc1d10002 0x21bc125813f0aba 0x249a010c0010bc6))) (q (q (w 0xe9c2928635134a 0x3a013c0010bc6 0x146c4bb402f91aa 0xc600084bf035e) (w 0x343c0f987b5013d 0x31c3d084190886 0xb840ad85e300f6 0x301c4d340338002)) (q (w 0xe3201ec5791936 0x85403b8a19034a 0x13cc42e883706a2 0x21943ac802110b6) (w 0x216401888550022 0x39443440418046 0x11633a8351123a 0x2d4c10a8cf90ca9))))))) (q (q (q (q (q (q (w 0xd4442f885b10da 0x2164008886510a6 0x9dc670404b8046 0x2ce42bd85190e12) (w 0x8c42c84bf0096 0x143e1404b8002 0x142c6608ec70f7e 0x55a002c4850cea)) (q (w 0x1c24002885d00f6 0xb8442d82a50c72 0x12c1bd8bb70682 0x56c020885f0aaa) (w 0xc442a801110ca 0x4431802310b2 0x3ec38486fc8083 0x104428804d85ae))) (q (q (w 0x4431802310b2 0x136000804c8083 0x9c40ad827f1449 0x13e000873305ae) (w 0x6bc28d807f11fd 0x443188551936 0x1cc0d68b7280c7 0x1f2035c0010cc6)) (q (w 0xe9c0d7851b0bc6 0x18ac3128b4511ce 0x142039c0010c36 0x14625f83b11e8e) (w 0x12fc2728f4719c1 0x406c80db001e 0x1fe06d88a680fb 0x1ac42e8017106d)))) (q (q (q (w 0x4443280230d42 0x3942c48c1a802f 0x19d42e88da10afe 0x4443284bf10ba) (w 0x81a035c01710be 0x28cc1da80511e8e 0x2a52046c4bf072a 0xd84044812f01e2)) (q (w 0xf642c481350a2e 0x15dc47f89a10b9a 0x22624284bf0a9e 0x391409485af1529) (w 0x5041b0808501ee 0x2245e780d90e12 0x1ac2f1808d042e 0x217c02582e9107e))) (q (q (w 0x18bc25f86db002e 0x3c5414f40178002 0x214c0168bdb00ee 0x214400888650eb6) (w 0x260a035c001002e 0x217c4ee885300fe 0x2144403885d00d6 0x18c3178863002e)) (q (w 0x400888650082 0x1d640258850802f 0x5c42d8bb7003a 0x8c42c806310c6) (w 0x88446c401790c6 0x1f64208401d8002 0xe9c0d783d50c96 0x2402011c0010a3a))))) (q (q (q (q (w 0x37dc00e4041836a 0x12e278801710c2 0x10e2031c51d0039 0x58c59c406b81b6) (w 0x1cfc4328f3910b6 0x8c42a875310be 0x218c00b886110a6 0x5c430404b8096)) (q (w 0x218c025875700ff 0x21627284a28097 0x2504498880910a1 0x13342c88a4f1266) (w 0x3744000800b10ba 0x216400b875310be 0x218c03f875510b6 0x218c03f8f750096))) (q (q (w 0x2172025c1f9002f 0x216400b802112de 0x844c0885e8043 0x5c42983510096) (w 0x18e403e85f08043 0x268c32b8317054a 0x400b85670516 0x3c438482ee8097)) (q (w 0xaa42d3884d01ee 0xcc42e8cfb0692 0x216c28c876510be 0xc401082e10096) (w 0x56c00b86ff10b2 0x195c08040218002 0x20c018c85d018e 0x1b8c0238b3f067a)))) (q (q (q (w 0x41a8801702b6 0x217c67d80308067 0x218442983510066 0x4010815b002e) (w 0x14946b389268063 0x41d3827f0f4a 0x7cc58187148067 0x31c20c84430f06)) (q (w 0x2174025c5e300f6 0xcc2aa85050cea 0x42442d876510be 0x8401882e110c2) (w 0x400b86ff02b6 0x14644a3868a8043 0x24142c481f910b6 0x21641a880170d42))) (q (q (w 0xc61a8801713f6 0x11c3178e670d15 0xc41a880170d42 0x25544b1885480ff) (w 0x19f40138e99071a 0x337c4828b3f10ba 0x1fc42f862b047a 0xd440188ced10b6)) (q (w 0x1b8c37f886110a6 0x1eea018c021002e 0x1a041e080b11a32 0x2cfc5d582b70562) (w 0x54203fc1730c5e 0x39240d387a300c2 0x1fc1ab8b9f0f76 0x1fe000862f02e6)))))) (q (q (q (q (q (w 0x14403e82750205 0x92c31887c7006e 0x195c03f885d0bc6 0x121c1458117172a) (w 0xdec371885b0ace 0x5c02386a110b2 0x216a01bc7650002 0xad42c680e51d36)) (q (w 0xed438886c71aae 0x3b4430085890cb6 0x19d46d0890315ba 0x1f6371817319f6) (w 0xee01d85671729 0x21c145891b1341 0x1bac01d83550f82 0x1b8c2428153014e))) (q (q (w 0x14201dc855002e 0x2b1c77b86190eda 0xf401d885b0a32 0x217c039807d10ba) (w 0x1bfc42c84bf006e 0xde000871d002e 0xdc00b81090035 0x18ac33a85048037)) (q (w 0xacc27a87128077 0x1654371816d04d6 0x13e417b8372807b 0x19646af85cf1d0a) (w 0xec3718905007a 0x18ac282867d04c2 0x1b2c3fc8ee0807b 0x168415782ab0356)))) (q (q (q (w 0xdcc2e7816d0972 0x141433e803d06aa 0x2174013885504c2 0x18ac084885b0076) (w 0x218401b801b10be 0x1b8c37f80210062 0x88c2f7401b802e 0x5c37f807b018e)) (q (w 0xba010c00102b6 0x6e40e080490e12 0x56c13782570896 0x1bfc025402f8002) (w 0x4017815b002e 0x1c0c04580868063 0x7f435e86570e0a 0x305c0c986e10422))) (q (q (w 0x38c344844d08c2 0x3ee47a78e3d12fa 0xde000863110de 0x20943e4886b00a9) (w 0x162c5d587390d0a 0x189c1de8b110b1e 0x1a1a01dc62f02e6 0x1e7201ec6b30456)) (q (w 0x594537404b877a 0x14c00b40518002 0x1d42b3840080ab 0x217c02a88530952) (w 0x5c42a804704fe 0x216a039c00102b6 0x121c032407d80aa 0x217c2aa885d090a))))) (q (q (q (q (w 0x214c254802f0062 0x216c03983e900fa 0x21940088859002e 0xc600088610036) (w 0x38e2019c03310a9 0x19e432d8407063a 0x3434446889f070e 0x452039c4890482)) (q (w 0x371c74884fb0d46 0x11dc19781b10ab6 0xef4039806508fe 0x4442c85bb099a) (w 0xfa42aa885f10ca 0x62c03481ba80cb 0x22340f78803107e 0x195c2218671017a))) (q (q (w 0x1ec06380210832 0x1554032885d0bc6 0x56c37f874d10be 0x5c432803307d2) (w 0x219401885030002 0x1e2010c8610036 0x38409288e91716 0xae451a403182e6)) (q (w 0x3a0c3fa822b1c22 0x24da019c62b12d6 0x162c37285c91eee 0xc424180330972) (w 0x8cc2b38b951e0e 0x18ac432801110b2 0x1c2445f800e8063 0x111c6bf883f1e0a)))) (q (q (q (w 0x26942f589e90cae 0x21742f1863500a2 0x217c315807d0062 0x1bfc42a8047074e) (w 0x218400d885b0042 0x214a018c001002e 0xec42e874f006e 0x4442c82a70d42)) (q (w 0x26aa019c3e910ca 0x21cc5bc8c730d7e 0xde24283bd0c4e 0x10746e68f7d0355) (w 0x23a432c822b02d6 0x159c49c8b95007a 0x217c242812d006e 0xc431783090066))) (q (q (w 0x216400b84cd10b6 0x218400d88650022 0x3a470340318042 0x10341da82951222) (w 0x3974724805b002a 0x373442a8525047a 0x2194008885902e6 0x21747d58d670a06)) (q (w 0xe9c01387a510be 0x5c37f8855008e 0xae43dd401590ca 0x214c11e834b1422) (w 0x2eac33c86bf0ea2 0xef40258a4916f2 0x216431783e90bea 0x1f840cd40278022)))))))) (q (q (q (q (q (q (q (w 0x3e0c05581cd0cb2 0xce1a586eb1a2a 0x1fd43dd86e51421 0x604047896a806f) (w 0x11fc23b80370572 0x3a641a7834b0066 0x16ec266823d065e 0x4442c80270c5e)) (q (w 0x217c281886110ca 0x8401880150e9a 0x6c00b886110ca 0x9d406c82a08023) (w 0x6e000806a802b 0x214200ac0010029 0x61c0274021809a 0xb5c37e88550e12))) (q (q (w 0x1c22013c00110a2 0x1bf42cb82d1030e 0x400b885105ae 0x116c6aa87048063) (w 0x2aec71386c51476 0x244c1de8b0f0072 0x217427983170e12 0xb5c39986fd01ca)) (q (w 0x5c4288031100e 0x8442c802707d2 0xbe403740218002 0x15c2013c001002e) (w 0x9c4158597159e 0x216400b885104e2 0x4442c810f0002 0xc60088850804f)))) (q (q (q (w 0x15c5628a9901d5 0x19c17c882b001e 0x20d43dc89e08067 0xbe442788651056) (w 0x216c02988530212 0x9c008803104e2 0xca01bc001002e 0x149442f87991ace)) (q (w 0x11c2cb83a70f4a 0x8400b86ff10aa 0x25aa019c00104e2 0x77c57a825317a6) (w 0xcb201dc3bd111e 0x27fc11e831d06ba 0xec432874d10be 0x18bc016894d111e))) (q (q (w 0x2ab201dc001077a 0x179c01ec86507f2 0x18bc01d885305f2 0xee000880710ba) (w 0xa54383856f0f15 0x1bfc4298067065e 0xf2023c0010c5e 0x5a402382f915f2)) (q (w 0x116c36284b90c06 0x244c5878abb1c4e 0x21741de803b01ca 0xdc2dd80330c5e) (w 0x1334018880704e2 0x9c0088021002e 0x84c56240118002 0x61c16b81b9037a))))) (q (q (q (q (w 0x4443040218002 0x9e67281548023 0x26a41a889050b12 0x319a018c0011566) (w 0x12fc005883d1bfe 0x217c16388650c22 0x8c00d801700e2 0x191401840338022)) (q (w 0xc6008801b002e 0x214442e8cdf10bd 0x5c3718031006f 0xc601980110016) (w 0x18c00b89cb10b5 0x440188a090066 0x137c0b780268063 0x216400d80230062))) (q (q (w 0x6e00884cd1742 0xc2a011c01d0021 0x217a013c5f30cae 0x33b40154031857a) (w 0xce00880170036 0xe9c3258493124d 0xda01dc0010022 0x5c37180110016)) (q (w 0x282400840338066 0xa642a78026806f 0x2694369899d1b7e 0xe9c3258ab5124e) (w 0x400880170dfe 0xf40188854807b 0xde0198037002e 0xdc01ec2d510b5)))) (q (q (q (w 0x282201bc0330022 0x216c01880110066 0x133401b85271262 0x214400886db002e) (w 0x88401788528063 0x2192017c0010022 0xbc4c78033858e 0x184400d805910aa)) (q (w 0x214a017c0110062 0x24c442a8ab505c6 0x400886db099a 0xdc5278032806f) (w 0x6c308802f10be 0x2ad2017c0310022 0x42019c0110a52 0x2b7c432402b8056))) (q (q (w 0x149c01188530e96 0x216c42f8037077a 0x8e01580110c22 0x228c1b4803b1151) (w 0xae00886db099a 0xc400d802f0045 0x1334441401b90a2 0x19144048747002e)) (q (w 0x8e000801b0022 0x1ccc00a8021001d 0xb64138882b02b6 0x1c200ac0010022) (w 0x71a010c0110046 0x13345d088590082 0x4416c82711056 0x193400a40238002)))))) (q (q (q (q (q (w 0x1abc00740158022 0x8e011801a805f 0x24fc017c0ef005d 0x416c827106ee) (w 0x204017836c8063 0x2c018828e805f 0xcc0118055005e 0xb64138882b0042)) (q (w 0x86000801b0022 0x14b413d80851029 0x20ac3228809190e 0x6c00882d904e2) (w 0xd24433402f8002 0x8f4000802d071a 0xb64138882b10be 0x6c00a8011005e))) (q (q (w 0x1d8c45640378002 0xfe4459403b91be 0xcc5c180170056 0xec01182590016) (w 0xb6400a8037005e 0x4008801b0042 0x54643836c802b 0x6c16c82711056)) (q (w 0x20ac01880010022 0x4400d827105b2 0x34fc11640118002 0x339c3668d110002) (w 0xb0414540158cc6 0x218c42080178176 0x1744328351002a 0x44430885110ae)))) (q (q (q (w 0x56000826f02b6 0xd445a9813b0141 0x215c42f805d10ca 0x5a00dc86110a2) (w 0x5400d40178002 0x189461840158022 0x2da45ed800c8037 0x3609d807719f2)) (q (w 0x1e2421489090e4d 0xc6c2e68593181a 0x158452a8bed1e2a 0xd4409d838917b6) (w 0x214442b805d10ca 0x5400886a110c2 0x219411e89ac8043 0x4402e801510be))) (q (q (w 0x5643088510042 0x6e418b80490e29 0x214c12b89a30382 0x9bc0ad88631082) (w 0x20dc00080110952 0x86008805d10ca 0x36f43908f731891 0x78c752801b0cca)) (q (w 0x1b8c77c83230516 0x109434680188037 0x178c1258d970a8e 0x2174312801a8033) (w 0x8b40a381610032 0x3be414583170cae 0x218c37188571082 0x1a84008805d10ca))))) (q (q (q (q (w 0x6641b80010c8e 0x97c50f87211ee5 0x3f6414581170b1a 0x215c4208855068e) (w 0x20dc00888630dc6 0x4402e88650032 0x6642880210d42 0x258200dc26b1a85)) (q (w 0x2114010cbd504da 0x18ac1ba81730ba2 0x33401f40239fb2 0x44219402b89ae) (w 0x217c0ad827f00ea 0x60c0de402f8002 0x1cdc036800f03a2 0x18e413a82730136))) (q (q (w 0x9fc0178341053a 0x2172017c00102b6 0x21542aa85ad000a 0x219442884a9005e) (w 0x216400c885f00ba 0x4008801510a6 0x27c40888b6a800b 0x199426584d1003e)) (q (w 0xa2c05381170cb2 0x218c42086e31346 0x4442b805d10ca 0xce00880dc803f) (w 0x1f9c5ea826d0ee9 0x10c36283c709a6 0x174456e86010b26 0x18ac33a81731b42)))) (q (q (q (w 0x64c0a08e56806f 0x1a5c23783610ffa 0x365c39a867308da 0x178c31a85e9134e) (w 0x7c019803710ba 0x18ac429886507d2 0x214442c801910be 0x4008885700ba)) (q (w 0x132c4c588e8803f 0x1bac0118fd90b1a 0x1b8c68184af0516 0x54c24288631082) (w 0xde008885710aa 0x8d4273801b0049 0x1c7c39188050f22 0x37843f887f50cae))) (q (q (w 0xac1ca83970be2 0x16342f18b9702ca 0x3f644d0885d0b12 0xdc37f80330046) (w 0x7c2988855090a 0x215c42f80050c56 0x4402e88650032 0x5442c88510b76)) (q (w 0x4a002c8610002 0x174428886519da 0x5643080050022 0x36e41a7847b0331) (w 0x329409d8eff10ea 0x6609d832f031a 0x29d200dc3950bf5 0x56c2548075191e))))))) (q (q (q (q (q (q (w 0x4442b855f10a6 0x6c42e401f8002 0x7c31284d10516 0x186c009855f0966) (w 0x21943288855000e 0x1e008885700ba 0x217c48f84a9005d 0x214c3288855000e)) (q (w 0x4402e885710ca 0x400a8851000a 0x360c431400590c2 0x4e0088856800f) (w 0x214a003c0070009 0x1c00289f3043e 0xf84152400790be 0xd43b3885c802b))) (q (q (w 0x5200dc0010016 0x27d200ac0010022 0x17cc32083950ac2 0x193400a87170bda) (w 0x4431815b0442 0x1c1a8801b133e 0x3dd4002801310c6 0x9a00ac00510c6)) (q (w 0x1dac0d081650756 0xdec35085bb0a46 0x6e000864b0dfe 0x157c00d801910b1) (w 0x140038013002a 0x1c50188548033 0x4c00a80190abe 0x362419f40158276)))) (q (q (q (w 0x327c3a5885910ca 0x219200cc00105c6 0x5d44e8874b13aa 0x6442a84850016) (w 0x4c00a861110a6 0x164288007000a 0x4151400782f6 0x660008270802b)) (q (w 0x12a200dc00102c9 0x413d401f8002 0x9600085828047 0x18ca013c0010c59) (w 0x4403402b8002 0xce00083fe805f 0x2b9a01ac0011075 0x416c40378002))) (q (q (w 0xfe00082288077 0x882020c0010831 0x40ad40438002 0x126000836c808f) (w 0xb5a016c0010059 0x4399404b8002 0x13e00086fc809b 0x12c2028c0010459)) (q (w 0xd442a840018002 0x218c003885e80a7 0x2fa450f8f34800f 0xcf400b85690aae) (w 0x1b8c59f86810cfe 0x5e008805d10ca 0x5a02ac17d1965 0x174432804706a2))))) (q (q (q (q (w 0x1442d875f10c2 0x4c003801104de 0x5e002885b08f2 0xcf4364826b1161) (w 0xd444d8860b0e22 0x189437181731cde 0x218402e886508f2 0x4c00380110ebe)) (q (w 0x1e00b800510b6 0x217a00bc01100a9 0x1442d4007800e 0x2cfc1ab8c4880ab) (w 0xcc1d98673084e 0x45c32b801b0f8e 0x5f45ca828b142e 0x219442c86e303ce))) (q (q (w 0x18c4430874d012e 0x2bc42e800b0bc6 0x15400380130022 0x205c269400790be) (w 0x76290801c8037 0x24d2003c00710a1 0x32a422a86c50036 0x19d46d0857f0c02)) (q (w 0x3eac022401b8c56 0x1a84429851f10ba 0xce02a875d000e 0x207c3558f8709a1) (w 0x25ac3be847f072e 0x1b0437483b902ee 0x8e448c8edb0f96 0x214c33a8cc106a2)))) (q (q (q (w 0x1a4402a875d10aa 0x1c35088630066 0x52019c85d0026 0x6144d8802704c6) (w 0x1354339861302d2 0x104445839510a6 0xcc2f1802900f6 0x1c7400386a10022)) (q (w 0x154431875d008e 0x15443186d90026 0xeac173846a802b 0x17b42f985a70da6) (w 0x147c00389030cae 0x11c3508fab00aa 0x217433a801504fe 0x10c55b4045800e))) (q (q (w 0x10e02a804510c2 0xe4c04a8251166d 0xaa40be89a3062e 0x214c00f8cfb0692) (w 0x217433a8ce915c6 0x1a8400280110d22 0x21840218007002a 0x17e2021c055003a)) (q (w 0x3a1470e81d30cfa 0x19c431489030516 0x218400f86570886 0x42f6885710aa) (w 0x178c014807b0082 0x5437f86e30086 0x1c7400386a10022 0x602a801d008e)))))) (q (q (q (q (q (w 0x311426980030209 0x1b6402a40038216 0xad200ac03310c6 0x181436383b517ba) (w 0x215200ec5a70c02 0x15438e801f8052 0xa014c0070d42 0x3c3c029831b0656)) (q (w 0x18ac01488571d32 0xd4400a80050022 0x21840008007047a 0x152001c0150016) (w 0x27da001c00314b2 0x1c001800106a2 0x19d428f801c802b 0x7642e885502e6))) (q (q (w 0x2cfc482867b0cb9 0x4315801c8053 0x8200ec00700aa 0x19d42e8801b1856) (w 0x4c315885d02e6 0x1c2788005003a 0x1c7400f801b8002 0x7600386a100aa)) (q (w 0x3adc35186a511dd 0x2cfc48288770ce6 0x7e31586e30b9e 0x14d402f80611191) (w 0x2640148877003e 0x7e68186e3120a 0x861cd80d309ad 0x8401f837d0efd)))) (q (q (q (w 0x1f043df87fb09ce 0xd5c2b687031e0e 0x17d4371801f06aa 0x7400984f10c56) (w 0x4002801b0bc6 0x5409980070006 0x26fc009400180aa 0x6430800100aa)) (q (w 0x218c42e8ce910a5 0x400587550ec6 0x2192000c055000e 0xe430801100ba) (w 0x1401e40078002 0x64288001000e 0x12c00c85970525 0x2abc42c40058002))) (q (q (w 0x2e2b38a74800f 0x218c07c802b004d 0x14000804d0096 0x560098497000b) (w 0x1402780c9000d 0x402580150026 0x3cec0ce842c800b 0x27fc5ed8ead1276)) (q (w 0x4310823d005a 0x16e2003c675000a 0x1af452a86730b26 0x3364112883f094e) (w 0x2f6c278838d0a86 0x1894000802d0026 0x191c33183e9000a 0x65401c83c6802b))))) (q (q (q (q (w 0x19cc10e85930c0a 0x1fb425386bd14aa 0x89411d8bf3107e 0xbc00984f1005a) (w 0xfa400286250002 0x6e0b486470cc6 0xc5c0a3856100a1 0x5a400d838f034e)) (q (w 0x541a4834d17be 0x64331864710b6 0x1894431802d0026 0x5642f8001000a) (w 0x216c42a811d0019 0xbc42e8005002a 0x3600188610002 0x3600680af10bd))) (q (q (w 0x4017800710b9 0x1e001800d10c2 0xe00380170005 0xac0ca80111665) (w 0x3e4003c023006a 0xc01d8005005e 0x2b4446540038002 0xc42c400d8022)) (q (w 0x1401780068007 0x2182003c0010076 0x4017885d12da 0xc009c013000a) (w 0x1d7c00588c6802b 0x44465800d1bf2 0x400a8003005a 0xb43af89228017)))) (q (q (q (w 0xc0058001002a 0x282400a400d90be 0x1c340124017801a 0x23cc01883770012) (w 0x2c0ee800d002e 0x6400180150076 0xdec0028001005e 0x3c59780248007)) (q (w 0xb400380f501de 0x400a8005047a 0xdc42940038006 0xc000801310b2) (w 0x229401b88c4800b 0x1e00180010022 0x92001c00310a5 0x1c64384971652))) (q (q (w 0x1400180491f46 0x236a003c0010032 0x640038fa30e96 0x1e00180050002) (w 0x4442b8d8110b5 0xc024800701ca 0x1400187630002 0xc15f80048003)) (w 0x2 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h78 h79 h114 h122 h123 h128 h188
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
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1131 21),Z1846,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4035,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1305,Z2024,Z2824⟩,⟨(R u79 Z656 79),(R u21 Z1467 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3178⟩,⟨Z967,Z1614,(R Z2377 u78 78),Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),(R u101 Z1891 101),Z2654⟩,⟨⟨Z403,Z4064,Z403,Z403⟩,(R Z1338 u122 122),Z2050,Z2859⟩,⟨(R u79 Z755 79),Z1507,Z2255,Z3227⟩,⟨Z1001,(R (R Z1737 u33 33) u50 50),(R u79 Z2412 79),Z3489⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3900,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1202,(R u101 Z1936 101),Z2682⟩,⟨⟨(R u65 Z447 65),Z4112,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1373,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨(R u79 Z811 79),Z1539,(R u101 Z2304 101),(R u128 Z3292 128)⟩,⟨Z1041,Z1775,Z2444,Z3525⟩⟩,⟨⟨⟨Z157,(R (R Z3937 u12 12) u76 76),Z157,Z157⟩,Z1234,(R u101 Z1985 101),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4138,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,Z1431,Z2154,Z3105⟩,⟨(R u114 Z927 114),(R u79 Z1582 79),(R u14 Z2342 14),(R u128 Z3308 128)⟩,⟨(R u21 Z1083 21),(R Z1813 u97 97),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),Z1859,Z2627⟩,⟨⟨(R u79 Z335 79),Z4046,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2030,Z2837⟩,⟨(R u14 Z674 14),(R u85 Z1482 85),Z2205,(R (R Z3183 u58 58) u190 190)⟩,⟨Z971,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2382,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1188,(R u37 Z1906 37),Z2664⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1352,Z2058,Z2875⟩,⟨(R u79 Z771 79),Z1513,Z2263,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z1013 u28 28) u148 148),Z1753,(R u79 Z2417 79),Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R u101 Z1940 101),(R u114 Z2686 114)⟩,⟨⟨Z459,Z4117,Z459,Z459⟩,Z1384,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨Z894,Z1553,(R u101 Z2320 101),(R u128 Z3296 128)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1788 u33 33),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3559⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,(R u57 Z1245 57),(R u101 Z1996 101),Z2794⟩,⟨⟨Z532,Z4151,Z532,Z532⟩,(R Z1441 u76 76),(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨Z936,(R u79 Z1587 79),Z2346,(R u128 Z3313 128)⟩,⟨(R u85 Z1103 85),Z1818,(R u114 Z2586 114),Z3645⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,(R u85 Z1156 85),Z1868,(R Z2641 u123 123)⟩,⟨⟨Z371,Z4050,Z371,Z371⟩,Z1320,Z2035,Z2841⟩,⟨(R u14 Z683 14),(R u85 Z1490 85),(R Z2219 u123 123),Z3192⟩,⟨Z982,(R u128 Z1648 128),Z2388,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3865,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1193,(R u37 Z1911 37),(R u114 Z2674 114)⟩,⟨⟨(R u1 Z420 1),Z4077,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2064,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u79 Z775 79),(R u14 Z1517 14),(R Z2275 u76 76),(R u128 Z3241 128)⟩,⟨Z1018,(R u114 Z1758 114),(R u79 Z2424 79),Z3503⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3924 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,(R u37 Z1960 37),Z2692⟩,⟨⟨(R u14 Z476 14),Z4123,(R u14 Z476 14),(R u14 Z476 14)⟩,(R Z1392 u123 123),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨(R (R Z908 u17 17) u50 50),Z1560,Z2330,(R u128 Z3300 128)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1798,(R u128 Z2473 128),Z3609⟩⟩,⟨⟨⟨Z180,Z4024,Z180,Z180⟩,(R u121 Z1265 121),Z2009,(R Z2803 u117 117)⟩,⟨⟨(R u79 Z551 79),Z4163,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1446 u76 76),Z2170,(R u121 Z3132 121)⟩,⟨Z944,(R u79 Z1595 79),Z2350,Z3317⟩,⟨(R u85 Z1107 85),Z1825,(R (R u114 Z2592 114) u122 122),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3769,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1166 85),(R u37 Z1875 37),(R Z2646 u123 123)⟩,⟨⟨(R Z377 u136 136),Z4056,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1328,Z2046,(R Z2853 u117 117)⟩,⟨(R u14 Z690 14),Z1501,Z2250,Z3204⟩,⟨Z989,Z1725,(R Z2404 u15 15),Z3446⟩⟩,⟨⟨⟨Z88,Z3870,Z88,Z88⟩,Z1197,(R u101 Z1932 101),Z2678⟩,⟨⟨(R u65 Z440 65),Z4105,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1367 u59 59) u155 155),(R u57 Z2076 57),(R u128 Z2899 128)⟩,⟨(R u14 Z792 14),Z1527,(R u37 Z2287 37),Z3252⟩,⟨Z1037,Z1771,(R u79 Z2428 79),Z3519⟩⟩,⟨⟨⟨Z139,(R (R Z3930 u12 12) u76 76),Z139,Z139⟩,Z1226,(R u37 Z1971 37),Z2767⟩,⟨⟨Z495,Z4131,Z495,Z495⟩,Z1424,Z2144,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z923,(R Z1574 u15 15),(R u14 Z2336 14),(R u128 Z3304 128)⟩,⟨(R u21 Z1079 21),Z1808,(R u128 Z2478 128),Z3613⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4031,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u121 Z1277 121),Z2018,Z2813⟩,⟨⟨(R u79 Z557 79),Z4167,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u21 Z1456 21),Z2188,(R u121 Z3144 121)⟩,⟨Z956,(R u79 Z1599 79),Z2366,Z3321⟩,⟨(R u85 Z1111 85),(R (R Z1842 u44 44) u164 164),Z2606,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1133 21),Z1848,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4038,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2025,(R Z2829 u53 53)⟩,⟨(R u79 Z657 79),(R Z1470 u157 157),Z2198,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z968,Z1620,(R Z2378 u78 78),Z3328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1180,(R u101 Z1895 101),Z2655⟩,⟨⟨Z404,Z4067,Z404,Z404⟩,(R Z1339 u122 122),Z2054,Z2862⟩,⟨(R u79 Z762 79),(R u14 Z1510 14),Z2257,Z3231⟩,⟨Z1005,Z1749,Z2413,Z3491⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3901,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1203,(R u101 Z1937 101),Z2683⟩,⟨⟨(R u65 Z449 65),Z4113,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1375,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨(R u79 Z812 79),Z1541,(R u101 Z2310 101),(R u128 Z3293 128)⟩,⟨(R u21 Z1044 21),Z1782,Z2450,Z3545⟩⟩,⟨⟨⟨Z160,(R (R Z3938 u12 12) u76 76),Z160,Z160⟩,Z1235,(R u101 Z1986 101),(R u114 Z2790 114)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4139,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z1433,Z2156,(R u57 Z3106 57)⟩,⟨(R u114 Z928 114),Z1584,Z2343,(R u128 Z3309 128)⟩,⟨(R u21 Z1085 21),(R Z1814 u97 97),(R u121 (R u114 Z2516 114) 121),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1143 21),Z1865,Z2630⟩,⟨⟨(R u79 Z343 79),Z4047,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1316,Z2031,Z2838⟩,⟨(R u14 Z677 14),(R u85 Z1484 85),Z2211,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z972,(R (R Z1630 u64 64) u160 160),Z2383,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1189,(R u37 Z1907 37),Z2665⟩,⟨⟨(R u1 Z414 1),Z4072,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1353,Z2061,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u79 Z772 79),(R u14 Z1514 14),Z2266,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u114 Z1754 114),(R u79 Z2418 79),Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,(R u101 Z1941 101),(R u114 Z2687 114)⟩,⟨⟨(R u14 Z465 14),Z4120,(R u14 Z465 14),(R u14 Z465 14)⟩,(R Z1389 u123 123),(R Z2112 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z897,Z1554,(R u101 Z2322 101),(R u128 Z3297 128)⟩,⟨(R u85 Z1060 85),(R Z1791 u33 33),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3560⟩⟩,⟨⟨⟨Z174,Z4019,Z174,Z174⟩,(R u57 Z1248 57),(R u101 Z1997 101),(R u114 Z2796 114)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4152,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R Z1443 u76 76),(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨Z941,(R u79 Z1589 79),(R u14 Z2347 14),(R u128 Z3314 128)⟩,⟨(R u85 Z1104 85),Z1819,(R (R u114 Z2588 114) u122 122),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),Z1869,(R Z2642 u123 123)⟩,⟨⟨(R Z374 u136 136),Z4053,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1322,Z2042,Z2849⟩,⟨(R u14 Z684 14),(R u85 Z1493 85),(R Z2220 u123 123),Z3193⟩,⟨(R Z983 u81 81),Z1653,Z2390,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1194,(R u37 Z1912 37),(R u114 Z2675 114)⟩,⟨⟨(R Z429 u137 137),Z4078,(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2067 57),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u79 Z776 79),Z1518,Z2276,(R u128 Z3245 128)⟩,⟨Z1029,(R Z1760 u97 97),Z2425,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3925 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1221,(R u37 Z1961 37),Z2693⟩,⟨⟨(R u14 Z477 14),Z4124,(R u14 Z477 14),(R u14 Z477 14)⟩,(R Z1393 u123 123),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨Z920,Z1562,Z2332,(R u128 Z3301 128)⟩,⟨Z1076,Z1799,Z2474,Z3610⟩⟩,⟨⟨⟨Z183,Z4025,Z183,Z183⟩,(R u121 Z1268 121),Z2011,Z2806⟩,⟨⟨Z554,Z4164,Z554,Z554⟩,Z1447,Z2181,(R u121 Z3137 121)⟩,⟨Z945,(R u79 Z1596 79),Z2356,Z3318⟩,⟨(R u85 Z1108 85),Z1831,(R (R u114 Z2593 114) u122 122),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1167 85),(R u37 Z1879 37),Z2647⟩,⟨⟨Z400,Z4058,Z400,Z400⟩,Z1331,Z2047,(R Z2855 u117 117)⟩,⟨(R (R u14 Z692 14) u142 142),(R u14 Z1503 14),Z2251,(R Z3209 u122 122)⟩,⟨Z990,Z1727,(R Z2406 u15 15),Z3470⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3871,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1199,(R u101 Z1933 101),Z2679⟩,⟨⟨(R u65 Z441 65),Z4107,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1369,(R u57 Z2080 57),(R u128 Z2900 128)⟩,⟨(R u14 Z793 14),Z1530,(R u37 Z2290 37),Z3257⟩,⟨Z1038,Z1772,Z2435,Z3521⟩⟩,⟨⟨⟨Z141,(R (R Z3931 u12 12) u76 76),Z141,Z141⟩,Z1227,(R u37 Z1972 37),Z2768⟩,⟨⟨Z505,Z4132,Z505,Z505⟩,Z1425,Z2145,Z3052⟩,⟨(R u114 Z924 114),(R Z1577 u15 15),(R u14 Z2339 14),(R u128 Z3305 128)⟩,⟨(R u21 Z1080 21),Z1809,(R u128 Z2480 128),Z3632⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4032,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u121 Z1280 121),Z2019,Z2814⟩,⟨Z558,(R u21 Z1458 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R Z957 u17 17),Z1606,Z2367,Z3322⟩,⟨(R u85 Z1112 85),(R (R Z1843 u44 44) u164 164),Z2607,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1140 21),Z1853,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u79 Z331 79),Z4041,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2028,(R Z2830 u53 53)⟩,⟨(R (R Z669 u69 69) u78 78),(R u85 Z1475 85),Z2200,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z969,(R (R Z1627 u28 28) u160 160),(R Z2379 u78 78),Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2656⟩,⟨⟨Z405,Z4068,Z405,Z405⟩,(R Z1340 u122 122),Z2055,Z2863⟩,⟨(R u79 Z767 79),Z1511,Z2260,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u114 Z1750 114),Z2414,Z3493⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3903,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1206,(R u101 Z1938 101),(R u114 Z2684 114)⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1378,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨(R u79 Z813 79),Z1544,(R u101 Z2311 101),(R u128 Z3294 128)⟩,⟨(R u21 Z1046 21),Z1785,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3939 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u57 Z1239 57),(R u101 Z1987 101),(R u114 Z2791 114)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1435,Z2158,(R u57 Z3111 57)⟩,⟨(R u114 Z929 114),(R u79 Z1585 79),(R u14 Z2344 14),(R u128 Z3310 128)⟩,⟨(R u21 Z1086 21),(R Z1815 u97 97),(R u114 Z2580 114),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),Z1866,Z2636⟩,⟨⟨(R Z349 u69 69),Z4048,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1317,Z2033,Z2839⟩,⟨(R u14 Z681 14),(R u85 Z1487 85),Z2214,(R u128 Z3186 128)⟩,⟨Z980,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2385,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1191,(R u37 Z1908 37),Z2666⟩,⟨⟨(R u1 Z415 1),Z4075,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1355,Z2062,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u79 Z773 79),Z1515,(R Z2271 u76 76),(R u128 Z3239 128)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u114 Z1755 114),Z2420,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3922 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,Z1958,(R u114 Z2688 114)⟩,⟨⟨(R u14 Z466 14),Z4121,(R u14 Z466 14),(R u14 Z466 14)⟩,(R Z1390 u123 123),Z2117,(R u121 Z2939 121)⟩,⟨Z900,Z1557,Z2325,(R u128 Z3298 128)⟩,⟨(R u85 Z1062 85),Z1796,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3606⟩⟩,⟨⟨⟨Z177,Z4022,Z177,Z177⟩,(R u57 Z1251 57),(R u101 Z1998 101),(R u114 Z2797 114)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4153,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R Z1444 u76 76),(R Z2168 u122 122),(R u57 Z3124 57)⟩,⟨Z942,(R u79 Z1591 79),(R u14 Z2348 14),(R u128 Z3315 128)⟩,⟨(R u85 Z1105 85),Z1821,(R (R u114 Z2589 114) u122 122),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1158 85),Z1870,(R Z2644 u123 123)⟩,⟨⟨(R Z375 u136 136),Z4054,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1325,Z2043,Z2850⟩,⟨(R u14 Z687 14),Z1496,(R Z2221 u123 123),(R u128 Z3198 128)⟩,⟨(R Z985 u81 81),Z1712,Z2394,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3867,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1195,(R u37 Z1913 37),(R u114 Z2676 114)⟩,⟨⟨(R u65 Z434 65),Z4103,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2070 57),(R u128 Z2887 128)⟩,⟨Z777,(R u14 Z1519 14),(R u37 Z2278 37),(R u128 Z3246 128)⟩,⟨Z1030,Z1765,(R u79 Z2426 79),Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3928 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1222,(R u37 Z1969 37),Z2698⟩,⟨⟨(R u14 Z478 14),Z4126,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1421,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨Z921,Z1566,(R u14 Z2333 14),(R u128 Z3302 128)⟩,⟨(R u21 Z1077 21),Z1800,(R u128 Z2475 128),Z3611⟩⟩,⟨⟨⟨Z186,Z4027,Z186,Z186⟩,(R u121 Z1271 121),Z2016,Z2811⟩,⟨⟨(R u79 Z555 79),Z4165,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u21 Z1449 21),Z2183,(R u121 Z3138 121)⟩,⟨Z946,Z1597,Z2358,Z3319⟩,⟨(R u85 Z1109 85),(R (R Z1839 u44 44) u164 164),Z2594,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2652⟩,⟨⟨Z401,Z4061,Z401,Z401⟩,(R Z1336 u122 122),Z2048,(R Z2856 u117 117)⟩,⟨(R (R u14 Z695 14) u142 142),Z1504,Z2252,Z3211⟩,⟨Z992,Z1730,(R Z2408 u15 15),Z3471⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3872,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1200,(R u101 Z1934 101),Z2680⟩,⟨⟨(R u65 Z443 65),Z4110,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1370,(R Z2086 u33 33),Z2908⟩,⟨Z797,Z1533,(R u37 Z2296 37),(R Z3263 u123 123)⟩,⟨Z1039,Z1773,Z2437,Z3522⟩⟩,⟨⟨⟨Z147,(R (R Z3933 u12 12) u76 76),Z147,Z147⟩,Z1230,(R u37 Z1974 37),Z2769⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4134,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1427,Z2147,(R u128 Z3097 128)⟩,⟨(R u114 Z925 114),(R Z1579 u15 15),Z2340,(R u128 Z3306 128)⟩,⟨(R u21 Z1081 21),Z1810,Z2483,Z3633⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4033,(R Z193 u76 76),(R Z193 u76 76)⟩,(R Z1282 u81 81),Z2022,Z2815⟩,⟨Z618,(R u21 Z1461 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3155 u117 117)⟩,⟨(R Z959 u17 17),Z1608,Z2369,Z3323⟩,⟨Z1129,(R (R Z1844 u44 44) u164 164),Z2613,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3704,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1141 21),Z1854,Z2626⟩,⟨⟨(R u79 Z334 79),Z4043,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2029,(R Z2832 u53 53)⟩,⟨(R u14 Z672 14),(R u85 Z1481 85),Z2201,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z970,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2381 u78 78),Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1187,Z1905,Z2657⟩,⟨⟨Z406,Z4069,Z406,Z406⟩,Z1341,Z2056,Z2869⟩,⟨(R u79 Z769 79),(R u14 Z1512 14),Z2261,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u114 Z1752 114),(R u79 Z2415 79),Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3906,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1213,(R u101 Z1939 101),(R u114 Z2685 114)⟩,⟨⟨Z455,Z4115,Z455,Z455⟩,Z1381,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨Z883,(R Z1550 u78 78),(R u101 Z2316 101),(R u128 Z3295 128)⟩,⟨(R u21 Z1050 21),(R Z1787 u33 33),(R (R Z2457 u44 44) u176 176),Z3550⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4017,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u57 Z1242 57),(R u101 Z1995 101),(R u114 Z2792 114)⟩,⟨⟨Z528,Z4150,Z528,Z528⟩,Z1438,(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨(R Z930 u81 81),Z1586,(R u14 Z2345 14),(R u128 Z3312 128)⟩,⟨(R Z1102 u150 150),(R Z1817 u97 97),(R u114 Z2583 114),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3755,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1154 u151 151),Z1867,Z2639⟩,⟨⟨Z370,Z4049,Z370,Z370⟩,Z1319,Z2034,Z2840⟩,⟨(R u14 Z682 14),(R u85 Z1488 85),(R Z2217 u123 123),(R u128 Z3188 128)⟩,⟨Z981,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2387,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1192,(R u37 Z1910 37),Z2667⟩,⟨⟨(R u1 Z417 1),Z4076,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1358,Z2063,(R (R Z2883 u64 64) u184 184)⟩,⟨(R u79 Z774 79),(R u14 Z1516 14),(R Z2274 u76 76),(R u128 Z3240 128)⟩,⟨Z1017,(R u114 Z1757 114),(R u79 Z2421 79),Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3923 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1219,(R u37 Z1959 37),(R u114 Z2689 114)⟩,⟨⟨Z469,Z4122,Z469,Z469⟩,(R Z1391 u123 123),Z2135,(R u121 Z2940 121)⟩,⟨(R (R Z906 u17 17) u50 50),Z1558,Z2329,(R u128 Z3299 128)⟩,⟨(R u85 Z1066 85),Z1797,(R u128 Z2467 128),Z3608⟩⟩,⟨⟨⟨Z179,Z4023,Z179,Z179⟩,(R Z1256 u17 17),(R u101 Z2000 101),(R u114 Z2798 114)⟩,⟨⟨(R u79 Z550 79),Z4162,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1445 u76 76),(R Z2169 u122 122),(R Z3129 u53 53)⟩,⟨Z943,Z1592,(R u14 Z2349 14),(R u128 Z3316 128)⟩,⟨(R u85 Z1106 85),Z1822,(R (R u114 Z2591 114) u122 122),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R u37 Z1873 37),(R Z2645 u123 123)⟩,⟨⟨(R Z376 u136 136),Z4055,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1326,Z2044,Z2851⟩,⟨(R u14 Z688 14),Z1500,(R Z2222 u123 123),(R u128 Z3199 128)⟩,⟨(R Z986 u81 81),Z1723,Z2399,Z3445⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,Z1196,(R Z1931 u166 166),(R u114 Z2677 114)⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2074 57),(R u128 Z2894 128)⟩,⟨(R u14 Z791 14),(R u14 Z1520 14),(R u37 Z2284 37),Z3251⟩,⟨Z1036,Z1770,(R u79 Z2427 79),Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3929 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1225,(R u37 Z1970 37),Z2753⟩,⟨⟨Z479,Z4129,Z479,Z479⟩,Z1422,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R u114 Z922 114),Z1571,Z2335,(R u128 Z3303 128)⟩,⟨(R u21 Z1078 21),Z1801,(R u128 Z2477 128),Z3612⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4030,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 Z1274 121),Z2017,Z2812⟩,⟨⟨(R u79 Z556 79),Z4166,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u21 Z1452 21),Z2185,(R u121 Z3143 121)⟩,⟨Z954,(R u79 Z1598 79),Z2361,Z3320⟩,⟨(R u85 Z1110 85),(R (R Z1840 u44 44) u164 164),Z2600,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),(R u101 Z1889 101),Z2653⟩,⟨⟨Z402,Z4063,Z402,Z402⟩,(R Z1337 u122 122),Z2049,(R Z2858 u117 117)⟩,⟨(R (R u14 Z696 14) u142 142),(R u14 Z1506 14),Z2254,Z3225⟩,⟨Z995,(R (R Z1735 u33 33) u50 50),Z2409,Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3895 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1201,(R u101 Z1935 101),Z2681⟩,⟨⟨(R u65 Z446 65),Z4111,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1372,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨(R (R Z802 u12 12) u15 15),Z1537,(R Z2299 u173 173),(R u128 Z3291 128)⟩,⟨Z1040,Z1774,Z2439,Z3524⟩⟩,⟨⟨⟨Z151,(R (R Z3936 u12 12) u76 76),Z151,Z151⟩,Z1233,(R Z1983 u167 167),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4137,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1429,Z2152,(R (R Z3102 u122 122) u123 123)⟩,⟨Z926,Z1580,Z2341,(R u128 Z3307 128)⟩,⟨(R u21 Z1082 21),Z1811,Z2488,Z3635⟩⟩,⟨⟨⟨Z285,Z4034,Z285,Z285⟩,Z1288,Z2023,Z2823⟩,⟨(R (R Z644 u5 5) u15 15),(R u21 Z1462 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3158⟩,⟨(R Z962 u17 17),Z1609,Z2372,Z3325⟩,⟨(R u21 Z1130 21),Z1845,(R (R Z2615 u59 59) u179 179),Z3690⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
