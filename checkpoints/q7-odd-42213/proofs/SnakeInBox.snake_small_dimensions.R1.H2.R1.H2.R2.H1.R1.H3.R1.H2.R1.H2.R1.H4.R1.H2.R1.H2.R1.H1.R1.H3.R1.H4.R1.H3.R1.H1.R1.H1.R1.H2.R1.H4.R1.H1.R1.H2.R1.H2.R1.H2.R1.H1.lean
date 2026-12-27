import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2752835 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 1744981) (lf 9372081034554964132026)) (node (node (lf 918828892453707908) (lf 15772418144) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 123709890928797) (lf 3424553)) (node (lf 1319049) (lf 69823216705567) (lf 1153045214564843680) (lf 3375457)) (node (lf 15100813469) (lf 1679555) (lf 7449927759) (lf 9664495632))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (lf 3020201997) (lf 1098999269653250196) (lf 1720444884832075838)) (node (node (lf 7674638247921714299016) (lf 16644923512) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9002857885867424759972) (lf 53332690001999) (lf 3359031)) (node (lf 981871590655615122) (lf 680003) (lf 13208364209916567371814) (lf 3539303)) (node (lf 29139809902597) (lf 14832738501) (lf 1657385143260479568) (lf 10469802012))) (node (node (node (lf 11208302727) (lf 1597540) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 14832853203) (lf 141304291852512)) (node (lf 29139004465157) (lf 8254906427) (lf 123710025162911) (lf 3178821)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 7047274537) (lf 3408249)) (node (lf 3154452519) (lf 16040730831) (lf 2056403) (lf 126454441230366))) (node (node (node (lf 9731907717) (lf 14227955796) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 68725987057741) (lf 3326217)) (node (lf 99516339626117) (lf 851282596235411612) (lf 6510338129) (lf 3375445)) (node (lf 18144022470673) (lf 13356277897) (lf 1941739) (lf 3383707)) (node (lf 10920940892388331929608) (lf 15101206733) (lf 140754200461544) (lf 14362632278)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 6241820741) (lf 208915598884956)) (node (node (lf 87420906365063) (lf 15435874404) (lf 87420906365063) (lf 87420906365063)) (lf 12148170899) (lf 139103053717709) (lf 3195179)) (node (lf 12416458889) (lf 140200551768223) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 1335331) (lf 1925327) (lf 69826438291503) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 12080472116) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 14967038151) (lf 141304358887647)) (node (node (lf 5570207763) (lf 17047576702) (lf 5570207763) (lf 5570207763)) (lf 9002857885867424645268) (lf 53332689936415) (lf 3506487)) (node (lf 51129237069845) (lf 1728707) (lf 128108608413863) (lf 3342703)) (node (lf 55528894275589) (lf 14832738445) (lf 1657384043480219696) (lf 138548935098396))) (node (node (node (lf 1368199) (lf 1597547) (lf 1368199) (lf 1368199)) (lf 4228243471) (lf 14967070875) (lf 3195139)) (node (lf 10537312403) (lf 16845873339) (lf 140202699612375) (lf 3227975)) (node (lf 52231030431771) (lf 14430101703) (lf 66527500738601) (lf 3506553)) (node (lf 56627600613383) (lf 16040845519) (lf 1728691) (lf 138549069316126))) (node (node (node (lf 11342520453) (lf 139652204838996) (lf 11342520453) (lf 11342520453)) (lf 3288703017) (lf 51132995575837) (lf 3391773)) (node (lf 7822230220957683957892) (lf 1135011022027194524) (lf 12986944728738600452128) (lf 3539285)) (node (lf 53328528793617) (lf 14027366537) (lf 1941613) (lf 3506559)) (node (lf 97318121824393) (lf 1008921229322190992) (lf 1153058410180968632) (lf 1335396)))) (node (node (node (node (lf 1335443) (lf 11275165736) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 12544200348022960848916) (lf 9445872513900345131228)) (node (node (lf 927837190414786694) (lf 16912449636) (lf 927837190414786694) (lf 927837190414786694)) (lf 169328347856916) (lf 9298167940976811344076) (lf 3522861)) (node (lf 32437673631771) (lf 21475344432) (lf 59930162274341) (lf 3391845)) (node (lf 811043) (lf 5436448837) (lf 131407143362735) (lf 10940022812))) (node (node (node (lf 13221798021) (lf 139650057355316) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 8120967255) (lf 1153061708313116862)) (node (lf 1269907) (lf 20804157478) (lf 52232641437727) (lf 3350935)) (node (lf 10478164982626875768844) (lf 55531042021381) (lf 1044962122311188646) (lf 3457393)) (node (lf 99517413531813) (lf 6376005711) (lf 811059) (lf 92369580261406))) (node (node (node (lf 22541129293831) (lf 16912449603) (lf 22541129293831) (lf 22541129293831)) (lf 12819243183) (lf 1810525) (lf 3326211)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 122609976598687) (lf 3195211)) (node (lf 105014166282395) (lf 14430036103) (lf 15638257833) (lf 3375485)) (node (lf 127005338443943) (lf 1712209) (lf 16712114357) (lf 12080021539))) (node (node (node (lf 1384585) (lf 14362173526) (lf 1384585) (lf 1384585)) (lf 3288670225) (lf 123709890978005) (lf 3359007)) (node (lf 1761439) (lf 8523341883) (lf 141302345490593) (lf 3490135)) (node (lf 6509830173) (lf 114362498449544) (lf 8389501005) (lf 10939924496)) (node (lf 128105521160357) (lf 5839151123) (lf 8389615675) (lf 1335403)))) (node (node (node (node (lf 2483101701) (lf 139649252048936) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 1098999269653364932) (lf 9335178535360133824700)) (node (node (lf 82209907429036952849055752) (lf 136354877866086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103915996995749) (lf 9298167940976408625308) (lf 3424565)) (node (lf 120407194837147) (lf 21475229728) (lf 13134568226422339960868) (lf 3359079)) (node (lf 1859747) (lf 7315497029) (lf 1144045712696787118) (lf 13087506460))) (node (node (node (lf 2617319431) (lf 14362894422) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 189124053827668) (lf 141304358969569)) (node (lf 1220629) (lf 16711622837) (lf 140202833862875) (lf 3473729)) (node (lf 103914654638229) (lf 14295801989) (lf 7047274597) (lf 3391859)) (node (lf 774711505958748292) (lf 5302181903) (lf 2007267) (lf 116558836432926))) (node (node (node (lf 9731907719) (lf 117661971955796) (lf 9731907719) (lf 9731907719)) (lf 11745419407) (lf 68725718605909) (lf 3514795)) (node (lf 14295474325) (lf 103915996946589) (lf 9371954918371161129118) (lf 3342667)) (node (lf 14966579355) (lf 127008023044231) (lf 893035) (lf 3473789)) (node (lf 1035923583015338118) (lf 12396644407632502292496) (lf 2039929) (lf 1597603))) (node (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 97318457409680) (lf 121510733455517) (lf 3178789)) (node (lf 117658348568710) (lf 4228243487) (lf 141302345375905) (lf 3293529)) (node (lf 123705863954589) (lf 127557309071496) (lf 110016824868412175078228012) (lf 13087408144)) (node (lf 8560118009301034123428) (lf 14295916691) (lf 16980599003) (lf 16912449571))))) (node (node (node (node (node (lf 1106053) (lf 11274838056) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 5704933445) (lf 2072701)) (node (node (lf 1171471) (lf 136354475212896) (lf 1171471) (lf 1171471)) (lf 483379) (lf 139103322218701) (lf 3457321)) (node (lf 1515681) (lf 8523341871) (lf 1153045214430625952) (lf 3408225)) (node (lf 123705863938193) (lf 1794253) (lf 7449927727) (lf 126453501706256))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 1761367) (lf 1720444884831944766)) (node (node (lf 7674638256168252850312) (lf 16912449643) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9002857885867424759956) (lf 69825498701911) (lf 3408183)) (node (lf 981886983818403986) (lf 811075) (lf 13208337187768711561254) (lf 3309933)) (node (lf 55528894308389) (lf 15906480325) (lf 1657385143260479536) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 15435874371) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 16846135515) (lf 141304157634784)) (node (lf 46731190509573) (lf 11585104751532957909018) (lf 140202833862863) (lf 3195205)) (node (lf 8117414157133615939724) (lf 56630687883271) (lf 66527500754985) (lf 3424633)) (node (lf 56628003282983) (lf 14966972615) (lf 2056371) (lf 10604077086))) (node (node (node (lf 9731907717) (lf 15772319828) (lf 9731907717) (lf 9731907717)) (lf 3288719401) (lf 53332555702301) (lf 3211535)) (node (lf 117108525670533) (lf 1135011022429913260) (lf 6510338081) (lf 3391829)) (node (lf 2214846493) (lf 15638077639) (lf 1958123) (lf 3408255)) (node (lf 10920940892388331913224) (lf 14027432081) (lf 140754200461496) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 6241820693) (lf 208915598770268)) (node (node (lf 113810124972175) (lf 876644) (lf 113810124972175) (lf 113810124972175)) (lf 837768498751226002) (lf 121510330736797) (lf 3244331)) (node (lf 101165808386184) (lf 105015844126878) (lf 1053968771877191842) (lf 3539297)) (node (lf 303139) (lf 1794243) (lf 110621361574202983892762670) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 15772057652) (lf 13221601413) (lf 13221601413)) (lf 11879686285) (lf 122060220809414) (lf 1153061709118554334)) (node (node (lf 10109185075051814354963) (lf 138555109113976) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 4228276263) (lf 69825498701855) (lf 3522871)) (node (lf 51129505521685) (lf 1859779) (lf 131407143297191) (lf 3375473)) (node (lf 88253503491431971867082756) (lf 15906480269) (lf 1007715) (lf 139648446742556))) (node (node (node (lf 1630343) (lf 1925315) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 14698569883) (lf 3227907)) (node (lf 12147925139) (lf 12819325083) (lf 122610245099679) (lf 3293511)) (node (lf 10551960982613844549658) (lf 15503843527) (lf 8121032745) (lf 3539321)) (node (lf 6912598055) (lf 14966972559) (lf 1126034062429536434) (lf 139648580960286))) (node (node (node (lf 11342585993) (lf 123159664394326) (lf 11342585993) (lf 11342585993)) (lf 401453) (lf 68725718556701) (lf 3440925)) (node (lf 1302675) (lf 1564735) (lf 123710025212065) (lf 3359063)) (node (lf 6509830175) (lf 15637979273) (lf 8389501029) (lf 3539327)) (node (lf 101716168335497) (lf 1728595) (lf 2056315) (lf 15435874339)))) (node (node (node (node (lf 1597587) (lf 15771959336) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 121510330785989) (lf 9445872513900345131196)) (node (node (lf 927837191354310790) (lf 17046683748) (lf 927837191354310790) (lf 927837191354310790)) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 3457327)) (node (lf 50029859676187) (lf 21475344416) (lf 13134568226422340206660) (lf 3424613)) (node (lf 1351843) (lf 6241787981) (lf 140203773255855) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 14227767363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 8120967253) (lf 1148555359906676926)) (node (lf 1466515) (lf 20804255782) (lf 69825364418591) (lf 3375425)) (node (lf 88521223397525) (lf 11953868503918561476612) (lf 1071984270166769830) (lf 3482023)) (node (lf 95119098552453) (lf 7449747535) (lf 679987) (lf 98966650126366))) (node (node (node (lf 22541129293829) (lf 16913031292) (lf 22541129293829) (lf 22541129293829)) (lf 11879702671) (lf 53332555817045) (lf 3350935)) (node (lf 117110136283283) (lf 103916399665309) (lf 140202699579551) (lf 3244363)) (node (lf 12819112095) (lf 15503777927) (lf 16712016041) (lf 3391869)) (node (lf 127004935774343) (lf 6510223439) (lf 16980549845) (lf 12080930868))) (node (node (node (lf 1155085) (lf 15772336214) (lf 1155085) (lf 1155085)) (lf 401425) (lf 139103322218715) (lf 3408159)) (node (lf 1761415) (lf 516143) (lf 141302345474257) (lf 3539287)) (node (lf 6509830161) (lf 1044949476048404616) (lf 8389500973) (lf 92368640737296)) (node (lf 128105521225897) (lf 102157552558725185994768402) (lf 8523833435) (lf 1925283)))) (node (node (node (node (lf 4630618117) (lf 12080144436) (lf 4630618117) (lf 4630618117)) (lf 3288703013) (lf 990909030104334484) (lf 9445872510601273245884)) (node (node (lf 114910844690577) (lf 138553901154406) (lf 114910844690577) (lf 114910844690577)) (lf 103916265447589) (lf 1826911) (lf 3473717)) (node (lf 120407060603027) (lf 1597507) (lf 1892455) (lf 3408231)) (node (lf 1351717) (lf 14027432133) (lf 7449976881) (lf 116558702215196))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 6376104027) (lf 141304224751841)) (node (lf 29139004465171) (lf 16711622825) (lf 123710025195679) (lf 3506497)) (node (lf 121508719763613) (lf 117111747289221) (lf 66527500755045) (lf 3539315)) (node (lf 810740302977712260) (lf 7449862223) (lf 2007251) (lf 117658348077086))) (node (node (node (lf 11342520455) (lf 123159530176596) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 53332555767885) (lf 3547567)) (node (lf 12147925125) (lf 139100905971885) (lf 9371954918370892693662) (lf 3178833)) (node (lf 14966579343) (lf 8486466157489704943750) (lf 909419) (lf 3506557)) (node (lf 1384489) (lf 15101206735) (lf 25233924200) (lf 14227767331))) (node (node (node (lf 112710479126669) (lf 15033204832) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 139103053766813) (lf 3227941)) (node (lf 1319061) (lf 8523341871) (lf 1153045214564942032) (lf 3178845)) (node (lf 10805829777) (lf 647245) (lf 130307833036972) (lf 116557896908816)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 16980598971) (lf 16912769148))))) (node (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 5704933397) (lf 1711436586065690716)) (node (node (lf 43432789811215) (lf 138553498501216) (lf 43432789811215) (lf 43432789811215)) (lf 417811) (lf 123709890863261) (lf 3522857)) (node (lf 1515657) (lf 8523341855) (lf 1859683) (lf 3473761)) (node (lf 15100813457) (lf 1695939) (lf 8523735119) (lf 15771762704))) (node (node (node (lf 13221568645) (lf 12080414772) (lf 13221568645) (lf 13221568645)) (lf 11068532859376786243596) (lf 6376054855) (lf 1720444884026638398)) (node (node (lf 7674638256168252833928) (lf 16913358972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9002839869819446395028) (lf 53332690001951) (lf 3424567)) (node (lf 981886983952621714) (lf 1614019) (lf 13208364209916567142438) (lf 3211631)) (node (lf 55528088969221) (lf 13758931085) (lf 1657385143260282928) (lf 15771861020))) (node (node (node (lf 1171591) (lf 15436636262) (lf 1171591) (lf 1171591)) (lf 3154436111) (lf 14832853147) (lf 3162371)) (node (lf 46732801187861) (lf 12819341499) (lf 123710025097375) (lf 3293509)) (node (lf 8117414157133615890572) (lf 12027664488512300269574) (lf 8121032805) (lf 3449251)) (node (lf 2751782919) (lf 16040714439) (lf 1859795) (lf 15771877406))) (node (node (node (lf 11342520453) (lf 136353669906516) (lf 11342520453) (lf 11342520453)) (lf 401455) (lf 68725987057693) (lf 3457297)) (node (lf 117110136348821) (lf 1135011022429913244) (lf 6510321697) (lf 3424597)) (node (lf 53328528793629) (lf 14027382921) (lf 1925347) (lf 3441023)) (node (lf 101716168335525) (lf 123709085556881) (lf 136905574121656) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 11275108392) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 5704818709) (lf 141304224768189)) (node (node (lf 113811198713999) (lf 1925220) (lf 113811198713999) (lf 113811198713999)) (lf 1482805) (lf 139103053717661) (lf 3309867)) (node (lf 1269787) (lf 4228259873) (lf 59930162520101) (lf 3342691)) (node (lf 319523) (lf 1053962173398220994) (lf 140203773452495) (lf 86871887822876))) (node (node (node (lf 11074183301) (lf 136351522422836) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 6510272597) (lf 1153061709118554302)) (node (node (lf 1220755) (lf 139654620758136) (lf 1220755) (lf 1220755)) (lf 170428463464486) (lf 69825364451415) (lf 3359035)) (node (lf 51129237020685) (lf 1613893) (lf 1071984270166999238) (lf 3408241)) (node (lf 88255274378863047984037892) (lf 1695823) (lf 1007699) (lf 10603487262))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (lf 91277957943850287122137102) (lf 16846119067) (lf 3252619)) (node (lf 14295408787) (lf 12550824091) (lf 140202699612319) (lf 3342663)) (node (lf 10551960982613844549646) (lf 13893165191) (lf 16712016103) (lf 3187075)) (node (lf 6912532487) (lf 16040714383) (lf 16980582645) (lf 11274616867))) (node (node (node (lf 1187977) (lf 14362116182) (lf 1187977) (lf 1187977)) (lf 3288670225) (lf 68725718491165) (lf 3490077)) (node (lf 1761427) (lf 516155) (lf 141302345490641) (lf 3408215)) (node (lf 2214830097) (lf 15638077577) (lf 7315693645) (lf 85771570872336)) (node (lf 101716705222821) (lf 5839167571) (lf 8523849851) (lf 15436374118)))) (node (node (node (node (lf 873787397950718084) (lf 136350717116456) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 121510330785941) (lf 9445872513900345000124)) (node (node (lf 1187857) (lf 15435915366) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 9298167940976811344028) (lf 3375413)) (node (lf 87421711769747) (lf 175926021586976) (lf 13134568226422340206628) (lf 3457381)) (node (lf 1368227) (lf 7315529805) (lf 1144045712696983726) (lf 98966515908636))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 189122443133012) (lf 141304359002361)) (node (lf 12013756563) (lf 12416622761) (lf 105785658228184424664121374) (lf 3408193)) (node (lf 103914654638235) (lf 14295867589) (lf 1071983720075411622) (lf 3539313)) (node (lf 99517145063557) (lf 6375989319) (lf 1666398938913718322) (lf 10603749406))) (node (node (node (lf 1188959098322862084) (lf 17046683715) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040468655) (lf 68725987057755) (lf 3416479)) (node (lf 10537312389) (lf 139100906021045) (lf 140202699514015) (lf 3260747)) (node (lf 10671579279) (lf 127008023109831) (lf 136355080093864) (lf 3416479)) (node (lf 127005338427527) (lf 6510223437) (lf 16980549813) (lf 1597475))) (node (node (node (lf 24740957921293) (lf 136353804124246) (lf 24740957921293) (lf 24740957921293)) (lf 97318524493969) (lf 123709890977949) (lf 3490079)) (node (lf 14429708435) (lf 516127) (lf 123709890896033) (lf 3178841)) (node (lf 10805829789) (lf 127556637982856) (lf 68726792429645) (lf 98965710602256)) (node (lf 128104984289417) (lf 14430150867) (lf 8523833403) (lf 16643981347)))) (node (node (node (node (lf 2483200005) (lf 13087703092) (lf 2483200005) (lf 2483200005)) (lf 3288702989) (lf 1098999269653364884) (lf 2089087)) (node (node (lf 6493974569610265067656) (lf 139653412798566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996881045) (lf 53332690034775) (lf 3506485)) (node (lf 120407194820755) (lf 565315) (lf 61029942616103) (lf 3424615)) (node (lf 29140078370853) (lf 14832771277) (lf 7449944113) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 6376087635) (lf 141304291885304)) (node (lf 46731190509587) (lf 136351858458792) (lf 123710025162959) (lf 3522881)) (node (lf 6936696433977169445004) (lf 954875284410613892) (lf 57731273498665) (lf 3252619)) (node (lf 810742502000967812) (lf 14027448519) (lf 2007219) (lf 123155906297886))) (node (node (node (lf 1122439) (lf 14227898452) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 68725987057749) (lf 3383707)) (node (lf 14295408773) (lf 139100905971869) (lf 9371950412022486253726) (lf 3211601)) (node (lf 8191210140627843104910) (lf 14027382981) (lf 876643) (lf 3539325)) (node (lf 26940786663461) (lf 14027448465) (lf 141303956283577) (lf 14228414548))) (node (node (node (lf 95118293049477) (lf 126458870415456) (lf 95118293049477) (lf 95118293049477)) (lf 434227) (lf 123709890928845) (lf 3375401)) (node (lf 1220745) (lf 8523341855) (lf 1013431976714698912) (lf 3293535)) (node (lf 15100813471) (lf 12175328519692063703106) (lf 1957999) (lf 117657408552976)) (node (lf 8560118005452542083208) (lf 14430134419) (lf 17114816731) (lf 17046683683))))) (node (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 51132995624981) (lf 208915598884972)) (node (node (lf 9961593105863934074886) (lf 139653010145376) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550840499) (lf 139103322218653) (lf 3162411)) (node (lf 12416458901) (lf 140200551866527) (lf 6913040483) (lf 3490145)) (node (lf 1008894837821505680) (lf 1794255) (lf 8523735087) (lf 136349106503696))) (node (node (node (lf 10000375941) (lf 126455917625396) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 1540282755446358086) (lf 141304358985951)) (node (node (lf 1204243) (lf 17046683755) (lf 1204243) (lf 1204243)) (lf 9002857884217955877012) (lf 69825498701903) (lf 3473719)) (node (lf 1286173) (lf 1630403) (lf 13208364209366475784230) (lf 3285391)) (node (lf 55528894341157) (lf 15906611405) (lf 1657385142991847472) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 1925187) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 14967070931) (lf 3187075)) (node (lf 46732801122309) (lf 12685107355) (lf 140202833862815) (lf 3211591)) (node (lf 1302559) (lf 12027736546106338197510) (lf 7047258153) (lf 3473785)) (node (lf 6912548903) (lf 13893165199) (lf 1859763) (lf 136350046027806))) (node (node (node (lf 1122437) (lf 138552693194836) (lf 1122437) (lf 1122437)) (lf 3288719377) (lf 68725718556749) (lf 3490067)) (node (lf 117110136283269) (lf 1135011022429847708) (lf 6510223393) (lf 3490133)) (node (lf 2214846481) (lf 15638077637) (lf 2056427) (lf 3473791)) (node (lf 101716705222823) (lf 15101206673) (lf 140754200363192) (lf 819235)))) (node (node (node (node (lf 1597575) (lf 126455112319016) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 51132995510293) (lf 141304224522429)) (node (node (lf 113811198828687) (lf 16643981412) (lf 113811198828687) (lf 113811198828687)) (lf 169328347856932) (lf 139103053652125) (lf 3326251)) (node (lf 17044376608787) (lf 175926021586976) (lf 59930430971941) (lf 3375461)) (node (lf 417827) (lf 1679437) (lf 140203773452463) (lf 10469269532))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 8120885333) (lf 1153061709118423230)) (node (node (lf 10403094675) (lf 139654889193596) (lf 10403094675) (lf 10403094675)) (lf 20804255794) (lf 69825364418639) (lf 3391803)) (node (lf 10478164982626875818004) (lf 55531042086981) (lf 1071984270166999206) (lf 3441009)) (node (lf 88255274414894044026257412) (lf 5436465223) (lf 1007667) (lf 10940039198))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 9224371956933029675162) (lf 3293443)) (node (lf 99516339626131) (lf 16845856923) (lf 140202699579599) (lf 3162443)) (node (lf 10805829787) (lf 15503909063) (lf 136904835915945) (lf 3219847)) (node (lf 96218610196615) (lf 8781650092566125265038) (lf 16712114389) (lf 11275624488))) (node (node (node (lf 11342585993) (lf 126458199326806) (lf 11342585993) (lf 11342585993)) (lf 401449) (lf 105180088500219139439820828) (lf 3522845)) (node (lf 1302663) (lf 4228341791) (lf 123710025113761) (lf 3424599)) (node (lf 53328528777233) (lf 127557309087940) (lf 7315693613) (lf 86871082516496)) (node (lf 101716168319113) (lf 6107619411) (lf 8389615707) (lf 1925155)))) (node (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 121510330671253) (lf 9445872513899808129212)) (node (node (lf 82209907429036952849072140) (lf 15772467302) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 169328347742228) (lf 9298167940976811278492) (lf 3391797)) (node (lf 102815008792731) (lf 175926021586976) (lf 13134550210374361710628) (lf 3539301)) (node (lf 1466531) (lf 6241755205) (lf 1076488969238724782) (lf 10469531676))) (node (node (node (lf 1006706695) (lf 14362001475) (lf 1006706695) (lf 1006706695)) (lf 15906349229) (lf 189124053827670) (lf 141304359002337)) (node (lf 14161240211) (lf 136901614280873) (lf 123710025195735) (lf 3440961)) (node (lf 121506840682651) (lf 13758931077) (lf 1908841) (lf 3359091)) (node (lf 810742502202319010) (lf 7449731143) (lf 2056437) (lf 13087522846))) (node (node (node (lf 1188972292462395396) (lf 17047249022) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 12819226791) (lf 53332555816989) (lf 3449251)) (node (lf 12147990677) (lf 139100906021021) (lf 9371954918371161194654) (lf 3293515)) (node (lf 12819095707) (lf 127007486173319) (lf 1925227) (lf 3441021)) (node (lf 783718705347707014) (lf 6510223377) (lf 16443416757) (lf 1335363))) (node (node (node (lf 42333143965709) (lf 138552827412566) (lf 42333143965709) (lf 42333143965709)) (lf 97318457409704) (lf 139103053766869) (lf 3522847)) (node (lf 14429708423) (lf 1040447) (lf 141302345474209) (lf 3227993)) (node (lf 88521357631633) (lf 127557309087880) (lf 68726792429613) (lf 9664225296)) (node (lf 6789194545579406164104) (lf 14698586323) (lf 17114833147) (lf 16644333688)))) (node (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 1098995421161226388) (lf 1720444884832075870)) (node (node (lf 7674566190327676371080) (lf 16643981419) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6936804533563976614036) (lf 69825498701915) (lf 3522869)) (node (lf 837756402579759250) (lf 581699) (lf 13208364209916567371846) (lf 3457383)) (node (lf 55528357437477) (lf 15906513101) (lf 7315529777) (lf 123155772080156))) (node (node (node (lf 1122439) (lf 819267) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 14967087323) (lf 141304291885280)) (node (lf 46732801122323) (lf 1531963) (lf 140202833862871) (lf 3547567)) (node (lf 8117288054694580748428) (lf 1630279) (lf 8121032807) (lf 3375481)) (node (lf 1368103) (lf 14966989007) (lf 2056419) (lf 10604019742))) (node (node (node (lf 11342520455) (lf 126458065109076) (lf 11342520455) (lf 11342520455)) (lf 16040452239) (lf 53332555767837) (lf 3178761)) (node (lf 14295670933) (lf 139100905906333) (lf 1843297) (lf 3277139)) (node (lf 1318945) (lf 15637995717) (lf 1007723) (lf 3359103)) (node (lf 10920940892388331929636) (lf 123709085573265) (lf 141303956185273) (lf 14362001443))) (node (node (node (lf 112710479093893) (lf 15033262176) (lf 112710479093893) (lf 112710479093893)) (lf 3959857203) (lf 139103322218709) (lf 3408169)) (node (lf 1515669) (lf 8523341883) (lf 1153045214564941984) (lf 3318163)) (node (lf 10805813393) (lf 1695949) (lf 8523735143) (lf 123154966773776)) (node (lf 8560118009301034123400) (lf 14698569875) (lf 17114816699) (lf 17046986878))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x58c458c2f50625 0x2164218885a9167 0x10cc217886a916b 0x16f415448b5916a) (w 0x3840da829f853e 0x22de2f686228553 0x16b431148b9860a 0xdce2a883729177)) (q (w 0x22f602e80670029 0x1cb4388c7550e21 0x186c2db8616917f 0x186e267842a8c2f) (w 0x1a82375c7610dd5 0x12ac45c48c18ec2 0x23163aa87529187 0x1882463c1c10559))) (q (q (w 0x170431548c98afe 0x4cc057811e9197 0x51416381248267 0x16bc15748cd827e) (w 0x1d9435488cf8c46 0x1bbc37886570cb2 0x10842dd841a91a3 0x10862e0841c8837)) (q (w 0xaba469c5d30c22 0x17dc30848d584fa 0x1d7a46cc5d311af 0x23763a888db8ec2) (w 0x12cc46fc6090c46 0x3bc00a48e18bda 0xce420f48e381d6 0x16dc473c0e711cb)))) (q (q (q (w 0x231439648e98b82 0x23b62d0860511d7 0x235e2e6863511ad 0x23be416882f1062) (w 0x23c62e885d51155 0x19a2479c5070a3d 0x1d8439f46698eaa 0x37c20e48f58ebe)) (q (w 0x154c2e685e891ef 0x20bc2f4c63b0576 0x23e641688231002 0x23ee34c87450cd5) (w 0x1b4247ec7550d69 0x198e1be86630e9e 0x16d247fc5f70c29 0x178239bc65d0e6e))) (q (q (w 0x18d42f349018b9e 0xae440a49038aa6 0xb6c30a4905856a 0x1782483c6370bee) (w 0x220c2a689098c6a 0x242e43e8887110a 0x220a486c7450d31 0x221c40588851206)) (q (w 0x243e46086949207 0x1b8a488c5530bcd 0x23ec14a49138eaa 0x1c2438348fb8262) (w 0x245647e86968e0f 0x1b9248bc5cd0bc5 0x4c4208866b0e8a 0x1b9619a84188cd7))))) (q (q (q (q (w 0x241440082bb1059 0x24662fb8612920b 0x188a48dc5d711ed 0x1d84359491d85ee) (w 0x248631b88fe923f 0x1aca491c53b10f5 0x249e15689259182 0xc3c35b890d052d)) (q (w 0x1e9c15d87929253 0x24b60d882169257 0x24be3ca80df0f35 0x91612482450559) (w 0xa4a124c3350835 0x37c400493184fa 0x1caa49ac8071267 0x24e638c89378ec2))) (q (q (w 0x24ee2e885cd105d 0x219249ec5530bc9 0x19b249fc82d01be 0x174c432466d8cb2) (w 0x37c41749418b9a 0x174c40f494390ce 0x20c406f8868928b 0x25162ea8944928f)) (q (w 0xdf434686ff0dad 0x173441649498406 0xa24151494b8baa 0x1a3a4a7c0d3129b) (w 0x1d02347c2030ca6 0x10724a8c6970eaa 0x16c428b495387ea 0xb742ea861492ab)))) (q (q (q (w 0x202415a882092af 0x35c06c881e92b3 0x174c20e492f925e 0x5d43d8495b891a) (w 0xdd41cd837692bb 0x2586113821692bf 0x524b1c7550d2d 0x1a72427c7f7109e)) (q (w 0x1d7a4b2c6e70e12 0x259e18b891f923e 0x1b9a4b4c9150631 0x13c430a46e78e12) (w 0x6040ba87bc92d7 0x64c0ca81fc92db 0x25c63a2874292df 0x25d62ed89738d6e))) (q (q (w 0x11fc27f4977862e 0x1d8438c497982fa 0x20624bec70f12f7 0x17cc311497f8576) (w 0x260e2fc844e9303 0x140a346c68d0405 0x131c280498588a2 0xaec441498782fa)) (q (w 0x24dc3af49899016 0x7fa4c5c621126f 0x255a4c6c55103a6 0x46c227498f890e) (w 0x1edc00a411b87fe 0x3cc07683ff8f5e 0x238c3dd47af81e2 0x1ebe3d787e11072)))))) (q (q (q (q (q (w 0x1ee23dbc4650261 0x238e41a87dd11c6 0x1d5a4c8c9250625 0x1d143ab490d921a) (w 0x26562b5860a9327 0x9224cbc4650c11 0xe7420d49998916 0xe3445e833506f2)) (q (w 0x18fa4cdc3f707f2 0x10fc23b84430c66 0x107c20e8335071a 0x524cdc3271336) (w 0xc9c4cd80dd019a 0x267648a82909337 0xc624cfc16b0f5d 0x68c43649a184de))) (q (q (w 0x1ad432a8697051e 0x267c4d1c27d1342 0x208415d8809000a 0x14a41a785e50572) (w 0x1e7403c809c934b 0x57c0b981710efa 0x269445e80151346 0x75c4108259049e)) (q (w 0x179415d82b91012 0x14a40268195064e 0x1d5c3044259869e 0x1a6443c86570bda) (w 0x9f412b828f0c5a 0x177440481d70346 0x20842db81950576 0x21dc22e886d0ba2)))) (q (q (q (w 0x22f62e788590b9a 0x9844d1c15f0631 0x202403882010216 0xa3c05c819b0346) (w 0x1ad434c827d0522 0x1d4c3ab86550cae 0x5bc2744699932a 0x117445e869882df)) (q (w 0x21dc410885910da 0x9642e685d10b9e 0x14ac294804d069e 0x1a6646e860684b3) (w 0x22f617a89271165 0x1822493c8c10ea1 0x1acc3a8831309ca 0xbdc15686a10ec2))) (q (q (w 0x249c15649a58bda 0x269e2f682f70c12 0xab24d4c2b9103d 0x1acc18949ab85ee) (w 0x3540648014935b 0xbdc4c882ac935f 0x26ce47e87529363 0xbd430589b58626)) (q (w 0x21a24dbc56b02d6 0x95c316827d134a 0x16dc2e681d710ce 0x179c2f089a90576) (w 0x19fa4dcc1bf032a 0xa3c0ef86970eaa 0x26ee0d1826f0a8e 0x98418c89250561))))) (q (q (q (q (w 0x182c0cd84e50402 0x9f434b8753051e 0x26fe35182b0937b 0x201c03889bd0caa) (w 0x21742ee856b1376 0x6fc2e8881f04fa 0x35408549bd885a 0x1a043a286b69383)) (q (w 0x10b44de89b89387 0x134294852b04b2 0x197435082b0937b 0x21724e2c6950cbb) (w 0xaec13e88071376 0x219c4de85e51352 0x14a412c842d037e 0x1bc445d8426937b))) (q (q (w 0x1aa432b86590eca 0x128c13e82ad0d4a 0x179443489a905ee 0x26e44de85cd0c6a) (w 0x14a402681bf067e 0x96612c842d0a56 0x1aac213865b0de5 0x6541a5899a8caf)) (q (w 0x95c2958529009a 0x137c15d81d70422 0x17842f2804d032a 0x96629482590b9e) (w 0xc5a32cc7450ddd 0x22ee0b586ef85fa 0x1a924cdc5f70c55 0xab4352c7650e8a)))) (q (q (q (w 0x1cf432549b98c46 0x85a4dec0010d16 0x1d1434049c785b6 0x271e16a89c68d03) (w 0x272632a87530c11 0xa3a496c92d0549 0x16ac28a49cb84fa 0x46423d844e939b)) (q (w 0x27461438216939f 0xab24e9c5b10559 0xb7c10b49d584fa 0x68c28b42d785ae) (w 0x1946329865085bf 0x2532329c7090de1 0x68c0ef40cf819e 0x18124a6c5470de3))) (q (q (w 0xbdc4ea49d78bda 0x26e617b89b893b3 0x18224edc5f90b95 0x245418949dd936a) (w 0x17824f0c29113bf 0xc5a4f1c62d0b6e 0x17fc10b49e584de 0x27a64d9860693cf)) (q (w 0x181a4f5c26f03c1 0x166c30349ed8ae6 0x1934325800093df 0x19361cc86048c97) (w 0x1aaa342c65b0d09 0x27c615686ab8cb6 0x1a7a4f9c1d1042d 0x26f410149f58cb6))))))) (q (q (q (q (q (q (w 0x1a2e3458202937b 0x144a4fbc2eb0c65 0x1b4c1be49f98b56 0xb6416982168da7) (w 0x27ee4d9860a85a7 0x159c2e182c91259 0x1cc63998730925b 0x27f644886351125)) (q (w 0x113a4ffc5c3054d 0x28062fe84cd0232 0xa6e14d822f036d 0x19fa4a6c26f1299) (w 0x196c39a4a038e22 0xa8a32dc6bd0b52 0x2d41454a05845e 0xa2e2d78622816b))) (q (q (w 0x19140004a079356 0x68c44846458c8e 0x1ad418c46479276 0x282e39986829413) (w 0x18ca4f3c56713cd 0xaca506c5fd099a 0x17dc3164a0f85ea 0x1b8e47e86e29423)) (q (w 0x107247ec27d0561 0xbdc4ee4a1388a2 0x26444ea4a158bda 0x285e08a81409323) (w 0xa4450cc5af0c11 0x195434b87531437 0x202425188188cab 0x1d4e18386328d2f)))) (q (q (q (w 0x286a50ec5af0521 0x27a50dc75b0d3a 0x173c2f24a1f80c2 0x288e3b0867c9443) (w 0x123420e4a258d42 0x28a61368788944f 0x2672515c2bb102d 0xaec2f3499d818a)) (q (w 0x28be17a89d4945b 0x188a4efc9df051d 0x15ac3024a3185fa 0x28d615d8a209467) (w 0xb8a50fc079143d 0x17fc3a94a37858e 0x1d4e038810a8bff 0x26bc0eb8a398576))) (q (q (w 0x26be0268327032a 0xc6251dc2730629 0x1ccc3ac4a3d84da 0x25342d786830c0e) (w 0x26b2341c56b1376 0x17442f249ad82be 0x8241744a3f8572 0x24dc2d142e585ca)) (q (w 0x17b448e42e98c3e 0x224a521c4a31483 0x20644578a458d06 0x28fc15d85cd1062) (w 0x291e0df85e70bc2 0x95c2f382bb03ad 0x1340ca8a4713c6 0x243e487829093c7))))) (q (q (q (q (w 0x291e18b89250565 0x14ae294852b13c5 0x179415d8a451031 0x278e31d88af037e) (w 0x271613e81bf1389 0x3143d58181135d 0x74413e89c50522 0x224c43486831032)) (q (w 0x14a40df89e30b9e 0x964443863b115e 0xcb420d49c58a56 0x271451f883093c7) (w 0x1a0c43d49c58a52 0x1a0e44281bf1046 0x1a0a522c68503bd 0x96431a8529147e))) (q (q (w 0x1a0e29589c50c72 0x1792524c3f5083d 0x96429485d91312 0x1a0c29589c50c72) (w 0x292e3b0870e8a53 0x26ba526c15f0625 0x1a843cf8761135a 0x6fc17a8a2f117a)) (q (w 0x5d451c46a184fa 0x11ac05c879f135b 0x1d4434a860b0522 0x1ef413e81bf0cba) (w 0x1a0c40581d10d42 0x21ec2b585cf10b6 0x221429485d11046 0x14ac4e286350c72)))) (q (q (q (w 0x12cc518452984b2 0x1a0e2d885148a57 0x1d1434f87130526 0x1a7e3ae87570d7e) (w 0xa82350c98b0b45 0x8b430985c3044e 0x262e2bf861e845b 0x26be08881131291)) (q (w 0x169a3afca4b0ebd 0x1d143b249c5926e 0x292e2e785e29463 0x10aa527c9930e25) (w 0x12dc2154a51897a 0x131c3174a5387f6 0x1b0e3a786c294ab 0x82414381b90541))) (q (q (w 0x29661e2859894af 0x179252dc2310289 0x1d143974a5d8a9a 0x297e290871d0b46) (w 0x36c08580230549 0x298e25988b894c3 0x140a532c8bf0b45 0x29a62418a6787c2)) (q (w 0x1c72389c7450e25 0x1ccc38f4a319462 0x5260a4812e8e3f 0x29ae25b847509fd) (w 0x1c624c2c3d11309 0x19c4e047199446 0x29b62b586069447 0x1f22537c57d0c55)))))) (q (q (q (q (q (w 0x29c643b88af0966 0x1c524b2c9650821 0x114420d47158e66 0x29d606b829e94e7) (w 0x148a3a1c9930e85 0x45c1684993867e 0x84011829e822f 0x95c02481d685a3)) (q (w 0x2586128896094ef 0x107a53cc0430a61 0x23ac2d44a7b81be 0x171c1524a7d8c0a) (w 0xfd453d4a7f8b72 0xe7c2814a818bae 0x2a161d580809507 0x26ba328c6510001))) (q (q (w 0x584097813100ea 0x4c62f68a7c80eb 0x2382543c0890145 0x83c17348e185fa) (w 0x2a2e235860a9513 0xc54546c91f0c49 0xc52548c57f151f 0x141c2904a938d6a)) (q (w 0x2a5e1a98376952b 0x3e2502ca050549 0x109a54cc0050006 0x2a4254dc7690ca6) (w 0x168a54ec4b305fa 0x11ac4704a9f8afe 0x2a8627b810a91c3 0x51235ec6bf0d79)))) (q (q (q (w 0x141c2914aa38052 0x2a9e2f68608954b 0xa92554c08b079d 0x1d1438e4aab8372) (w 0x1d1623f841c8e3b 0x107a556c49b09fd 0x27ec18a4aaf804a 0x259c2954ab18ad6)) (q (w 0x19da559c2fd0bda 0x1a6445b46778d7e 0x2ad62f686208d33 0x17241d18a050af5) (w 0x11fc47b841b11a6 0x158446948f781be 0x23de06f847f11ee 0x279c10b83070c5d))) (q (q (w 0x2ae614480f8956f 0x2aee01482310371 0x2aea53bc19514ed 0x159c3004abb8326) (w 0xd6e193835a8c03 0x16522cbc5630b2d 0xcac28545958ac6 0xcf6192833c8a17)) (q (w 0x7620ebc19503ad 0x158c2cc41d9832a 0x15ee2b0857a8b33 0x6ea0dcc1930371) (w 0x64c0de41bb8326 0x6de0c981b6837b 0x191a14dc1930535 0xb3405a46478b9a))))) (q (q (q (q (w 0x25860c98960816b 0x15e252cc56314b1 0xc841f945798ab2 0xd1618f834487e7) (w 0x6aa1a3c31f068d 0xc7419941ab8316 0x162e2ad858a8667 0x6b2284c55d0a11)) (q (w 0x62c0d741ad8316 0x241e2ea8906835f 0x287a4c6c05f1319 0x175c53d4a1f82fe) (w 0x8b616d822c94f7 0x295a496c5b71259 0x193c0004a578426 0x632480008c9f))) (q (q (w 0x80a055c6670155 0x1a2410146498d0e 0x89634882248407 0xb0a126c6930499) (w 0x1abc16146678d5a 0x1a1e367837c8587 0xdf2344c6d106f9 0x1b5c1be46918daa)) (q (w 0xdf636c837c8d27 0x14221f9c6df07e5 0x1ce42da45098e1a 0x16d639d85b48d5b) (w 0x199a338c7610ce1 0x1d5416146678ec2 0x1ab63aa86ac8587 0x932332c7330cc9)))) (q (q (q (w 0x1c2433a424d8e66 0x2ae38480aa8ceb 0x892337c6bf0cdd 0x1d3432442258d7e) (w 0x1a1e3a686868c93 0x80a000c74f0001 0x1d3c34442038e9e 0x19ee39e867a8d13)) (q (w 0x1bda357c73d0d91 0x1c9c34846bf8e7a 0x1b1637f86c48d23 0x1be2364c6ff0d95) (w 0x1bfc37e46cb8dfe 0x193e37f864e8d9f 0x1982349c6ff0d25 0x212c00a46618d62))) (q (q (w 0xe161c280148d63 0x52194c3290029 0x1f5400a4325864a 0x1b5642480148da3) (w 0x5218dc31b0029 0xcac00a4327864e 0xe061c080148657 0x521c5c38b0029)) (q (w 0x210400a46d7900a 0x1b7e41a80148db3 0x5237bc8530029 0x20e400a46f990ae) (w 0x1bfe42280148dfb 0x52384c83d0029 0x1de400a470d903a 0x563cc80148e4f)))))))) (q (q (q (q (q (q (q (w 0xe32009c0130719 0x241c647338fb2 0x3e007838c8013 0x1ac21c6c7f30e65) (w 0x66428546b18fe6 0x2d60cb80b48a17 0x1b52368c1890da1 0x1f5c18d46d58fe2)) (q (w 0xcae0cc832a8637 0x1b5a284c1910a11 0x1fa436c46d78f9e 0x1b7e3ee86de8db3) (w 0x1be237bc7fb0ded 0x1f8437e46f98ffe 0x1bfe3f686fe8dfb 0x1c32384c7e50e11))) (q (q (w 0x1dc4393470d8fa6 0x563c880148e4f 0xc62116c5d50459 0x2494187473392ea) (w 0xa3a39cc2f511aa 0x25da39dc1a312aa 0xce4194473d85fa 0x11fc20e841b07f2)) (q (w 0x9fc4de474d8ba6 0x1c4439d427f8502 0x4c427428192c6 0x1cee4508009001e) (w 0xa3a3a7c6550d69 0x1d5c4fa87130d06 0x151c2b586070eba 0xbd415746838346)))) (q (q (q (w 0x1d8635582ae8eab 0x9f41828a630ed6 0x12e4261800e8ee3 0x1e4611b86148ef3) (w 0xe8c2e087998af6 0x174c20e841b0fab 0x201623f87d991a6 0x1d8c40ec8c514d9)) (q (w 0x20e62f68a63106b 0x26340fe82270379 0x235241ec1d30aa2 0x25441484841860a) (w 0xc4a422c27d0bb6 0xbf4424c5db12e6 0x33406e86d69097 0x18bc12e830a90a7))) (q (q (w 0x209a42bc5f71336 0x9f43aa49518afe 0x25ce139897692ab 0xa924dec9751165) (w 0x15144124abd836a 0x2b062a28892957f 0x2172561c5451121 0x1e643084ac58a8a)) (q (w 0x2b1e1fc83248f33 0x2352564c41b1236 0xbd4565c27d121e 0x1a6c38a8514959b) (w 0x1a0c14785ab159f 0x2b462b581a30a8e 0x2b424b4c969051d 0x2472341c6830b5e))))) (q (q (q (q (w 0x9ec1574ad38bea 0x2b5e01682a095ab 0xcca52bca57050e 0x1a1c0d286c18d82) (w 0x11841e985150a26 0x16a42d585ef08ba 0x23143988a6d0c16 0xc6435a86b90e22)) (q (w 0x1a1e137856b0a8e 0x2b6614f8abb0289 0x231428a85ab0c09 0x8cc2bd4adb8e22) (w 0x2b7e2fb862e95bb 0x295e1438a570545 0x141c2bf81c70a41 0x2b8e24f898095c3))) (q (q (w 0x2b961e983d506f9 0x1682573c5c30c31 0x71c54a4ae98ada 0x45e143811695d7) (w 0x2bb62ac855b0b45 0x2bbe0c6818b03bd 0x17e426583fb139d 0x1a4c3918578939f)) (q (w 0x1c8e14282ae8af3 0x2bc62a58547111d 0x15ea579c4d315bd 0x132439d4af5874e) (w 0x2be6269842a95ef 0x141c57dc1c70a45 0xc14255862495fb 0x1234072841c95ff)))) (q (q (q (w 0xe9c30a4b018baa 0x2c0e1a4861a874f 0x1072372c4890dc9 0x15fc28f4b0581ce) (w 0xd3c44c8b078a0e 0x16bc1564b09867e 0x2c360e282b09617 0x22a4004800f0df1)) (q (w 0x1e403180a4961f 0x2a1e02c8a869623 0x18c00483dd0149 0xc043114b1380f2) (w 0x2c5633b814a8603 0x144a58bc8db119d 0x20fc4288b198ad6 0x228a58dc31d0646))) (q (q (w 0x2c762ac855f0c0e 0x2b6a58fc5ed14d9 0x1812590c56b08ba 0x17c43044b238abe) (w 0x239e2eb88e6964b 0x2c9e07a80f7109d 0x2c2c11f82410c41 0x10aa585c23f047a)) (q (w 0x157428a4b29869e 0x158c12d89c69657 0x15645914b2d832a 0x2cbe4fc86049647) (w 0x2a52598c5750722 0x1d1a11ec241047a 0xe4419942418e2a 0x2cce28385128667)))))) (q (q (q (q (q (w 0x14b259ac5d710cd 0x15a43084b37869e 0x2cae2ac8b2a9673 0xc924fcc9f90c0d) (w 0x3c36c4b3b8062 0x182a59ec0090026 0x190c3174b3f843e 0x2cd62ea8b349683)) (q (w 0x146259dc1931675 0x17d43104b438336 0x107c1d08496968b 0x2d260098326968f) (w 0x1a325a5c1a50a2d 0x1bf2131c26304d2 0x21cc0098009001e 0xc5c4e181e0969b))) (q (q (w 0x2d3e2df86329387 0x2aaa5a8c6ab0565 0x175c14480d3140a 0x1af41894aab91ce) (w 0x2d56518862496a7 0x78258bc8c1162d 0x236c3114b578e32 0x2d6e527851296b3)) (q (w 0x15d41c88b5d8c0a 0x2bac1db852296bf 0x2d860e385070a7a 0xdda594c3f51651) (w 0xb2452b4b63869e 0x26d64da8aa68593 0x295e31585bf0a59 0x27725b2c6ab0e41)))) (q (q (q (w 0x27a418949dd88ca 0x2d9e501851693d3 0x2c3e4548013161d 0x2da643484d30f71) (w 0x281e46088db140d 0x141c0e38b570a45 0x18d448c4b578a7a 0x65c0c982a096d7)) (q (w 0xd241a88b4896db 0x1acc46082ae9693 0x14ca5b8c5af16df 0x2dce1a78b290c52) (w 0xde25bac3f511cd 0x18125bbc3e3066e 0x27ec18c4b798bde 0x13442154b7b8ae6))) (q (q (w 0x1641bb4b7d8692 0x257c19e837496ff 0x65c4ed838c9703 0x2c5a4edc32b064e) (w 0x96c0eb4b8385ee 0x2dda5c2c5310a5a 0x257c1f44b7780c6 0x142c2e54b8786ee)) (q (w 0x2e2e1df83769713 0x15942854b87970e 0xddc012836e8a17 0x2e3e19e836e971b) (w 0xbdc5c186b3062d 0x2e4e0e38a469723 0x2b5c1514b9585ea 0x2e5e12e859695af))))) (q (q (q (q (w 0x2daa5cccadf1336 0xfc1b843a7874e 0x2e7617a8a469737 0x18c19b83e306e1) (w 0x2e865b282b2973f 0x145454a81dd0b45 0xcf41b84ba38e62 0x2e9e3558ad4974b)) (q (w 0x12ac5d4c2fd151d 0xc5c38e86b69757 0x2ebe1e08598975b 0x6aa11ec23d062d) (w 0xf41a24bb18cf6 0xbcc0e582ac9767 0x2ede0e682b0976b 0x2ee61d983af0a3d))) (q (q (w 0x14ba5ddc4c90855 0x2ef630e852d0a52 0x12525dfc0b10249 0x140224ac4990706) (w 0x2f06262849987b6 0xba25e1c6ad0ec5 0x18b2174c57f0bda 0x18ec48b4bc58b2e)) (q (w 0x2f26036810a978f 0x24a5e5c6390bc5 0xd6a5e6c3cb008a 0x173c20f4bcf8786) (w 0x15ac2f686a097a3 0x19c06d810a8d43 0x3ac07786d697a7 0x25ae275896a97ab)))) (q (q (q (w 0x27e25ebc47f0835 0x1b9c2084bd98ad6 0x29e60208a788dcf 0x2d6e2b58b5b0c15) (w 0x1d8a5edc5451019 0x42a4e4c5ed1392 0xf5c2d44bdd80c2 0x2f8602e832897bf)) (q (w 0x12ac5f1c57f0c49 0xf740504be585fa 0x2fa601881b897cf 0x42a527ca4f0c15) (w 0xce40dc4beb807e 0x2fbe50281b897db 0x175c1514bf1854a 0x32406a86d697e7))) (q (q (w 0x14b412c852e97eb 0x2fe65f6841a97ef 0x124a58cc5071631 0x24dc2d0449386fe) (w 0x2fee1fa8418926f 0x237e2f6846b11bd 0x2725feca310c41 0x14e428a4bff8452)) (q (w 0x2cfc18c4c018a0e 0x6340c782ac967f 0x3016460873e9807 0x1c7c0e385410a45) (w 0xabc15d86a71006 0x301e191831f05ea 0x1ed2604c3390831 0x210c6038c0b81e2))))))) (q (q (q (q (q (q (w 0x1124225842b069e 0xbdc42a4c0784fa 0x303e2e78c08981b 0x301e60382b91035) (w 0x18e4608c9b510a9 0x304c3178c109827 0x47c165816305ea 0x1124226812708d6)) (q (w 0x6045114c118f6a 0x2f1c4288c110f2e 0x112c2228c0f1066 0x30561a788429827) (w 0x1acc46082b3038e 0x5fc3bb826d062e 0x12ac5c84c179446 0x18d413788551833))) (q (q (w 0x306e0b585cd0bc6 0x1e5c4ee8b711165 0x5ac60d8851182e 0xc140a54b7185ea) (w 0x230c255876b0cee 0x304c5b8883a982f 0x2c418d80f10f6a 0x301c224844b0856)) (q (w 0x270603289c096e3 0x57c18d81650f2e 0x210a0b2c0b11816 0x1da42f28be50a9e) (w 0x52c42886750b9a 0x3c43da84ab182e 0x200c603810d02ca 0x304a0b2c2f716e2)))) (q (q (q (w 0x20ec058831b01e2 0x30520b2cc0702ca 0x20fc22e8b5b0a72 0x18e431a883b10a2) (w 0x303c41985530bce 0xc7421580b10636 0x1114224844b0646 0x21545b88803180e)) (q (w 0xa2459d416582ca 0x1ed233ac29f0546 0x30325b8c7970232 0x109a603c4ff0c72) (w 0x30362598c0b91a2 0x1074609c0af0635 0x111422585cf181e 0x153405a8b88982b))) (q (q (w 0x11342f185e10572 0x20ca5c4c8470896 0x30762e78c1b885a 0x286a60dcc151835) (w 0x18ec428846b0dce 0xc741908c1b1076 0x3054419881b0f2e 0x306e08384fe8dcf)) (q (w 0xc444f7c9ef0c41 0x1ad43b18751183f 0xc8413e86ad0e6e 0x308617b85ed0646) (w 0x308e3da88e10f2d 0xae45e9817d0302 0x21544288c211036 0x20ea612c6390c76))))) (q (q (q (q (w 0x20dc5c48c25085a 0x309e0b28c151066 0x3054419842d106d 0x308c4284c2982ca) (w 0x18ec08d811d10aa 0x309c5c4831b0c72 0x30544198837089a 0x11140b28c291076)) (q (w 0x3145664b898892 0x4743cb87b51847 0x1114224844d0236 0x5f437384fe823b) (w 0x20cc3cb8c11018a 0x1124222881b182a 0x60461284fe8dcf 0x214408e831b0dce))) (q (q (w 0x2e242e885cd1036 0x30544198c291076 0x59441b84450892 0x298c2598a9a823b) (w 0x13fa0b2c321063e 0x236c46446e782fa 0x11ac5538a9b8ea2 0x304631d86e69713)) (q (w 0x106a609c0dd1825 0x30960718c158672 0x174c613c4331065 0x304c20e4c2990a2) (w 0x30a4222844b184e 0x176c12085129853 0x906191831d0a8a 0x60c615c3e709f9)))) (q (q (q (w 0x15a4120883e985b 0x176c2a2883e985f 0xbdc18986b712e2 0x30bc308863710aa) (w 0x30a441d8445089a 0x5b45b84c2f90a2 0x11246154b7182ce 0x57c5b88777088a)) (q (w 0x2dc6614883b185e 0x20dc07887550f69 0x176c3a586ab085e 0x20fc40d827d0a8a) (w 0x2dc42e985d51066 0x2dc608e884d10a2 0x902614c53f0bb5 0x30be41f82418ad6))) (q (q (w 0x47608e8b71109a 0x20ca5b8c53f1379 0x11ac4da4c31885e 0x26d60af81810f2e) (w 0x2c4619c3390635 0x20da61bc41b186b 0xd2c2964c398862 0x2c543794c3b8b1a)) (q (w 0x174c61a841e962b 0x304c1fa8c2f10a2 0x10c441b84331066 0x1fc4664c359076) (w 0xc6c0908009187b 0x5f40904c3f908e 0xf6c27e4c418302 0x30fa622c4bd1887)))))) (q (q (q (q (q (w 0xc6c078812101aa 0x310261fc0b1188a 0x303261fcc3f0162 0x109a606c321063e) (w 0x2c56190831f162a 0x310621782491065 0x20dc6188c13186d 0x30de61a811d187e)) (q (w 0xc6a61fc4c30c61 0xa42623c0130012 0x9f44b2c0c512ca 0x20da624c31d0642) (w 0xd245c64c4b885e 0x176c2178537106e 0x2142626c7110e82 0x4842438c4f985e))) (q (q (w 0x2c4217883701e2 0x314e23f8c4e98a3 0x30d461b8c511066 0x3141484c35823a) (w 0x31463a085da986f 0x3156191831f15f5 0x18c262bc34f06e9 0x123430c4c5989aa)) (q (w 0x2e345c74c5b8ba6 0x2bc071831a971f 0x317e2e9874498bb 0x22630c9f50521) (w 0xb1c55b83a709aa 0x48c0908209041e 0x18d42e688470fae 0x31743a64ab78bee)))) (q (q (q (w 0x170430a82c70246 0x1f5c31d847f181e 0x2c52631c31b0b9a 0x123460a4c65894a) (w 0xc7c6054c1581ba 0x302e41b84a30642 0xbdc6198bd107ea 0x37460a8ab710aa)) (q (w 0x30ce18d8c631076 0x31420886e30625 0x2b5a371c31d0642 0x1b8c40d8ad78572) (w 0x5c4163885505ee 0x1e5c0918ab708be 0xb7456b46e38b9a 0x24f256bc5cd156f))) (q (q (w 0x1acc4f24c638576 0xbdc633c2af1182 0x9f42e68c631006 0x1ed40788c0a98d3) (w 0x2b5c40d8c6902d6 0x210a56bc6e305ee 0xc7416f4c0b8a9a 0x291438b4c698646)) (q (w 0x68c63481c7148b 0x153441f884304de 0x178415d85371006 0x31ae31a85cd0bc6) (w 0x17346358ab71035 0xc6c3718ad710aa 0x30d44268c331066 0xe7c00446e3823a))))) (q (q (q (q (w 0x2255bc503098a 0x121c60884c514d2 0xb1c092812302f2 0x13fa56bc63b108e) (w 0x17ec0928179156e 0x211c24386170c2a 0x2ade56b863b0b9a 0x24608c17d1781)) (q (w 0x48416786150906 0x18ec56b8ab70246 0x47442386e31076 0xc6c61a884d0b9a) (w 0xae4168810a8dc7 0xb4607082dd026e 0xae40ba82a915b1 0x48c16e80e105a2))) (q (q (w 0x1b8c05a82cd024a 0xc6c61a884d023a 0xb461ef85008553 0xa8a371c9f50e2d) (w 0x1d7c2894ab78572 0x2b5e24489528ebf 0x178256cc63515bd 0xc844b24c338a9a)) (q (w 0x173456b4965863a 0xaa605882a895af 0x31ae20e83a1083d 0x42a5a3cb470839) (w 0x31b615d8065029e 0x31be4288ad1107d 0x206c13e8c6d1006 0x48c09082c7156e)))) (q (q (q (w 0x2d1c2e480b70652 0x2de2e787d71826 0x5d43da82f518c9 0x9f46374c1382be) (w 0xaec15c88031036 0x4340338c130216 0x213418d8c5d0552 0x23941fa8837186a)) (q (w 0x317461a884d0b9e 0x173c4724c138636 0xaa460980b698bb 0x20ec08e8c35109a) (w 0x304e1aa861a816f 0x2da632c2f51629 0x5a43bb40b78162 0xf2c1df8c17143e))) (q (q (w 0x10ac3da812110aa 0x4341a48b7d1606 0xc6c1548851023a 0xc4a1e5c83b0162) (w 0xbd40b58c6d96de 0x206c638c27d18df 0x49406a82c7156e 0x47407887b50242)) (q (w 0x16ec61a884d1076 0xf2c1fe83290b92 0x20da1e5c8370fae 0x9b418b4c7381e2) (w 0xd3c2a6895e98eb 0x126c319859718ef 0x19c17a816b0296 0x83c16782cb0012))))))))) (q (q (q (q (q (q (q (q (w 0x21540588bbf0636 0x1b8433b88db1186 0x214408688470dd2 0x18cc42a46e18f6a) (w 0x10a40b48597182e 0x5a65bb895f0eee 0x154c0db85d1156d 0xcdc0198c7702d2)) (q (w 0xb2c004806700fe 0x83c16682c7059e 0x2efc18d81210412 0x1ed408688470162) (w 0x31cc37084110172 0xc7419088370796 0x117461a884d023a 0x214405b88331076))) (q (q (w 0xaec401411d8552 0x20cc216811c82d3 0x18ba05bc83b016e 0x206a08ec2cf0596) (w 0x14dc4288c21147e 0x20fc5688802836f 0x179c40d82bb04fa 0x6dc42a8639147e)) (q (w 0x23520dbc53710a2 0x1ed441b82f50cae 0xc8418f84c7097e 0x2f0c52042cd8936) (w 0x126c16688550bda 0xf2e13e83230642 0x200c40d8683107d 0x1b9a370c2bb0572)))) (q (q (q (w 0x9745ad830b08a2 0x16dc41f862b0c5e 0xc7431c8bcb023a 0x6dc42886e10646) (w 0x30d442682a9016e 0x2324518851e9187 0x2ade191831f0afe 0x1c5c568c6bd0621)) (q (w 0x153c4018b1b04de 0x174455b88430bca 0x17b417b8c211036 0x1b840db88c310aa) (w 0x21341548851016e 0x29b441f41b7986a 0x2efe29c883e9187 0x24743b188c51185))) (q (q (w 0x21442f681b70936 0xf2c40d48c38552 0x230c42a8bcb0ba2 0xaa442886e1036e) (w 0x2de61a884d016e 0x109c37687111635 0xc7c24d84bf106e 0x1af438b41b78642)) (q (w 0xc142598b148553 0xf4422884fc8dc3 0x16a4302815f1187 0x1af43968759062e) (w 0x2c6c38b87110e2a 0x2c56428883f0ad6 0x200c58d897d18a9 0x147c2f58a6e982f))))) (q (q (q (q (w 0xc8418f897b0e6e 0x18e42f04a6f8646 0x31ce025842a986b 0x305e29b8553182d) (w 0xe8c2bd4c799816 0xbd40b5831698f7 0x31fe17b8be298fb 0x2ada640c3f518e5)) (q (w 0x2d5428f4c838a82 0x18d442a857f05ee 0x2da642c323063e 0xefc0074c8781e6) (w 0x322e02485309913 0x2c52646c18109fd 0xbac13985e10a6e 0x18c43bb85b70bd6))) (q (q (w 0x3c2c683df0c56 0x13fc2808487090a 0x2c423812302f2 0x13fa647c639023a) (w 0x1134222862f02a2 0xc2a647c639191e 0x1134315862f0b1e 0x2c08e8c8f024a)) (q (w 0x319208ec639016e 0x59c0a54c6582be 0x140c1f2877705ea 0x109c379867718ca) (w 0x1de43da8121090a 0xc7c24d8449098e 0x2c0868321108e 0x20dc05b811d0c72)))) (q (q (q (w 0x1a0c40d411d990e 0x20fc15d8a3f1006 0x32462f28c8f90a2 0x20dc60e854d0c6a) (w 0x178408e883b190e 0x47441d854d183a 0x31a208ecc87106e 0x20fc40d88030a8e)) (q (w 0x1bb43888a3f0576 0x109c2a68c1d0bca 0xc8418f84a30ddb 0x32562a68a3e9927) (w 0x18ec4288c211036 0x324e42a8c931076 0x16e42e78a791701 0xc2a683530bc2))) (q (q (w 0x32660bc84fe992f 0x2dc08e8c93192d 0xaba08ecc87106e 0x326e13e8c9385ee) (w 0x83c16782cb1789 0x11241df812509ba 0x49600584ff0a06 0x1ed4086849b18c9)) (q (w 0x18ac5cb862e8597 0xb3c3708854859f 0xf841ed800f089a 0x4940af82cb09f6) (w 0x1ed441d810d108e 0x59442a410d906e 0x3c1ed85010ef2 0x121c242813710a2)))))) (q (q (q (q (q (w 0x211c08684450242 0x20dc3da883b0016 0x21540b28850821b 0x1ed408686390c76) (w 0x1792086c83b106e 0x4864018537056e 0x206c6418ab70ba2 0x21442f68c2105ee)) (q (w 0x49631c863b10aa 0x4de39086ab1355 0x320c29382cb8b5e 0x71c191831f0afe) (w 0x179c0b4852785ee 0x474421883b024a 0x2f1629388028dc3 0x47442186e10aa6))) (q (q (w 0x31965e082ce8dc3 0x17dc56c815182a2 0x54452a4c9d898e 0x327460b85e10b6e) (w 0x4943708855098e 0x321c05b883b021a 0x1782086c11d1086 0x3bc05b41258b9a)) (q (w 0x1aac0e38a0e82a3 0xc8425284270de6 0x255440d46e1863e 0x1b844018911056e) (w 0x129421386f30d56 0xc8418f81510f6a 0x4744218c87106e 0x128c63f4151821a)))) (q (q (q (w 0x1bce13e82908dc3 0xaec63fc5cf1279 0x327e2168833193b 0x15043708a3118a9) (w 0x305c6478a208dc3 0x1b8442a8635191f 0x327c401842d1066 0x327e05c82908dc3)) (q (w 0x210c08686e102a1 0x4366438837023a 0x106c2e4860f0545 0x54606f811d94f6) (w 0xfd4370c5d30dc9 0x17ec22681228dcb 0x174c06c8a26889b 0x1072513c3f50bf7))) (q (q (w 0x30e2222c44b088a 0x321e086884d190e 0x48c170844b1235 0x185430882c7046e) (w 0x48e2e9847f089a 0xbdc60680ef0f69 0x48c225c63710aa 0x321c41d80b70016)) (q (w 0x2e086884d1862 0x48e086842f1099 0x140c27f83a31911 0x2f5c2e0844b0c22) (w 0x174c06c8445083a 0x211c0c081231066 0x20ec0058487016e 0x3cc41b400b990e))))) (q (q (q (q (w 0x1d52005c0b70016 0x1e5c05bc8b3124a 0x48e0be81810f6a 0x4340058c4f1099) (w 0x4361f084fc8017 0x176a222c3f51235 0xfe420e444b8e7e 0x211c0078c46889b)) (q (w 0x37c15a810a9863 0x3b46254c4780e2 0x131427e4c878636 0x30343da817d1913) (w 0x18dc1ed885505ee 0x1d344028335001e 0x904428847f17ae 0x1f5c1fa83f7106e))) (q (q (w 0x2142650c83f108e 0x20fc65087450482 0x12dc4c142418bae 0x90606f82408e8b) (w 0x36c06580f30635 0x904419842f106e 0x328e17a83109943 0x328c3da80f11895)) (q (w 0x42c15a880304de 0x1ddc17a89729897 0x57c0be81850f6a 0x19c6434ca58a8a) (w 0x1d2c35e8c4b00ba 0x329441985450bb6 0x9066508241107e 0x312e25b84bd1861)))) (q (q (q (w 0x113a643c2f70621 0x18c2650c4b90bfa 0x30c2652c3bf0782 0x1a8a653c4c50976) (w 0x31243cb4ca98d5a 0x1e5a655c1811893 0x11442428cad92ca 0x2e3429b8b1a995f)) (q (w 0x3cc076831b189a 0x1e5c23a8c310692 0x1144217883712ca 0x9f46298833195e) (w 0x31342438c48989b 0x31262288c531066 0x11cc626c3db1861 0xf6c23a8c3098a7))) (q (q (w 0xe7422889650f2e 0x20cc2388c4c92cb 0x9f4624839d12ca 0x3126038837692cb) (w 0x13f440d827d0245 0x32c640d896507b6 0x20dc32bc6571081 0x130c25e87b510aa)) (q (w 0xc7c658849b098a 0x195a420c81b0642 0x211232bc321063e 0x1741bc8cb18a6e) (w 0x2e406e80cd0636 0x30c462083e1066a 0x210440d89650976 0xb3442a4c418482))))))) (q (q (q (q (q (q (w 0x206c62087b50cae 0x22e232bc49b0482 0xc8c19085ed1786 0x2f0c37288509787) (w 0x12dc3da88551862 0x195c41b84c1097e 0x210440d827d0936 0x170430846578482)) (q (w 0x174c1cd839f0832 0x30c41fb89829787 0xf8409184fc9307 0x21444c1896504fa) (w 0x2c4208657185e 0x48e120881b12ca 0x1ed43518305055d 0x21542f580f10d5a))) (q (q (w 0xc841fd8ca1089e 0x259413e800b0646 0x10bc41b82411036 0xdda32bc1231066) (w 0x32ac080840b1962 0x30c41ed8349188a 0x90440d89650cae 0x48c419842f106e)) (q (w 0x20cc21788371896 0x19c1b846578246 0x10a418d83371083 0x10bc41b80f301da) (w 0x48c419865707c2 0x1ed417a89e09307 0x57c655817d0816 0x195c1f0898309fa)))) (q (q (q (w 0x9f44b281231066 0x2a02091c2411036 0x20dc419881b066a 0xbd40b289b51842) (w 0x5f442a88510f6a 0x13ec27e86390c76 0x210c60b8a3e8483 0x195e2e882b914ba)) (q (w 0x195c40d827d195d 0x259623e84831066 0x5f426e42418482 0xae42e885e29307) (w 0x26d431d8656936b 0x215461088508caf 0xc3a60bc6390c76 0x2b5c1368833133a))) (q (q (w 0x178c15d81071006 0xb3442884dd0b9a 0x1ddc3cb82f50796 0x5f40c281810f6a) (w 0x9f460b850302be 0x9044b286571036 0x210a120c38306fe 0xb3629b854d156e)) (q (w 0x114420589531065 0x5e427e46578172 0x48c120884c8eef 0x213462a8c0a8483) (w 0x5a429b897b0246 0x1e5e091884d0bc6 0x2c1c42a81b714dd 0x302c41f897b063e))))) (q (q (q (q (w 0x17442e6881b04fa 0x14dc091884d0f2e 0x21541e58a6e836f 0x25ec18f8539160e) (w 0x11d465643cb84fa 0x30c4650879788a2 0x1cda4b2cbbd0b1a 0x210c4b288550bda)) (q (w 0x214441f827d0796 0x173c2e6881b1066 0x17842dc85bb0ba2 0x2c1918321036e) (w 0x6de1208123109a 0x9f44b28c2110a9 0x173440d883310a2 0x16e42dd85d10b9e))) (q (q (w 0x48c426800b0bc2 0x17345df8b1a8797 0xf2c42185e112cb 0x1c3c1208123109a) (w 0x261c3da43cb836e 0x1c84355881b145e 0x2f2c15c81c718aa 0xf2c29b870f12ca)) (q (w 0x5a4091884d036e 0x1c3c4b288551796 0x6de091884d036e 0x2f1409182bb1099) (w 0x24444014965836e 0x21340db89650a4e 0x21341e58c0b0246 0x329c3da41b78246)))) (q (q (q (w 0x596625883702ca 0x17b455b8c830241 0x2c52090c5d110a2 0x14dc2a7880304de) (w 0x5940908843147e 0x214440d85ed05ee 0x18e431d8c1710aa 0x48c4268241036e)) (q (w 0x5961fd8c728243 0x206c2f682cd147d 0x13e460b8855180e 0x31e42f084f30c72) (w 0x484091884d0c06 0x21542938842836f 0x20cc13e87968483 0x17442e7844f1036))) (q (q (w 0x31340db85b70b76 0x484091884d0016 0x6de2fc87988017 0x17340908c53189a) (w 0x213400588510c76 0xc14606400b8246 0x12e425d88550f6a 0x312c1df88371862)) (q (w 0x1792005c1210016 0xf8400541238a9e 0x3154421400b8242 0x1c7c2a9854d1006) (w 0xae42f141218a6e 0x1c44634881b059b 0x210c41f8c550e36 0x14dc2a9854d1006)))))) (q (q (q (q (q (w 0x9bc2d343cb8bc2 0x179c2a3816889f3 0x20fc38a81211636 0x182a090c3cb0b9a) (w 0x20fc2b581210eb2 0x20ec2e6885108ba 0xf2c2e788330016 0x149c37688428243)) (q (w 0xc7c2f282bb1006 0x20ec2518c1d0642 0x321442143cb8016 0x18fc1e585370a9a) (w 0x2c41d861d0946 0x307464843cb8242 0x215431a800b1076 0x1bb62a681210796))) (q (q (w 0x20ec2168c8f1065 0xf2c42a86350016 0xf2e37688430242 0xd3c376cc8b1709) (w 0x25340b447978a9a 0x15f4299883f037e 0x1aac33e876b0c4a 0x297424d82af1706)) (q (w 0x9f4594834f0a9a 0xbdc1e588370b9e 0x5a6090863510aa 0x14e458387610e41) (w 0x18d442a82f7063e 0x4840b48843107e 0x195c630416984fa 0x14e42898b5b0e2e)))) (q (q (q (w 0xc8c18e883f0ad6 0x173c13e83cb106e 0x30c232bc16910a2 0x2dcc26481eb18ee) (w 0x1a0c4018b291606 0x173c52e85df07ea 0x195c421863f107e 0x484005816910a2)) (q (w 0xac20b4c3cb106e 0x26dc3da41eb8d56 0x20dc22e80f1107e 0x20ec0b488330796) (w 0x2c5c38741698016 0x10ac2a3849b18d2 0xd3c3cb85c5107e 0x200c17b85271086))) (q (q (w 0x173431a8c6310aa 0x20dc090816910a2 0x18d412041698796 0x318c63c854d1006) (w 0x206c09085d1147e 0x3644a9412182d2 0xd2c1bb41698b9e 0xf2e0b883128483)) (q (w 0x37406680f30709 0x3cc076831a8a4f 0x107c3dac3390caf 0x10c441b83f50a4e) (w 0x174c23b84891862 0x2134005883b0fae 0x4844268c4f0242 0x2134005883b184e))))) (q (q (q (q (w 0x74c0fe45278242 0x149c3da841a907f 0x149c06e86568a4f 0x2c41d84331066) (w 0x20ec61c8121109a 0x2e090884d0016 0x254a090c53b0bb5 0x37c4a945278ba6)) (q (w 0x1ed613783108caf 0x259631b84bf1335 0x178a4cec1630e65 0x31424dbc5cd0c6a) (w 0x1c41bc4a6f8e22 0x11fc2e98418956f 0x11fc31b88d895af 0x37c2eb82a4962b))) (q (q (w 0x2c6e1628616962f 0xdc25b9c4bf0c55 0x4c36f4bbf80c6 0x2f16431800f0012) (w 0x1b7a08bc307022d 0x4fa603c0cb01b6 0x1662605c48500f6 0x17342f24c0d84aa)) (q (w 0x2aa61ee8aa8982f 0x30760b9816b0edd 0x308605f80c70ca1 0x1d1623983fb0e89) (w 0x309e1ed83e1001d 0x184411b82c5042d 0x9fc1484c2f8c2a 0x2eee1fd8bba84ff)))) (q (q (q (w 0x6b24cbc5ed132d 0x1a2c327867b161a 0x88c3054c318d1a 0x97c1e685969873) (w 0x258c61c828e9883 0x83c1714c39918a 0xebc1a342e3840a 0x26ac5128aee875f)) (q (w 0x62c0c7828e944b 0x28961378a249897 0x28fa626c6b30621 0x258c6254c4f8a9e) (w 0x1e3e45e878e9897 0x2af245ec26f15dd 0x2122629c5d701ce 0x10bc3ed4c5582c6))) (q (q (w 0x31a63fa80df18c3 0x1b4263cc0710401 0x1d02641c0cb01b6 0x18ec2f14c8595b6) (w 0xf040044c8b8fea 0x3b408186d10a02 0x974617848308e6 0x12fc2fb899b15be)) (q (w 0x323e3f781890c6e 0x1f9a45ec54b1179 0x230439f85db0a92 0x323c648c7fd1356) (w 0xae415a87f50f9a 0x3cc2ea818f031a 0xa8c11989d0991f 0x9744e38919053e)))))))) (q (q (q (q (q (q (q (w 0x18dc25f899b15be 0x6262ea87ef0312 0x1cfc2ed85450fcd 0x1fbe3fe89ab1182) (w 0x320c0c7818d0312 0x323c6458c8f01e6 0x172415241898baa 0x175447b8c6093a3)) (q (w 0x2f1c3fa81890fbe 0x301660282b091ef 0x1fd447b86370fdd 0x1fbe0c7818d178e) (w 0x63c0c686371921 0x1f6c263897891ef 0x283c21787fd0f5a 0x63433e88c11356))) (q (q (w 0x1f3447b88bd031e 0x1fbc15c82b50fea 0x178a0c4c1890fbe 0x1523f7c2b90baa) (w 0x3b436848f78cc2 0x1f7c3ed8b7501e6 0x1fd44bcc4310866 0x1fbe0c487e30fde)) (q (w 0x17921f9c69107e5 0x1fd415c86918a6e 0x6243f185d512f2 0x18d451287fc98c3) (w 0x145a512c18f031a 0xcb43a087e70e22 0x1f7c3ed8a810bb6 0x28943fa84310866)))) (q (q (q (w 0x6243f181910316 0x19d20c5cc610fde 0x195c06f860f01e6 0x10cc3ef87db1502) (w 0xad43f785d50862 0x6243f1818b0f9a 0x6465aa85208313 0x62c3e685d518c5)) (q (w 0x18820c4c1890fea 0x1a420c5c2f70d4a 0x28fa32bc2b90ba2 0x197433e46918aa6) (w 0x1f341378aef0cbb 0x195c0c7818d0d22 0x1f6e15c8a208caf 0x1f9e32b84310fe9))) (q (q (w 0x1eb23f7c65718d1 0x1d4c0be81810f1e 0x1fbc0c7818d056a 0x176a3c7c7e70fc6) (w 0x195c3fa87e78a96 0x22f23f7c78f0f9a 0x1f343f7874b0d0a 0x1e3e32b87f50f1e)) (q (w 0x12fc3fe85ed1371 0x1fe40c7818d0936 0x6263c787df0312 0x1fac32b853f0fe9) (w 0x1f3460285da8f9b 0x195c3fa818f031a 0x1fd44bc87e28f9b 0x3c43ef47e38cae))))) (q (q (q (q (w 0xad455e47eb8f1e 0x17146418b850da2 0x3cc07685bb0b92 0x1e3c3ef87cd0856) (w 0x176c29b87e30312 0xbd460188c10e7e 0x195c3fa87eb0f5a 0x1e3c3ef87cd069e)) (q (w 0x15ac64285da8313 0x1b461fc8aaa8caf 0x6260c48c4b0fa1 0x74c3c7c3530a61) (w 0x6340c489be8f5b 0x8e42bd4189831e 0x121c30a418d8756 0x1f3605c89e2831f))) (q (q (w 0xc4a3e8c3bf0a05 0x1d7430447df85fa 0xaec2f247e38bda 0x1fbe25f84fe8fd7) (w 0x10aa3fac0650215 0x28c44c547f9897e 0x60c1f38b108ffb 0xc8e1918508917b)) (q (w 0x2daa0adc15b1799 0x173c4a945098b9a 0x25e606f8c0692a7 0x2f0a4dcc53b1549) (w 0x175c58249bf873a 0x28960c18c0a93c7 0x2b82552c54d182d 0x14e45834aab8a82)))) (q (q (q (w 0x1ce60b1873895c3 0xe9a368c0110da1 0xc41e43a78bee 0x2b2606f8ac8907b) (w 0x27722bcc5590af1 0xe4c5af49dd82e2 0x2c160b58baa95df 0x2dea0a8c5d702a1)) (q (w 0xe1c26d4b0784d6 0x14f457544d789ae 0xe9e31a83a689b7 0x2cc241ec05f1079) (w 0xbc5c04b318726 0x141c16f4b5586ea 0x394210895685bf 0x5124abc5d3091a))) (q (q (w 0x9f40f5418d831a 0x19725b5c1c716bf 0x145232ec1c704fa 0x2dee5b587170b36) (w 0x71c29e865d03be 0x197626d81a30a0e 0x14f40ef8b7b09b5 0x1a2a5bdc507038e)) (q (w 0x2eae0c4855b0ade 0x266a5e1c1a90525 0x71c1584bcd8c6e 0x30161f385029807) (w 0x301e14986e30a2d 0x202a4e9c9d30a41 0x2cf2605c87d09b6 0xe7c2bd4b3d911a)))))) (q (q (q (q (q (w 0x3cc07686f89897 0x31a614282b098c3 0x6ba641c2470b15 0x36c5ee4c858cf2) (w 0x175c5f78b1697bb 0x27345364bef81be 0x3002645c56b139b 0x9f44d24c8f949e)) (q (w 0x1f463e884fe934b 0x1862648c6351335 0x2dbc1884ca1890e 0x32ae17b827d194f) (w 0x189247ac8f50bb5 0x15bc4a449c5938a 0x62428b85150732 0x32be1a78a52995b))) (q (q (w 0x2e925dfc339177d 0x187a658c00300b2 0xd1a30fc5f3095a 0x12bc4a44cb38d9a) (w 0x1d7265ac189095a 0x27b41358cb795a2 0xf941ef80089973 0x26be0c489ae9977)) (q (w 0x191203ac18900e9 0x62400046458312 0x19460c486508003 0x193a325c1890c95) (w 0x624346464f8312 0x1a3e0c4868e8d1b 0x1922345c1890d15 0x62410146498312)))) (q (q (q (w 0x25260c489488407 0x9fa131c18904c5 0x624610427f8312 0x6260c48c309843) (w 0x2262618ca270f45 0x32fe5488cbd8aa2 0x32fa660c33906e9 0x32fe0fe81f704c2)) (q (w 0xc4c35984ab1705 0x1a32661c16b05fa 0x17346314cc58c9e 0x332606e8326998f) (w 0x1daa63cc55318f1 0x14e40c84ccb96a6 0x197a666c5070afe 0x128c3124ccf8c8a))) (q (q (w 0x24007870899a3 0xdf2669c8810026 0xbb41314cd58ca2 0x1482131c3130632) (w 0x68c1494cd78b62 0x336e1ce837099b3 0xcd46358c090042 0x7fc01181f899bb)) (q (w 0x8e411b814499bf 0x27ce0ca89f299c3 0x338e102820f05c1 0xd660e983590a61) (w 0x3396250849d0da5 0x106a673c9251165 0x184a674c33901ba 0x33ae2b085670ba6))))) (q (q (q (q (w 0xa8c33a85c914f5 0x33b62eb80df17d6 0x158c297804d0a59 0x1abc1a34cef8aca) (w 0x2b40854cf18da6 0x33d60e389d499e7 0x1a8267bc5ed1191 0x3cc35846a18afe)) (q (w 0x11fc46c4cf999e6 0x33f62b9894899f7 0x197267fc1c703c1 0x1452680c67d12f6) (w 0x34040ef4a45948a 0x32ce3288cb29a07 0x1ac2682c6db07b1 0x75a683c0cb01b6))) (q (q (w 0x154413b4d098092 0x10bc4398b371a17 0x159410885630416 0x8441058d0a9a1b) (w 0x343e0b1873c9a17 0x6143a98cf31991 0xd3c43984311102 0x7a40f382790fe6)) (q (w 0x343443182110416 0x342c2968cef0a5e 0x176a0f4c5650ac6 0x7a413b47f392e2) (w 0x7a645082110416 0x20ac4ea881d0d45 0x229444685d10bda 0x14a45e385e505ee)))) (q (q (q (w 0x14b40df81e71102 0x158c2a7852f17ee 0x82c13b81e90aca 0x5ac5c841e78422) (w 0xc9a5c8c4a303d3 0x1842057c02f015e 0x33262b085670ba6 0x321a685c3f515ad)) (q (w 0x34363a586bd04c2 0x344613083d10b51 0x18ca689c06f06f1 0x18ca68ac8a909a6) (w 0x345e2b18567097e 0xbd417b8d150f89 0x34562b1856705d6 0x1d2c35e8261062e))) (q (q (w 0x33043584d198bb6 0x1f1407780eb06b6 0x1d2c35e831105ea 0x218c446853b0bb6) (w 0xe24439842f00e2 0xe260f3889704c2 0x33061308d150621 0x30a268dc53b1119)) (q (w 0x330468ec6b712e2 0xe260f388970712 0x2dce2b1856716e5 0xc2a484c5cd1211) (w 0x18e4316862b098e 0x85410885630ace 0xde43988d109983 0x182c196875900e2))))))) (q (q (q (q (q (q (w 0x15ac283845d16b6 0x173c44688630a72 0x330444082bb0bca 0x242445281e7112e) (w 0x502688c3891142 0xc42013c143004e 0x14e43504143922a 0x1940da81fc8d43)) (q (w 0xa9406b82e69a3f 0x17343f54d218542 0x225c13086a1114a 0x228468888a903ce) (w 0x22a417b888d0712 0x68c68143899a22 0xdda3f5c53d038e 0x19443664d0380da))) (q (q (w 0x10bc43146cd868a 0x348e21888729a23 0x9da667cccf00a9 0xe26108820b0712) (w 0x82c692c55304ed 0x27043584d278422 0x1f143d28cf301de 0x34a60af816b02e2)) (q (w 0x154c4508d191a45 0x9dc0fa81f31a52 0xe2429b82110416 0x9de33d868a83eb) (w 0x34662f784590c09 0x1b7436186890666 0x7c1c88bb907b2 0x1cc428a85130b52)))) (q (q (q (w 0x1d1c38888c512f6 0x211c2ab87410e7e 0x79c44b850704c2 0x14dc44685db0ad6) (w 0x18ca0f3c8a5012a 0x1b0e17587c5098e 0x22840f3c1e704f1 0x84410586390c6e)) (q (w 0x34a60fa88810712 0x10bc4318cfb03cd 0x21cc2b082110416 0x34a41c4888116e6) (w 0x349445041e783ea 0xe24108820b03ce 0x7d6693838883cf 0x176c0f38d0d1151))) (q (q (w 0x7d445083890a6e 0x7d606f8d1083cf 0x1d2a1c4c42f1141 0x71c17b8b5196a2) (w 0x8441858d1696e7 0x1ca267dc0f1042a 0x160c4a44d0d8d1e 0x1bc438c8a949a2f)) (q (w 0x14bc67781d68e33 0x23041378c4c99df 0x349e09288a49a4b 0x68c600897d0cb9) (w 0x8442b18cee8cbb 0x15ac32e497d8aca 0x204c415888d19df 0x25f444b8d298572))))) (q (q (q (q (w 0x181a4becd270576 0x25f42f34d278bda 0x9bc3f5888c92fb 0xaec15c88131056) (w 0x22045fb8897182e 0x15942b1897d0c76 0x31e40cd869e982f 0x182c5ad8813081a)) (q (w 0x15ac29c85070d06 0x2fdc44b81e7111a 0x218c22e85650ac6 0x229451f882b1442) (w 0xaec69441e7982e 0x158c5fb889703ce 0x79e60b88a50aca 0x1dac694c6ab11a9))) (q (q (w 0x2762695c2f719ee 0x158c2978d2d837e 0xbdc67b4d2f8aca 0x1d743558d2f112e) (w 0x17b4536875111b6 0x28fc41586391152 0x305c45281e71102 0x2e8a0f3c88d12fa)) (q (w 0x1d5c3ac897b0e26 0x1e924bec5070ea2 0x1174232886302d2 0x207438d4ba388a2) (w 0x36424b481d8bda 0x34be20c8bd1182f 0x34c60f385531025 0x3bc5118cf30d61)))) (q (q (q (w 0x1e143e287a500da 0x57c0b9816b02e2 0x211c2ab86869a67 0x34d6699888d1a62) (w 0xb34308848d05c1 0x8542b3820b19d6 0x246a10ac5cf0ac2 0x33ae14f85c90c1e)) (q (w 0x54419c8be917de 0x1fac4154d3781be 0x34d445282151a6e 0x76c105842d10c6) (w 0x153444b8d3104de 0x2ac2105c1e7111a 0x22945d1826f1a2a 0x82c439888d1a62))) (q (q (w 0x2eb455542159a66 0x26dc454826f1a2a 0x82c4398d33042a 0x79c2a68897111a) (w 0x15b44a4420b9a62 0x15340f342158ade 0x82c66088809747 0x15fc4be8a6c975b)) (q (w 0x15ac2f68ba3112e 0x14dc4468bc7114a 0x82c4408d3103ce 0x29ca105cbad1152) (w 0x68c1474a73865a 0x1ad44b1888d1747 0x2eb6137827d0622 0xaec15c88131056)))))) (q (q (q (q (q (w 0x159c454862d05d6 0x79c10585df0ac6 0x32de65b8a6c83cf 0x204c41582f71759) (w 0x82c0f382bb0572 0x67c13481e283cf 0x69419885168417 0x7241a189b884d3)) (q (w 0x33061788b44975b 0x159c2ea82dd1941 0x71432545618ac2 0x9bc2d44d318d16) (w 0x34d62f886069a67 0x262a664c47f1991 0x23d445b4d378bda 0x34ee13583109a73))) (q (q (w 0x192a69ec2651291 0xbc43464d3f8076 0x9ec55e4d4185f6 0x3bc1578d070d62) (w 0x9bc40982b501d6 0x175435e86ab0622 0x1d2c2ed4abd914a 0x35160f388a11a87)) (q (w 0x12cc6a3cb830895 0x22846a28abd0f8a 0x344255ec2f703ce 0x2f7467c4cc99992) (w 0x204c0c2806b056a 0x22844b9826f0f0a 0x1f140b1831703ce 0x176c3a586bd01e2)))) (q (q (q (w 0x228417b8abd10e6 0x22942b087a503ce 0x1e16568874a8ac3 0x2af60f388a10bb6) (w 0x166c302845109fd 0x180c30e863d157a 0x17b43108741118a 0x22842ed873f11b6)) (q (w 0x1f140be849b03ce 0x1cfc46d8a4114c6 0xbdc0f388a10bb6 0x3c44394abd8ac2) (w 0x32e43454cf9957a 0x211c2ab81c50c96 0xabc14282830bda 0x5c17b82b3048e))) (q (q (w 0x155e07980ed0d62 0x155c40982b50fe9 0x3cc0768d070d62 0xbdc310874b0d56) (w 0x176c39f88db0bda 0x21cc0f388a10ac2 0x57c3ef4557957a 0x1af467c87c50aae)) (q (w 0x79c45085db0e96 0x79c0fa88a08aaf 0xe260f3838883eb 0x326a2b0c0250215) (w 0x1fd63a586b18d56 0x9420d48478bb6 0x155c423882a957b 0x155e0f388a11102))))) (q (q (q (q (w 0x79c45086371991 0x1f1445987a49973 0x182a3d2c17d0302 0x106c2b58cc988a2) (w 0x14d4297835f111a 0xaca67cc5650ac6 0x225c0e38a0f0d86 0x34242b1856719f2)) (q (w 0x844409838910c6 0x23143a586ab03ea 0x32e445285db0e82 0x155c45481e71142) (w 0xad43a942119102 0x1d2c35e87a50422 0x228444085db03ea 0x1d843a541f583ce))) (q (q (w 0x2284108c27d0bb6 0x158c2b389f703ce 0x1aac3aa87c5098e 0x79c45085db0e96) (w 0x155c454888104fa 0x21ca0fac1f51056 0x155c45481f519f6 0x151444641f59102)) (q (w 0x7d60fa81e71142 0x25221c4c5ab0a41 0x7744ea455788aa 0x10c40fa45678622) (w 0x1482361c1e71142 0x1f123b0c2430496 0x1af4189816b01e2 0x228468a85db0e96)))) (q (q (q (w 0x1b0c43981f503ce 0xcb41e883708d87 0x1f160b98c748f4b 0x7d2409c0c70c95) (w 0x2cdc0f388a11a46 0x1b0c29b8d1b112e 0x158c2b281e71142 0x7d60cf868c83cf)) (q (w 0xec42d345638d26 0x18dc56f43b18776 0x1b0e0d182968acb 0x2a52415c1a7052d) (w 0xa0c34641dd83ba 0x21ce1378aec90c7 0x70e1a081c31291 0x15762af855d0e6d))) (q (q (w 0x22060be81850edd 0xc02446c19d052d 0x161c31243018bea 0xbbc17c868a912f) (w 0x4b4095809685df 0xab41608736812f 0xbe62d786048583 0x1e32302c5f9161d)) (q (w 0xe642d448a182fa 0x14921cccae506fa 0x43c05548a5838e 0x22a62c78bcc8157) (w 0xb5a10bc1e7042d 0x79c16942d783ce 0x25860f3896085a7 0x224e3c1e7138d)))))))))) (q (q (q (w 0x79c007400983ce 0x4e0f38012801f 0x2c4a3bcc1e70ef1 0x79c5a44b1383ce) (w 0x2d260f38c2e966f 0x32ea613c1e7184d 0x79c4f94c2f83ce 0x27ce141873683cf)) (q (w 0x6ba160c2830581 0x3ac37b42238446 0x27ce2f889f29973 0x1a3265dc0090e19) (w 0x33842bd4cf985e6 0x33860a286190756 0x13ec30883e10af5 0x175431b85f7120e))) (w 0x341e0bd877e99f7 0x24684c0130ded 0x34461f083db184e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(5,67),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(19,8117414157133615939717),(58,386578382959305069783817477890380000296977),(75,673467491848248150193405566990),(85,129660319644894093098778643),(87,7342691439533838475398),(90,12081062043),(91,3355697181),(103,9002857885867424587923),(134,1013431976714674336),(139,77078245219249011094184093),(141,9224371956933029240979),(142,636377653753746569048830156948),(144,206716307038309),(145,1121530463137497257),(146,140754468937960),(152,38388006945228844220153904),(153,837758051981418645),(155,197370860421158),(161,20737146928),(164,703178657696796497518950326292),(168,9482765981703577469109),(173,14966702223),(178,122060489285767),(180,1121517267924459677),(183,106389051217826614903808017),(196,421967749281312230811522467259221696200708),(197,170982581944430),(198,8744747586221180690580),(199,77380587633871626576560285),(200,314470019275912684102266372134),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(219,9445872510600199495884),(220,94569275629700),(221,98967322140804),(222,98967590576260),(225,144296839210555928168030771995941166981159),(235,95668787273862),(236,126455515504774),(238,886398317425758372751909134373),(243,1040433780048076967),(244,572010485298626591),(245,29058547750),(250,122105418945716624359235621),(257,1769972931565568044),(261,10920940921525658525704),(264,66527433310261),(266,269902968825080357342314709038),(267,102266259734690),(273,10773389486384832880644),(274,15975366782983526973452),(278,9445872477612233072813),(286,886461786031288140784453672992),(288,1044962121103302792),(290,170427658133519),(292,120960574922900),(294,128452426897000134244352014),(300,1121523314164293729),(305,1819630178432000032),(308,107598235323386772274356229),(315,1319612968828518444),(319,6247244621162274576897000062631940),(320,15385052987364913618985),(325,1720444882952634419),(333,103916265341093),(335,846777897163456660),(340,2924865),(352,15238406774650147659814),(353,15385134030717125541914),(356,9261364506127960023208),(357,197370861019174),(358,140754200461493),(359,9445881521098660233422),(360,9445746397715132317841),(361,851279847053607069),(363,1139514621251829917),(367,107598235332395619655786537),(369,138551150149807),(370,138551150149788),(372,38388006945228844958466096),(375,1783483730783207455),(380,1711436585126035507),(384,1720444882952609823),(397,80273342496835),(401,224307217989731),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(409,1459212464192790532),(414,116561924366468),(418,1468220762757849094),(419,1468229558850871302),(428,8560329705974398263431),(429,1035945575865442438),(441,8523332619641111781512),(446,15053020595190753755202),(448,923326993851793540),(450,932334193106534532),(452,13208422760010325221414),(453,986377388634980484),(454,119860593524899),(460,67798091974239577311694488451628417072),(467,9408979025203169960124),(471,1468229559052197894),(472,1657381843852976176),(485,175928370511901),(505,2150158273189152981948456065581074),(511,711649014467035166),(525,120960574849172),(528,1130537661654278292),(546,120960709206197),(549,27649843304),(550,1098999269652856979),(585,8265136760400524206236),(586,1135030266232471708),(588,1153045214564835488),(619,1144037465621446814),(621,1612349146651205673),(636,1657385142991847465),(644,1148557009912430780),(645,1884387),(659,1139531666433941652),(660,1121523314164293758),(661,1720444884831887391),(683,20771337609745775615891122542405337132),(686,227056332455986),(688,887310292400373893),(689,17614319690372888063741565640026431525),(690,1148557008301703358),(691,11807312357147015454757),(700,307042076661112988414421516332),(701,15906472108),(709,13503584176538181550126),(714,139654017630382),(715,131407076245678),(716,139654017433774),(730,1945622115810689074),(756,139104932864169),(765,139102516822173),(767,1148548761762881695),(768,1144052860663316666),(770,9372085538152712339582),(779,1153060608667254972),(781,1148536116574019782),(783,1720444884026613847),(802,1751936540138848260),(803,1121531005711491109),(804,1751958533056086060),(805,1787965337157812228),(806,14020088513049064480837),(807,1823994134176776196),(808,1842008532686258180),(809,3514711),(810,1878069770264682516),(811,4612231011163683127332),(812,3449175),(813,1445714860993806384),(814,486445391383273513),(816,3350793),(817,9998612718994336612418),(818,3481873),(819,15237560078127449128986),(820,3416349),(821,227806659927749071908561387532),(822,3514653),(823,3547421),(824,3383583),(826,73751743860435318383739014),(827,3547423),(829,3252517),(832,3449129),(833,68726255165481),(834,3547433),(835,37782843027617681242398752),(836,14499618272979467206722),(837,1783483730447679532),(838,1819512527466643500),(839,1842030525603495980),(840,16711590057),(841,14942340130748496445506),(843,9371909852130196578344),(844,4686036011753105244222),(847,115154169283443240294711316),(848,4686036001307274756144),(850,3137847),(853,3547447),(854,1878068121400131634),(855,3252551),(856,29059178549),(862,3547457),(863,3252569),(864,1747442840008957956),(865,1387164214124421140),(866,3318085),(868,3318087),(869,3318105),(870,25994783133581884581265412),(871,3318111),(872,959367887847751827),(873,14610298737421724516418),(874,80273342496875),(875,756685010740740136),(876,80273342496868),(879,954843394345042004),(880,139102516822221),(881,2924853),(882,139102651064525),(883,1153045214564941983),(885,3383639),(886,1044962122311188648),(887,1441221702968410143),(888,89464348029142593159110694),(889,20669964308),(891,1134987379439861884),(892,1143994578694602878),(894,963850593599782998),(895,1035908187637710950),(899,3514721),(900,1008886589873487968),(902,810728206269186100),(904,3416421),(905,3449189),(906,3481957),(908,272378244514577812723161440294),(910,3449191),(911,3481959),(913,20804255763),(915,657604719426961424),(920,3481969),(921,66527433195552),(923,1860053722890649650),(924,29140279615517),(925,1117012568181407864),(926,4686017987454964072479),(929,3121529),(930,1139534415481462938),(934,9335065928322052685958),(935,1445724206037114900),(937,101166412464276),(938,20804157471),(943,14130692406402655993924),(944,13208337187768711503919),(952,572025877991694367),(955,8302034753246813479069),(956,1148541615004549255),(962,25300549680),(967,1044962122310926471),(968,77380587633871627382128813),(971,1121523315976626344),(972,9445872513900345000140),(978,108860778618949),(982,1044962122310951047),(983,8859074590),(986,21475344425),(987,85838345315523856779345932),(994,1441205211233591313),(998,120960573808661),(1000,1153045214430617760),(1002,77380587606846180186284229),(1004,1153060607593455764),(1005,136904768659637),(1007,175930383532063),(1009,237503035449436),(1011,25233924137),(1013,463926290513526825),(1015,9445881507354093740192),(1017,28253823080),(1018,25301082165),(1020,1148541614467727558),(1022,1616862093402497118),(1026,1153060607929000084),(1033,119989023840511190087385094),(1038,197370861035621),(1045,1387164214124453908),(1050,210564866326629),(1052,572025878931496991),(1054,1040432681073320071),(1055,70126220762165797121491079),(1056,114362498449541),(1058,66527433236500),(1059,69827109388341),(1060,66527433310240),(1061,572023680109117471),(1063,1116972980930379896),(1065,959359089606967336),(1067,9445881522747390509214),(1073,1819512526996881452),(1081,202317321011241),(1088,123705862897680),(1094,1387137825308483604),(1099,1720444882952634415),(1104,1013398437313626140),(1106,13208364209916567142441),(1108,9408979015306290380975),(1112,21475098655),(1113,21475090461),(1114,123159665344633),(1115,1720444885033271358),(1116,1720444885033271327),(1117,1441221706256875551),(1118,1013406683718885509),(1119,3023205),(1120,3383607),(1121,1013431972687224913),(1122,3416445),(1123,1396149972701143081),(1124,1720444884832018494),(1125,1153061708313116883),(1126,544759509646406076895413289100),(1127,1720545490481430590),(1128,188574767759422),(1129,9445872506202152935572),(1130,20804255797),(1131,1148557009912430812),(1132,9445881522748330311893),(1133,3383679),(1134,3137917),(1135,4686035996358398689309),(1136,4686035992510107738141),(1137,116557091602462),(1138,1098995421160833157),(1139,117112082702469),(1140,138003004956805),(1141,3121521),(1142,37783433363966486458892368),(1143,71334740735372763992096820),(1144,134702322122872),(1145,13208364209916567396422),(1146,25703686248),(1147,1841981044291584004),(1148,6641386378866373066792),(1149,227796987340456418969676578828),(1150,20804182054),(1151,9445881522748867182780),(1152,140754200363221),(1153,67706634867760089721995304),(1154,101712879058984),(1155,9408979012007419617453),(1156,140204713124072),(1157,73752739705359132359704672),(1158,3121461),(1159,170977615298580),(1160,140754199969961),(1161,3416405),(1162,2629941),(1163,140754468937912),(1164,9445881522748867313852),(1165,120960574963893),(1166,210015244730462),(1167,3137857),(1168,9408979022453115945148),(1169,1008872844031746144),(1170,2629943),(1171,3121463),(1172,2287634982310930284564),(1173,833251701023899676),(1174,621503028255454755554388623508),(1175,81919253839900),(1176,169328347742228),(1177,959359089606295592),(1178,756686656652083240),(1179,1724939137671037008),(1180,3023207),(1181,136905640345652),(1182,136905573728425),(1183,1116974629257904180),(1184,139104663568468),(1185,1134989028035821620),(1186,139104663273524),(1187,1143996227424780340),(1188,262470492037476332793191841836),(1189,139104663568436),(1190,1333121018595975206),(1191,9002970478057333629075),(1192,1035926878865449012),(1193,1121517267924459668),(1194,20804182047),(1195,1153060607123431581),(1196,963872030854643752),(1197,1139527817807241364),(1198,756693258620698654),(1199,127557107761288),(1200,105015844151461),(1201,3416373),(1202,1148557009174143191),(1203,210560637861920),(1204,238718271262851104),(1205,76473782561664169179316385),(1206,88521222914078),(1207,1044936279962443912),(1208,3449209),(1209,544992733677486097),(1210,21542936680),(1211,544992733677617184),(1212,99515802632276),(1213,3383655),(1214,115154243088435586265817129),(1215,1144051206965936168),(1216,1720444882952871998),(1217,76775091584784699926102177),(1218,1153045210403151953),(1219,1153061707440586911),(1220,1008908029410410536),(1221,1720444884832018526),(1222,1040432680804884615),(1223,9445872513899069612189),(1224,34088417542176),(1225,13208765030283403345958),(1226,208915598712924),(1227,1711437685778554909),(1228,117111746961556),(1229,1153061709319880926),(1230,544992732737953821),(1231,72574277697569),(1232,21475172384),(1233,21476155440),(1234,572025878662783014),(1235,572025878327214118),(1236,1121512867863625780),(1237,170432825540646),(1238,1121489226619396244),(1239,2150128559605231334346751075393563),(1240,69822344118304),(1241,3121473),(1242,17181909173),(1243,140204713124024),(1244,13208413748962578186278),(1245,454892702778335270),(1246,66527433056285),(1247,1153060607123661005),(1248,828755250907422853),(1249,31434358922440823179313160),(1250,38387453524886736060530736),(1251,1139514621721690274),(1252,210565000568924),(1253,20669964324),(1254,114861087508179586827198500),(1255,1139531116677685405),(1256,9002961468658854166676),(1257,108210298332288151586324518),(1258,170428463489062),(1259,1711437685778645084),(1260,170432825565222),(1261,5132053807939250390002940544860292),(1262,563017030140674077),(1263,279252317310844960),(1264,279252317310812180),(1265,990909030104211589),(1266,175926021529632),(1267,1148555905367113890),(1268,563017030878871584),(1269,1333122667058085896),(1270,208915598884909),(1271,115466435870718985784246321),(1272,238048428572710),(1273,1860055372158091323),(1274,3547445),(1275,1148555359906676799),(1276,114861087508179586827198532),(1277,176480005750876),(1278,1157562001888608356),(1279,9261364506677514371220),(1280,9408830389920510238877),(1281,2924841),(1282,9002839869819446468756),(1283,1860056471401119782),(1284,27917680672),(1285,3481897),(1286,1148548761561579679),(1287,20804059167),(1288,1153061709319880894),(1289,1098995421160833117),(1290,69827377725472),(1291,66497856775239681491239059),(1292,208915598639155),(1293,1927609366165757972),(1294,169333045501972),(1295,936835043887792261),(1296,136904768659640),(1297,101165808459909),(1298,8301958157414907936913),(1299,139102651064477),(1300,1134986279256465449),(1301,1135044007711178792),(1302,140754200363177),(1303,170427859386399),(1304,3137895),(1305,1711436586065633372),(1306,136904768659625),(1307,1135011022027194523),(1308,136900540366996),(1309,175926021455889),(1310,175924612169745),(1311,16712007861),(1312,210015244755038),(1313,1720444885033295959),(1314,267426484283635801780595769380),(1315,34088081997856),(1316,1098996520874180756),(1317,140754200207544),(1318,21476155454),(1319,196271215050844),(1320,1013428127752904902),(1321,123709756727494),(1322,9445881521098324426911),(1323,77380661366798129219485894),(1324,139654017376430),(1325,66497856833789775383339156),(1326,136905574113464),(1327,33249445004553216239992870),(1328,9002839869819446362245),(1329,1720444885033213983),(1330,1607845547359404080),(1331,1153045214430601376),(1332,1153060607928934560),(1333,9445746396066401747101),(1334,208915598884965),(1335,23958855784),(1336,9372081014208897974367),(1337,117107921231941),(1338,846777897163456669),(1339,12819169447),(1340,1044962122310688903),(1341,117112082825397),(1342,37783433354957087375491120),(1343,1022418282630906004),(1344,118211795779765),(1345,9445800442560800989344),(1346,1067447680156934276),(1347,7674638256169192398983),(1348,1135011021691650204),(1349,1711436585125978141),(1350,1445725306757038142),(1351,4685968442362444513312),(1352,4685936917165052919840),(1353,228702579720224),(1354,13208364209916567396390),(1355,1044962121102721159),(1356,14362591365),(1357,1715941285204647998),(1358,4685936913315822567455),(1359,13577375654783514107952),(1360,9482639885311252005000),(1361,66497856797758229383905413),(1362,139104932913336),(1363,208915733127260),(1364,8781650092015765151889),(1365,1612358492500041769),(1366,1153045214430232671),(1367,9002970490149545255045),(1368,4612140932571448344608),(1369,4686035992507624718367),(1370,1720444885033402430),(1371,127557309071529),(1372,963869838073380998),(1373,11275640973),(1374,990909025943101573),(1375,98964167532596),(1376,139646433435753),(1377,138546787590249),(1378,116556353577044),(1379,7859263343234412232836),(1380,8117526758669507674244),(1381,4161183764),(1382,3557023764),(1383,11400574283493642354724),(1384,29058646064),(1385,210015244501051),(1386,20805214270),(1387,1139534415078768836),(1388,1148557009912316094),(1389,126035128867289459990429732),(1390,15906472101),(1391,1153061709319749822),(1392,1612358492500041798),(1393,1720444883154198590),(1394,15053020599039849799746),(1395,9335151509363249086643),(1396,13577299091390624038989),(1397,13208364209916567396393),(1398,202317321011248),(1399,37783433336941040001228877),(1400,16643858473),(1401,9445881522746920779935),(1402,15906611372),(1403,77078171589914098054824056),(1404,1148536116573946015),(1405,13208337187768711561257),(1406,13208337187768912887849),(1407,1720444884026662943),(1408,1139527817807437981),(1409,140202162667727),(1410,572017632325533727),(1411,68725651120160),(1412,886440029462144621684600930405),(1413,1720545490481061935),(1414,170427658084359),(1415,1144034165945630846),(1416,7674638256169058181253),(1417,65893984233300869403254917),(1418,1148557009039925461),(1419,959367887847833764),(1420,13134644787616139747396),(1421,9445872506202152755387),(1422,25503432811),(1423,208915733127269),(1424,126035128849273411945013284),(1425,208915598762076),(1426,208915598639163),(1427,1117010915759259768),(1428,127008492937429),(1429,1603340298196131876),(1430,1139542110049312935),(1431,940942028867007175288410570820),(1432,114861087508177387602452557),(1433,13134568226422474448964),(1434,134702322122836),(1435,8043748802220791185540),(1436,9445872513900345000045),(1437,108312969494662),(1438,119860593524836),(1439,14020966716625668907040),(1440,77078319285482020820205758),(1441,13134824933800324931652),(1442,1720444884026376251),(1443,623995532539951397781544075412),(1444,633901773896676362166604251298),(1445,107598235323386771133505541),(1446,981902380337037398),(1447,1148548762098712766),(1448,25300549670),(1449,29058646048),(1450,1044951675071275144),(1451,3800484181232660586504),(1452,1860056473280430142),(1453,4612154448320549060676),(1454,309521886043808464729033900100),(1455,29058572326),(1456,1612345298226110505),(1457,1044962121573073032),(1458,2941239),(1459,10957834409676634619940),(1460,8228216247351033626654),(1461,238051180060713),(1462,1098981675520925859),(1463,21542453298),(1464,66527365947421),(1465,207266465505321),(1466,118211795656837),(1467,127557107327109),(1468,1711436585126035547),(1469,108209781791927237704228900),(1470,118211594543263),(1471,1044949476047986823),(1472,1044951675071168644),(1473,27717001310),(1474,8560329705973257404550),(1475,8560298179126598172808),(1476,38388007008278688777617437),(1477,1044957722989609096),(1478,127557309087877),(1479,1044951675742814406),(1480,572010484828864543),(1481,463904849701183520),(1482,463897152649953311),(1483,131407076245695),(1484,9445881522747927675086),(1485,114362498449543),(1486,26390829465631),(1487,112713230590085),(1488,24092590118),(1489,1387164214124494889),(1490,7822356348138817650820),(1491,29059604542),(1492,4685968442361504858143),(1493,14610321265866765189166),(1494,108203325431501441642864647),(1495,139654017458350),(1496,14646949005897947717636),(1497,1468220762757849127),(1498,170431214927919),(1499,170431214927879),(1500,13208337187768711651407),(1501,140202431144134),(1502,9408961004756541432034),(1503,959381083127947397),(1504,1153045213557817503),(1505,11363649242107861958661),(1506,981901280825409620),(1507,139104932864184),(1508,101165808386193),(1509,1148554810553540792),(1510,1148557009174143198),(1511,1035950524204638342),(1512,1121513419298078868),(1513,101167217770629),(1514,92369648123944),(1515,1139534415078654100),(1516,14021128846213060010052),(1517,92367097765928),(1518,828761847977091205),(1519,13577290084191100600337),(1520,950348591616041092),(1521,1720444883556876350),(1522,1720444883556900895),(1523,7637744759774295195784),(1524,108313439436965),(1525,101165808386183),(1526,959375034069352613),(1527,7859141737249454227588),(1528,73751264213560905136504964),(1529,7859159753297432559764),(1530,756691059061342248),(1531,9187550532977523703905),(1532,8117526753722108256404),(1533,1098999269787607236),(1534,1616862093402554430),(1535,57128128270896396512624776),(1536,1603340847884836900),(1537,170431214927913),(1538,1153045214430232721),(1539,257522057164172478927826354196),(1540,1098999269653364869),(1541,108207347366681900420472928),(1542,139654017433777),(1543,1121517267790217349),(1544,140752589545631),(1545,1148544913002610895),(1546,139102516387973),(1547,76170591772482038597779605),(1548,572010482211487775),(1549,9445746397716004937877),(1550,86871083065377),(1551,115466436739914813580197950),(1552,15089819494550180372486),(1553,46732801204253),(1554,120960574529669),(1555,123709689569415),(1556,25233924199),(1557,1013431976714305681),(1558,1013431976714281105),(1559,1013429776952729733),(1560,9335088447423123341340),(1561,140754200461543),(1562,1148554810553598177),(1563,1387155418031472669),(1564,15385147558008279416877),(1565,1148545463832297679),(1566,4462669916623847844076646281920645),(1567,9445881514501254799550),(1568,16040902799),(1569,1013431976714690720),(1570,1013430876867518624),(1571,117110136447136),(1572,127557309087913),(1573,15906513068),(1574,27649359920),(1575,136904701288617),(1576,27918278760),(1577,7859141737249454235781),(1578,544992733677477917),(1579,1044962121572974728),(1580,9445881514500046700703),(1581,9335178530960543547549),(1582,1121513419297685637),(1583,1139534415078768788),(1584,139652406214782),(1585,16712106153),(1586,633902378359523121837267746975),(1587,34088216240160),(1588,20804059155),(1589,1098995421161300116),(1590,4161159200),(1591,6509969439),(1592,6509994015),(1593,122060220809351),(1594,1441185968370745361),(1595,1121523315238346888),(1596,1121497474097553572),(1597,15906414764),(1598,175928370397215),(1599,136903493353641),(1600,122060220833927),(1601,13503584176538181550119),(1602,14315123789751604518916),(1603,21475876912),(1604,8302025739450421870751),(1605,14021128846213060010020),(1606,1153045214564941981),(1607,4612172463818771496996),(1608,1148557009912447198),(1609,20804788274),(1610,16711999669),(1611,140754200354951),(1612,9445746397716004724893),(1613,20804788277),(1614,16711852201),(1615,169334790332466),(1616,76473782561670216627486877),(1617,21475229727),(1618,1153061706366836926),(1619,4161159216),(1620,1400686560898859058),(1621,8523259952),(1622,484579704875981214396874133141171615416356),(1623,127008694296791),(1624,7822356348138817724551),(1625,30830486412040401280090116),(1626,2576128491667288936085707345477676),(1627,563017030409109552),(1628,1134994526265442428),(1629,65894058146388948185825332),(1630,1117020812034900070),(1631,337590683657612277501896136644027333722144),(1632,210015244632123),(1633,8523620383),(1634,262463237744553761983627837444),(1635,16980582569),(1636,208922041360492),(1637,25703202848),(1638,4685936921015491215398),(1639,2435051291319650533380),(1640,14093884489946423287870),(1641,1008926177124515936),(1642,262470492037476332790507159556),(1643,13208364209916566986790),(1644,11363649242107862130708),(1645,995408230879887496),(1646,9002970490153370960005),(1647,8560118009301034123397),(1648,626473226745130336675490406548),(1649,103915929854108),(1650,119687567288493311217205314),(1651,20871110685),(1652,14765695109),(1653,636377652609917823842971320468),(1654,959370087072440480),(1655,563006585048571945),(1656,262474119257666047147430658054),(1657,101165808377992),(1658,1396172513494868009),(1659,1720444885033345086),(1660,1819512527802286124),(1661,9408979012007554154677),(1662,2535571103424878000936832075251758),(1663,10920940922625371480072),(1664,1337625720956297257),(1665,127557309087889),(1666,14315105791298295660560),(1667,1008894837888122896),(1668,76170370343991457789018236),(1669,1139534415213011140),(1670,1652879341253935148),(1671,4686017987454964064285),(1672,1135030815786934396),(1673,1044949475913965713),(1675,2251609940426824538008949281472556),(1676,1711436585126027349),(1678,21542936679),(1679,8560118012049813192837),(1680,623995531137845708197954158756),(1682,20871364649),(1683,208915733127276),(1684,29058646069),(1685,69827377815605),(1686,170435510526005),(1687,5111783788012525185950839473799364),(1688,2150098843603384418182525842767876),(1689,1657384043480219689),(1690,208915598770235),(1691,1720444885033345118),(1692,4686036011203080994878),(1693,21475344429),(1694,262470492037476332793191866412),(1695,14647034586384019038212),(1696,1819524075560099884),(1697,28992020584),(1699,69827109388382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752835,get4 s2752835 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752835 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb742fb85d519c1 0x7d632781f499c3 0x34561f083db161d 0x24009800f0dfd) (w 0x348e03783709a37 0x4c6a2c00f1975 0x2400986d69a93 0x353618482169a97)) (q (w 0x2bd26a7c28710ad 0xa7c48c86150362 0xa3a6a8c5d50bee 0x3c6844d538b5e) (w 0x6043a94d098012 0x354e6a986089aab 0x2464346823b138d 0x355e2ea85690ade))) (q (q (w 0x35660cb81930549 0x22864b688a10f3d 0x1e4a6adc06b0215 0x9d404e495d92ba) (w 0x4fc0a2815505ae 0x18dc27f415580f2 0x32406a87089abb 0x357e33c81ac8193)) (q (w 0x18aa6b0cc2b0ee5 0x3c00a4d63878a 0xdc26b2c0090026 0xa3a625c0711896) (w 0xbcc4ea4d67834e 0x352a641c58b1906 0x35a65348d4b801e 0x18826b5c2730e65)))) (q (q (q (w 0x5f43df4d6d8b0e 0x271c12881f69adf 0x29411881bc9ae3 0x35226b9c1fb1622) (w 0xc426bac4bb098a 0x35ca2cdc6210b36 0x35526b9c06f07ce 0x207454a4d7781ae)) (q (w 0x29642974d7992a2 0xf8419b837094b3 0x35c614e8d709af7 0x11a419780770cd5) (w 0x11a631c891080ef 0x23fa03ec07d0279 0x18ec0c7413d8c6a 0x19ae6bc8826831f))) (q (q (w 0x213a47fc8eb14d9 0x35f60758d7981de 0x1cea6bfc4750e75 0x45a6c0c3df07ca) (w 0x35f208bc21713ce 0x1e924f3c17d17a6 0x131439d47a5867e 0x32c06d8d789b07)) (q (w 0x3616266873a9af3 0x13ea6c3cc011131 0x215a6c4c8830c6e 0xb7453a4d8b8412) (w 0x36361398ab094eb 0x363e3a981850f0e 0x7da6c8c7c705ea 0x213c55882610092))))) (q (q (q (q (w 0x58c6c880cb01b6 0x279c3e3807105ea 0x220c6bb87a708d6 0x1c4c6c34d91885a) (w 0x182c1308757131a 0x32c427856b1562 0x11ac17a81631b1e 0x66c0da8d770f4e)) (q (w 0x220c4f387c71b22 0x28426c3c88f085a 0x2a746c7c8ad0c6e 0x154412882551132) (w 0x12413981fd03ee 0x271c0c28ab90f0e 0x108c14f8753054a 0x1e9c0b180710fee))) (q (q (w 0x32fa128c7c71aee 0x32fe3fb89c7039e 0x1d7e283875f17c5 0x2b9a41fc551107d) (w 0x32fc3af82a10ad2 0x1d7e41f88990966 0xcfc38786eb084d 0xe8c2b48c4b0a26)) (q (w 0x33ec3cc86110936 0x22b42fb8637120e 0xfb422884090ebe 0x1f1c6bb87a702c6) (w 0x213c41f88990a0e 0x279c12880cb01b6 0x10bc038842d1106 0xcc41dc8cd48ebf)))) (q (q (q (w 0x10442f98427065e 0x1ab432c80ab029a 0x1da413d86771226 0xa843b587630eca) (w 0xfb42598cbf17c6 0x2264283803502c6 0x21403a40ab907e 0x1dc3388669029a)) (q (w 0x1e1c35986b50936 0x95413a83150c62 0x73c0fb8d7104c2 0x58c3fb89c70476) (w 0x1de46a743b98172 0xee449082a10906 0x2e405588ad0c6e 0x32c06d884f0ebe))) (q (q (w 0x2c1f682f504a2 0x1f1c6bb87a700e2 0x23c4216888313ce 0x2ae2178d871156) (w 0x1bac5c0833f084d 0xc5444c86b30aa2 0x1e1c13983b99522 0x58c0388753030a)) (q (w 0x12cc0da8d770f4e 0x11405146598f8e 0x9cc3c3818507ce 0x2d523afc07104c2) (w 0x22623b4c55106a6 0x213c3af87691522 0x1c425986590196 0x35dc3d3816305ea)))))) (q (q (q (q (q (w 0x1d23afc1b50f8e 0x300428b856d081a 0x22a422888990a0e 0x220c24d84b119f6) (w 0x1d611d842f085a 0x32b45c085071979 0x2140898111067e 0x1d40a6814b084e)) (q (w 0x19c437586690e22 0x8ec18a86b30d6a 0x35443c389c704e6 0x1c41f68753030a) (w 0x1f1c6bb87a702c6 0x10b4441863713ce 0x1d621784010fee 0x248448c84830af5))) (q (q (w 0x22b431b8075053a 0x66c0d881b50ebe 0x2c1f684010156 0x361c45582f511e2) (w 0x10b444189e70f8e 0x1d6217888f085e 0x2ae36c80eb0f7d 0xdfc1de833d06f1)) (q (w 0x260c27d423b9702 0xdfc1c1839f0a06 0x1cd214ec7990c22 0x15ec28444b18d7a) (w 0x1a4403a4669874e 0x1d7e0df81fc80eb 0x1cdc29082ab0c41 0x3004387897b11b6)))) (q (q (q (w 0x168a155c5070afe 0x15ac15547378436 0x16bc31042ab8bda 0x1aac46d8769855e) (w 0x244e0e6864a907f 0x2ebc1bf833d06e5 0xd4c2998255181a 0x17e02f81d3131a)) (q (w 0xa7c14381b1042d 0x1a8c56a43738546 0x160c0e585209307 0x2b562b88cfc931b) (w 0x1c32573c63b1221 0x66c3af4c4b81d6 0x11d424280128ebf 0x32fe2d58cac997b))) (q (q (w 0x209c335875f0555 0x288c679870c8557 0xf4453e466b8302 0xbc63c837904c2) (w 0x28e467980e9005a 0x11ac47087b302fa 0xaac41e866b0f2a 0xfb420088250ad6)) (q (w 0x20c42f6855300e2 0x23e4217882d08d2 0x10bc03a842d1046 0xecc2d1407583b6) (w 0x164c31940e98b52 0x1d7e2438c988557 0x76c217890500e9 0x2f362c68bcc80eb))))) (q (q (q (q (w 0x18443cc839f1b11 0x12146bf4c798bee 0x12e4261873a9933 0x33f626a8d8499f7) (w 0x351623a8cbd1a89 0x354623984831a91 0xd6a65cc0ef1971 0x35c61ba8379077a)) (q (w 0xd2c2978c0d03fd 0x31066208632981b 0x16d26bfc3e10e75 0x1be2191cc210646) (w 0x7622dac0ef01d6 0x8040fe824f849e 0x36160df82b09843 0x182a526c6bd1499))) (q (q (w 0x24362358c37121a 0x25226c3c3c706e1 0x290a6c4c46708b2 0x1cea6c8caa711ba) (w 0x258c61b4d938972 0x365e08c813e9b2b 0x2442632c4c718c9 0xd0466a49118576)) (q (w 0x7346624cd58686 0x36566ca86a29b33 0x34b60ff88c11a59 0x1e1a6cdc3d70b4d) (w 0x367613082731622 0xf8c0aa847b1625 0x9841398d9d0f0e 0x5cc51d41558fee)))) (q (q (q (w 0x367e32d83109b3b 0x32aa6d0c08b0145 0x1e9c0aacd7d02aa 0x5f403880b9018a) (w 0x11cc241873a9b47 0x2f04239873a9b4b 0x33126d3ca6909fe 0x220a6d4c2ed05e6)) (q (w 0x12ec39d4dab94d2 0x9cc5ef4dad9782 0x33e61768cf89b5f 0x369a6d8c58d1335) (w 0x2f8a6d3c88302fa 0x9cc5484db385fa 0x369c6d58dac9523 0x1eaa6d3c88302fa))) (q (q (w 0x25ec5bd4dad818a 0x68c68082930d2a 0xd2c2984db584fa 0x1aac17b8cf49b6f) (w 0xb0646082c09b73 0x17dc31683c915bd 0x27fe55d89fe8c5b 0x32fa55dc45f0f4d)) (q (w 0x189431185870b0a 0x1744274cbf8602 0x32c02f884e9b77 0x152443d405f81b6) (w 0x152c5ed4dbd9016 0x37062a588189b7f 0x25ba6e1c54510f5 0x152c400496f80e2))))))) (q (q (q (q (q (q (w 0x371e2a5880e9b8b 0x2dea6e4c33f1701 0x68c3538a0b0e3e 0x372e1e2837096f7) (w 0x14ca52cca590a61 0x14fc4444dcd8696 0x36ee0338dba9b9f 0xbdc6e8cb7b19e9)) (q (w 0xa2e48f828a9ba7 0x247e17b89b10626 0x14ca183c3071a99 0x18124d8c57d037e) (w 0x1dac5f146058fa2 0x17e468d4d4d9b72 0x60414e8a690fa2 0x37562cb8a109b73))) (q (q (w 0x2a0e3088a830f31 0x22742fb8dd78302 0x29a43024dd9890e 0x18162438181053a) (w 0x30026dcc4871b71 0x12ec6a54a6594ca 0x5e43af8a690fa2 0x5f4632475f890e)) (q (w 0xa0435a831098cb 0x37762668d4a9bb7 0xbac17a8a550f65 0x130c4c388569bbf) (w 0x24841048d5107b6 0x1e626f0c5cd0cd2 0x6042814de3873e 0x37563168dd49bcb)))) (q (q (q (w 0x18426f3c2c505c1 0x9f461b4de39bc6 0x50a6f5c7a31bd3 0x35d26f5cdeb05ee) (w 0x18ec28185010906 0x24e427c4d7582fa 0x160468b4939914a 0x37b66c984fe9a2f)) (q (w 0x1e9c3c384871809 0x220c0af816302ce 0x37c60ce828e9bdf 0x364a145c28b13c1) (w 0xa426c9c62f0c5a 0x37ce13e82f70286 0xb7a1d3c5cd074d 0xad468f42df8a7a))) (q (q (w 0x21ce2a588729a3f 0x30aa6bbc2b51aed 0x17340c74df5830a 0x2a7e29f8a9e831f) (w 0x33fa6fbc5cf0599 0x2c6674cff8a86 0x32ce18f8cb2999f 0x19a208bc2d3022d)) (q (w 0x2db41b942d38b9a 0x19a618f8cf086e7 0x2b524f3c2b513cd 0x156410a4ad58ab2) (w 0x2db618f8cd4842b 0x1c6266ac55b1a2d 0x14e453247198a7a 0x25f62a0897c94cb))))) (q (q (q (q (w 0x35ca0e1c31f0385 0xc741cc431f8306 0xe665958cac863b 0x33e2ea82dd019d) (w 0x123415185c90839 0x32b616e80e50baa 0xc72678c63b1495 0x18ec619431d95da)) (q (w 0xae45524d178b9a 0x37e638f88a49ae7 0x2ab26fdc17f0215 0x16c44f84aad82be) (w 0x15fc5f181910ed6 0x27c6216880a8323 0x21ea6fec3bd0a59 0x36d443d4dff8a72))) (q (q (w 0x202c48588231c03 0x26ea701c5cd0c06 0x381e13e8e05838e 0x20644188e09913a) (w 0x9bc39c87a29c17 0x203c4138dd90f82 0x381c56687b09bb3 0x1e5424387989c1b)) (q (w 0xc3c0af816314d2 0x9bc50788c10d66 0x20046ef87b3038e 0x17dc6328dd91c1a) (w 0x18ec2e68d171c16 0x49631d81249bb3 0x31944128acd0f7d 0x224c2fb863b1a2e)))) (q (q (q (w 0x37662168e031bb2 0x1a54701c8c11935 0x68c13e82931c17 0x38362598db28527) (w 0x208c405826f1be5 0x2f046b44e0f885a 0x37640928e0e9ad3 0x38461378dea824b)) (q (w 0x173440788271b72 0x384e68b863b0c3a 0xa762fc84730539 0x38326b4c17d1ad1) (w 0x1ec470ac8d50d4a 0xa746e982f71ad2 0x108c2e6861d0c76 0x71c5d084da9c2f))) (q (q (w 0x254470dc2f71c33 0x345c7098e171002 0x385e6ec8e0f0846 0x37e270ec63b0bc1) (w 0x15fc6a686a7084a 0x384c406882519ea 0x108c092853705ee 0x4966ec8e0f1c2e)) (q (w 0x2aaa6a6c6a30565 0xbdc5d0c1c71742 0xacc5b288a49bb3 0x221a452c191084a) (w 0xbdc4524df99bb2 0x21f42bf8541038e 0xae44db88871ae6 0x2296216880b085a)))))) (q (q (q (q (q (w 0x49609282b9178e 0x383e4d680ef0191 0x34b2709c2f71c29 0x30dc6f9869504c2) (w 0x384c3de8e0f0f3e 0x21f42a9807104fa 0xaec2e681231206 0x10b409281db11f2)) (q (w 0x49415d8ae70c06 0x21f46ff80749a5b 0xadc1468ae710fe 0x34b415b8e158246) (w 0x4962e6842d024a 0xdda696c4bb1b05 0x17c44c4d8380ba 0xf841ed800880bf))) (q (q (w 0x1fc62180089c2f 0x5046be81590232 0x35c24382dd028a 0x1634554407f82fa) (w 0x15040ef414189aa 0x22646d8873a82b3 0x31e429c84730906 0x220c31b85d5111e)) (q (w 0x31e6686858a9887 0x343630883a306f1 0x151c13481f50731 0x2054149882c83eb) (w 0x1e1a134c125115a 0x2e0c626429382ce 0x22b417b881504de 0x2e9c3744399824a)))) (q (q (q (w 0xcb40188411054e 0xd2c6be806706e2 0x183c2798da51af2 0xbdc2ea83ed08a2) (w 0x369c40a8dd91132 0x22b41cc84b30f8e 0x494134842d1106 0x70414182148823)) (q (w 0x1cc415982af1a66 0xc5c35986b91182 0x13f43c383d102da 0x1fc3d384111bea) (w 0x12bc25687c702fa 0xbdc1cc849b0966 0x220c426854704d2 0x205413788ad085a))) (q (q (w 0x1fe092888f024a 0x9bc49482eb1b25 0x1f1c2fb8dab1bde 0x68c44186371b4e) (w 0x9b417a892884d3 0x9a40af81850f0e 0x1fc31b8da70f8e 0x20540d1842d1106)) (q (w 0x1f446f64269824a 0x104626184988733 0x18dc6d583991b4a 0x9a444743999106) (w 0xa9a134c125105a 0x29140cd82a1020e 0x22640e385070a7a 0x353c2b48da5179a))))) (q (q (q (q (w 0x17dc4b589191242 0x6143c3826d0c6e 0x21433446e98baa 0x52c213814d0226) (w 0x71c44c88a90936 0x23043758a0f038a 0x1dc18786b30ce2 0xfb417a86e9138e)) (q (w 0x369c3e387f7113e 0x6043d3815f0c6e 0xe640c2878704da 0x2054216888300fe) (w 0x4944478269024a 0x1fe145831280ef 0x326a042c6b10ed5 0x2f8c212851f16ca))) (q (q (w 0x141c2bf8539010a 0x2a645c0426985ee 0x12cc4688427067e 0xfb420084230f8e) (w 0xcf2145c8ad00e2 0xcf605283a50056 0x9f44568e0b0521 0x22621d2c125105a)) (q (w 0x196412846699522 0x1f1c17e85d507da 0xe9420082b513ce 0x22b403b842d1106) (w 0x14e402f4659824a 0x223c15a84010cb2 0x1dc14680750a6e 0x17e1d28125113e)))) (q (q (q (w 0x369c3e38acd1059 0x10b4441805f0c6e 0x343439d43a5824a 0x130c25c84eb09de) (w 0x175403a85371886 0x18dc1cc83a5051a 0x1dc038805f0bee 0x49444f842d1106)) (q (w 0x1de1378caa80bf 0x229444388231016 0x10b44414125885a 0x15f426d4125824a) (w 0x135418482aa874b 0xb7c501894c8557 0x242c411887b038e 0x202c2e6840d114a))) (q (q (w 0x49430e842d1106 0x2f1a092c05f0c06 0xa7426e43098572 0x18146ec8b3c89bb) (w 0x108c5348db9053a 0x181624381810fa2 0x345c302875f09b9 0x121c0c084ff0fa2)) (q (w 0x13762e6863b0846 0x1e8a302cdad1061 0x1e8232cc827018a 0x1962338c825018a) (w 0x173431d8c331bb2 0x31447c46e98ce2 0x137430286e90f26 0x49426f805f0c06)))))))) (q (q (q (q (q (q (q (w 0x18ec2438dd689bb 0xc2a302c5cd0bee 0x1ba66718dd5058a 0x3142b4865d0f25) (w 0x31943748de10a12 0x18143388c330cb2 0x49431d84dd0bee 0x494184805f0b9a)) (q (w 0x1126224813e8613 0x137613782fd1bb5 0xaf4284ca231af9 0x22b457884dd0f8e) (w 0x1e9c0c0840d0732 0x137c02f882d018a 0xc244478815024a 0x5144ff8ca089bb))) (q (q (w 0xb7424385d5031a 0x49402f80b90302 0x355c289460589ba 0x7142d882830c9e) (w 0x23043888a0f0eaa 0xbd418786b30d6a 0x223c3fb884d113e 0x2bc426f8da70f8e)) (q (w 0x144a187c81504de 0xc042d585f3042a 0x161c46d87110c46 0x2a3c35986b50b0a) (w 0x22b425982fd062e 0x58c578826f061e 0x137c2068da70f8e 0x223c40a884d024a)))) (q (q (q (w 0x1e9c05e80c309ba 0x30e02f83090c0a 0xa0c0e281c103e9 0x12b415782b30b62) (w 0x23043888b83095e 0xbdc18886b30d6a 0x18dc456826f017a 0x223c30287a70186)) (q (w 0x213444f812500be 0x1a9a05ec309102a 0x32ea061cd330e62 0x130c25c87790026) (w 0x28e470988a0824b 0x244431d890310fa 0x10b409188f9018a 0x17c05c86030576))) (q (q (w 0x7d62e680bd03b6 0x7d415b842d1c29 0xdca0fac0bd0b9a 0x55414542b7938e) (w 0x3143d380710172 0x40c1cc88ad05ee 0x76c216805f120a 0x1f1a0aac1f5017a)) (q (w 0xe644568e131b46 0x17c21688830206 0x2f40ed81f5120a 0x22642a881548517) (w 0x55605e81f50516 0xfb420084b30771 0x7fc4b082551b1e 0xa8c16a89c703ce))))) (q (q (q (q (w 0xd6c13982f51572 0x6c411d8b810096 0x1d41288537036a 0x1f1c062882d1296) (w 0x6140be87a70f0e 0x5543a9815f0302 0x1fdc216888300e2 0x2e405e81f5113e)) (q (w 0x17e200842300be 0x2f623984bb09fd 0x17a0aac3db1911 0x248c43e41e7885e) (w 0x8ee2ea82b683eb 0x9463f4853b0fd9 0x1e82145c5451b9d 0x15143f442b78a8a))) (q (q (w 0xc0629f882685ab 0xa5a184c0ef1895 0x9fa187c1a312c6 0x9fe41582970352) (w 0x352a1b9c3df09f9 0x256a1dcc4770912 0x106a256c0d107f2 0x1e4446c44dd805a)) (q (w 0x35b2302c5d30bee 0x38c0a242fb85f6 0x122439d465980f2 0x121c3cd465d88ee) (w 0x34450b467188fe 0x1e462a68a208ebf 0x20ae3e889bf1a91 0x234a452c3530a65)))) (q (q (q (w 0x1f564ad841b0faa 0x3522454c48d0ba6 0x6740c448d187ee 0xe3419341898346) (w 0xce419a83f907ee 0xde420e834b06a6 0xca2469c54d06ee 0xfe42988a79032a)) (q (w 0x106c01283610b8a 0xd862a688d3083a 0x626005827d0311 0x2342469c4891a91) (w 0x11dc46948d19876 0xac012809e91a7 0x118e231894891f3 0x140c2b483d11a65))) (q (q (w 0x16bc17d49038c22 0x9bc139877285f7 0x248e05d864e9233 0x3a4a5c7390f8d) (w 0x1bca4adc39b0782 0x1f3414b49618172 0x36f40d187cd8502 0x48a4b5c80b10f6)) (q (w 0x50c5d149e78576 0x27fe13e8ba28287 0x2f0a501c0cd0839 0xfdc20c4a178182) (w 0x2e9e2e984771573 0x6641c683f70b95 0x8241854bc3832e 0x379c1694c43840a)))))) (q (q (q (q (q (w 0x313615d8a4a9897 0x106a632c9f51745 0x174c46c87990746 0x1b8c14b4c898bee) (w 0x11dc2448cd28dc7 0x11fc06f8c889943 0x7541ab85349977 0x3ec28141d58b22)) (q (w 0x174c2fb8de31912 0xf6c27d435788fe 0x2a4e1368a929a1b 0x2e826abc38d0651) (w 0x338c6ea4ba1860a 0x248430281391bce 0x1c826bcc47f0ba6 0x130c5e64c6598ca))) (q (q (w 0x3bc0758324979b 0x12346c7cce90836 0x1b41bc4d9381b2 0x2ce62f58b389b47) (w 0x28420eac1d5001d 0x23642b485a30afa 0x18b465048d984de 0x1cc418882eb11b2)) (q (w 0x176c3a587470d7a 0x10c46de880b04de 0x2a7a46cc431110e 0x1cfc46d898b1672) (w 0x19424c5c7470e62 0x77c05d80c10392 0xdf42bc819d111a 0x2a7c30f85a7072a)))) (q (q (q (w 0x1d2c4fa86850afe 0x1d1c398873f11b6 0x1af464341c98bb6 0x202c13785db0e96) (w 0x262c25781c8872b 0x23620e4c5db0c06 0xe562188dbd072a 0x22cc1758c590f79)) (q (w 0x1fcc39745798622 0xc4c1358cf88ca3 0x2a1c36b472f8632 0x33820bbc1771622) (w 0x23ca446c48d01ca 0x106a46cc5810682 0xf746a5498b81b2 0xf745874a8787c6))) (q (q (w 0x4ac4224b1187c6 0x2ce6349872e8257 0x90262cc0c11089 0xf746d04ce187ba) (w 0xc941fc8a029b43 0x33a41bb837906a6 0x280e29b82d500e2 0x61c1a980eb064d)) (q (w 0x7fc12a82750a66 0x32b411d81d11a3e 0x37c15a80710ea6 0x1e4c45987b084ab) (w 0x369606f88049a3f 0x9bc2fb89a31205 0x203457088189207 0x369e66081c29347))))) (q (q (q (q (w 0x32ec6f18d790a05 0x174c2fb86371912 0xbec1484cbb88fe 0x363c05c893504fe) (w 0x268c70683430f62 0x25ec46d8cbb1032 0x176c3a5873f13ea 0x200c29f81e7101a)) (q (w 0x202c23f88110f9e 0x192c5d542fb8862 0x31a40ef8b330032 0x33fc4c682c1065a) (w 0x302c20d83eb038e 0x25ac41180df1236 0x1a1435585071076 0x1d04388874b13ea))) (q (q (w 0x176c39f897b175a 0x21ec17d826f0a7e 0x5b413143eb8862 0x77c00c8ccf0c9e) (w 0x1e7c0e38cff18d2 0x2eb413783eb091a 0x1af4355868512f6 0x21ec2ed874b0e7e)) (q (w 0xbec43f883b0a7e 0xfdc50042638862 0x25ae6138d8287d7 0xa74570870d067e) (w 0x33a46d28947019a 0x11fc2e981e70846 0x25ec3988903100a 0x1cfc3a386bd061e)))) (q (q (q (w 0x174c2ed874b0e82 0xa7623f88050172 0x209444981c90f41 0x222c6d28cbb01b2) (w 0x174c402826f053a 0x17642aa847f0a7e 0x72617d82630016 0xdd41ed8c2706b5)) (q (w 0xcb40278ba706f2 0xa760d182df03c6 0x187c2b7856d1b4d 0x254454f8ae1152a) (w 0x268e439826f1062 0x28063ff8d8f0f95 0xbc454a861f0385 0xbd4500857f15c2))) (q (q (w 0x2ccc2b7856d0622 0x11fc06f8bd7065a 0xa744d1826f0c6e 0x25ec46d873110e6) (w 0x1d1c35e86850e22 0x176c3a587410e7e 0x98c31b853f0846 0x176a0e1c2fb04de)) (q (w 0x18dc0e1889316e6 0x98c17d853f0392 0xdba0e1c5d90aaa 0x346a021c3790086) (w 0xcd46138d83069a 0x317c5eb874d07ee 0x37c41341c98fda 0x27d40e480b90d86))))))) (q (q (q (q (q (q (w 0x155444485db0e96 0x21f44078dc70bb2 0xaba0e1c4310386 0x211405d864f19f2) (w 0x22a46b3879f18b2 0x1aac43f896104fa 0x33ac58b41c993ea 0x54419685170336)) (q (w 0x9f45db81c882a3 0x176c3a586ab0862 0x1ef41398d068393 0x32842c989bd0af2) (w 0x10945c142639912 0x1d4c131888715c2 0x255c15a823b0f3e 0x1f940e4882301be))) (q (q (w 0x1cfc4bd874b0d7a 0x726218887b0bb6 0x8ee67c8bb70c9d 0x2114131c0bb055e) (w 0x1ef46c9879f18b2 0x21fc13e8d670eaa 0x27d435584310fca 0x54214ec5db0e96)) (q (w 0xa7441180df056a 0x176c3a087110392 0x7d4218887b0a0e 0x54600581c30862) (w 0x28040e4c0b91089 0x1f2c0be8c4683eb 0xa7617b82f51062 0x57c0c289730f15)))) (q (q (q (w 0xa72178c831188e 0x7d623f82f503ea 0x1aac0fa88d505e1 0x2e0a0fac5db0e96) (w 0x10945f1429d8966 0x1cfc4bd88db15c2 0x2a42178c2f70bb6 0x6143df87810966)) (q (w 0x2094623815f02fa 0x7d417b884705e2 0xa2c0a881c31976 0xbc631b835682a3) (w 0x544218887d113a 0x1f021abc84705f7 0x311c0af817d1096 0x70c17d8357104e))) (q (q (w 0xa2c218815110fa 0x10c44ff887a82a3 0x1e7c450888c8387 0xd5e3078d8e85f7) (w 0x17241968b43054d 0x186448d841b0ad2 0xc5a28bc0df0ba6 0x2aa4175877f02da)) (q (w 0x16341a584d50c66 0xbec1ab85171942 0x208c06f8ca30f7a 0x27d435e87e50386) (w 0x176c3a087110e96 0x9bc0a885f710f6 0x10c44058395110e 0x70c30e86408387))))) (q (q (q (q (w 0x32820e1c5d9072a 0x5b46c7877f19c2 0x36140fd42fb8fca 0x1c417d873304c2) (w 0x258435581c30aa2 0x1af445987bd02a2 0x27d413e828f0336 0x10c441185db0e96)) (q (w 0x1d546c987bc85f7 0x1d2c35587e504fa 0xbec3cf88230bb6 0x154412a42fb8862) (w 0xbec21887e502a2 0x70e2188dc30386 0x261c06c89031a3d 0x17dc31b8de3100a))) (q (q (w 0x280212ac47f0ba6 0x9f449887550172 0x206444988310346 0x176c3a589f50d56) (w 0x334077870c85f7 0xd5e3e987b31b1e 0xbec14e8ce91936 0x1af439f847f04aa)) (q (w 0x1d1c398874b0d56 0x70a12ac1c30bb6 0x211c1ab42fb85e2 0x33a417d81f5053a) (w 0x70c23f85db0e7e 0x15443d641f584aa 0xd4c4b542558b8a 0x2e141a58bc285f7)))) (q (q (q (w 0x17142e082fb1592 0xbee674891b07ee 0xd5e30c8add054d 0x7563a681d5138d) (w 0xf24399815f09f9 0x1f3c5e1853504de 0xd9c1ab81d5032a 0xfdc19a82fb06be)) (q (w 0x2f5c2e085c90b8a 0x5442e980df1236 0x7560e181f508fe 0x9543a682b51ab1) (w 0xbee06f85d318be 0x1d340ca8db71785 0x17042e28255066a 0x15442e98c5f17ae))) (q (q (w 0x7d417d81d484ab 0x1e020eac1c302a2 0xadc4f0816d0a8a 0xf9c56082f704fa) (w 0x3645018abf05e2 0x174c6df82550172 0x70c0ea847f02a2 0x7d417d8dbe83eb)) (q (w 0x5460a881c303aa 0x1db20e1c17113bd 0x2e8a0eac17102e6 0x7d60b88319122a) (w 0x206212ac981197d 0xe8c1ab42fb85ee 0x106c2e085c918b6 0x123407282dd1602)))))) (q (q (q (q (q (w 0xa0450440e58ba6 0xd3c2a885308503 0xe563a185da86af 0xf262ac855f0c0d) (w 0x204228bc3f50855 0x14dc576826f0aa6 0x187e2dd842a8af3 0x14b23a1c26f1609)) (q (w 0x5ac458476d8a9a 0x223653688248f5b 0x240e31c88310bda 0x2b94254c4a909d1) (w 0xab40e0868f15aa 0x2c9458385af0bde 0xbd40b189dd0c16 0x1ad446286b31182))) (q (q (w 0x119445986bb0e0e 0x1ad446289031046 0x2082481c8291166 0x13a4250891581e2) (w 0x2c3478ad515ca 0xbcc46349619052 0x2c942d785ef12c2 0x231438386090c16)) (q (w 0x1acc35a86bb1182 0x11941378b070632 0x200448187b302e2 0x231e15c800b0576) (w 0xc4435a88c51119 0x22362f682f704de 0x231c41186391062 0xaec3ca882f1002)))) (q (q (q (w 0x70469849038572 0x4a433382ad12c3 0x1acc460800b0c12 0xa3c0d0819d118a) (w 0x258c13e82910176 0x4a613783110d6a 0x4a42f8896113a9 0x1acc460800b0176)) (q (w 0xa3c0d0819d0522 0xc4435a896304fa 0x50c58e87a104de 0xc4435a88c504fa) (w 0x326c457412984de 0x230409488850c72 0x240c13783110d66 0x236c3ae89ee8253))) (q (q (w 0xa446f9869513ea 0x20320cec5ed04fa 0x1d72333c5ed14da 0x206433386b18d62) (w 0x4a440b880b0c72 0x202a094c9030576 0x21ea4b5c2fb186a 0x30d444289818d06)) (q (w 0x177c094896b1206 0xdca4d1c2bb0bba 0x1a0c4494373898a 0x25ac4d188af13ab) (w 0x177415d812905ee 0x7d2094c9030bbe 0x2314305496b84de 0x27824f7c56b1347))))) (q (q (q (q (w 0x151c2d14a01818a 0x18dc5cc4a038ad6 0xb1c09a811e9413 0xca09ac14f0162) (w 0x82411c82330266 0x15ec1ae8365064e 0x4d430b842b18e6 0x378a099c0b1029e)) (q (w 0x53e23981358bf2 0x378a104c4b10b49 0x174c0a742c78b9a 0x15ee23986e6829f) (w 0x2c40998213023d 0x15ec1c183fb0e8a 0x11cc27f818109f6 0x21b42a28732823f))) (q (q (w 0x37ca099c15f03ce 0x9cc099457b818a 0x4ce23984ff023e 0xf9c099811f0ef9) (w 0x4ce0f3847309f6 0x17e4163811f10e9 0x11cc09981e709f6 0x9f46ca8c9a823f)) (q (w 0x11cc09a84fa8267 0x13fc0af8d6a826b 0x4d44a08ac50ef6 0x11cc27d83e7029e) (w 0x6642e5411f823e 0x22c43e54135832e 0x207c0f38820829f 0x21d402f8940858f)))) (q (q (q (w 0x5440f386de80bf 0x1b9e1a4842a8c2f 0x33623a2c4bd1a19 0x12f437348b1959e) (w 0x126625e84988dcf 0x2a465a681e71789 0x2b3e21585c50a69 0x4c1c683251a15)) (q (w 0xf946178bc5001e 0xb4625e82d095bb 0xfaa576c4b7023d 0x2c9434543eb88f2) (w 0x33e46534b01967e 0x159625f8564967f 0x1c4438e81dd0a29 0x15fc17487630eca))) (q (q (w 0x7762b585071a6e 0x106c20f8441092d 0x1b43ba42e98bae 0x1dbc07587269687) (w 0x42c5f5806d00ce 0x16f42e48c6a8edf 0xc9c194842a975b 0xbdc2f68cb69787)) (q (w 0x1d5c53789f8978b 0x25c43f347f38fe6 0xbd40b583130d6e 0x3c41ff4a6f8dae) (w 0x2ba2537c6fd14de 0x2d643594ae987aa 0x2b562f78ad496b3 0x2f5e2328b250c12))))))))) (q (q (q (q (q (q (q (q (w 0x2ea256ac5f115a9 0x54442d4ba984de 0x6642984c0b83ce 0x30be3f0834f032a) (w 0x316626784c91a91 0x316e4108151058d 0x58c6cf89851561 0x80a4c2c56b0f2a)) (q (w 0x1bfa651c6c70582 0x65429a4ca78afe 0x1a0c3f44cb78332 0x27fa65fc7fb1977) (w 0x1b64378867f12c6 0x1bfc0e3854104de 0xae436b87970e1a 0x1c00881990576))) (q (q (w 0x174469046f1801a 0x84c0c98197040e 0x1c41ab8c2099b3 0x1c3434187cf0aa6) (w 0x1b643fd8cd919d7 0x6540c986f1136e 0x3400380110332 0x1f3c2a78c2e8de3)) (q (w 0x1b642bf86830fda 0x108c00680070022 0xaec3cb8ca69a0f 0x66400680070022) (w 0x445528ca69a1b 0x1c32653c00d000e 0x329c3fd8cd91a0e 0x4437887ff1a1a)))) (q (q (q (w 0x1882378c00d000e 0x1bc436c82f7106a 0x3400380110bda 0x23242a08388994f) (w 0x1a9c355871f0ed6 0x1bfc464c1c719ea 0xae4386879705ee 0x173463186d70332)) (q (w 0x341e008800d000e 0x2a9436c8e1b0dfd 0x173463186d71a0e 0x443ff8ca70ff6) (w 0x329e378800d000e 0x1b6437f82eb1ba1 0x153436b870d1baa 0x242431a82bb0572))) (q (q (w 0x340038011136e 0x319426d4d07841a 0x1e5c13e86ff0db2 0xaec15c86d70e1a) (w 0x66400680070022 0x336467586d898cb 0x329c68387fb18ca 0x6640ca81930de2)) (q (w 0x1bc600680070022 0x7e4610806b04f1 0x6540c9800d040e 0x79c4bc41f9841a) (w 0x174415c82a519b2 0x1f840c9800d032e 0x154c0fc46f18de2 0x1fdc28d81f98576))))) (q (q (q (q (w 0x319446486d698cb 0x1bc4386857f05ee 0x1fdc0088007001a 0x282c4a687e89193) (w 0x1bc43868cf50d4e 0x1c00881c70fee 0x18d46ea4c65801a 0x31941758cbf194f)) (q (w 0x232437c851b041a 0x443fb86f10e1a 0x1f3a464c00d000e 0x1fdc28d88c903f2) (w 0xaec2a7896e83f3 0x153431a8a589193 0x8340cc81951866 0x1b5c65d87fb0b9a))) (q (q (w 0x1c340fc87ed1192 0x1c00887f70de2 0x174c09a41f9801a 0x23d4310413587ea) (w 0x17dc09a46f18bda 0x9bc3288a028fef 0x442a886d90dae 0x1f3a464c00d000e)) (q (w 0xcb413783d1156e 0x15ac3f985a30b42 0x176c36c87470e62 0x3400380111192) (w 0x1eba16ac7ed05aa 0x232600387f385ea 0x1f9252cc0070f5d 0xc5c0b5830b0aca)))) (q (q (q (w 0x8342ed874b0d7a 0x1c30b86fd0426 0x29640a3800d0022 0x1c00886171192) (w 0x20fc39f4a59801a 0x1ffc2ed883f8e96 0x1b5c13788c914b2 0x1bf461783570a6e)) (q (w 0x15f416a87fb0c2e 0x1c0088199032a 0x32da16ac7ed001a 0x9bc5e24357869e) (w 0x2ade53686d894b3 0x106a3eec42f0fb9 0x25e44628c2f9992 0x15ac3f387d30e82))) (q (q (w 0x1b6436b86df0d06 0x14d42a8835f085e 0x1f8430b87fb0a5e 0x6543f682d506ae) (w 0x3400380110332 0xa442d78ab6832b 0x4405c80df0e1a 0x1b5a0ccc00d000e)) (q (w 0x65c58b82b51806 0x4400681950326 0x29cc30542d5800e 0x66436c856b17b2) (w 0x1d044fa8711118a 0x10bc2ed86df0e96 0x4430b87fb0a6e 0x1c320ccc00d000e)))))) (q (q (q (q (q (w 0x18242d782d51746 0x106c03884510dae 0x1aac36c84231ae2 0x1d04462874b13ea) (w 0x65428d82510bb6 0x4400686170ff6 0xcb458c42d5800e 0x176c3a0871105aa)) (q (w 0x65428d86d904a2 0x1c00886170ff6 0x6663ee8199001a 0x25e438682511089) (w 0x146c0cc80b9085e 0x340038011032a 0x65c15a8b168333 0x6640fc42518326))) (q (q (w 0xcb42888c2e8333 0x1b7c4e58bd905ab 0x2314388874b13ea 0x1c29d85db0e82) (w 0x211405c800d0022 0x330c3d743578a76 0x1f941c68b030ffe 0xfd42938c5f08ee)) (q (w 0x4400686fd0dca 0xd244ed4511800e 0x1f7600680070022 0x1fc04f8c1d0fc9) (w 0x13441df80fd01f6 0xbdc24d815b097a 0x1ffc3ee842b071a 0x2e409a87f70bf2)))) (q (q (q (w 0x289c2e980810a22 0x81c1ab87fb0dca 0x1b7c1fa8195041a 0x3400880070dfa) (w 0x120417340fd8fd2 0xa9c53787e508fe 0x25e42eb844504a2 0x81c36f80fd0fa6)) (q (w 0x1bf41098193032e 0x3f600680070022 0x5400389bd0f5d 0x4400687d301ae) (w 0xad44b74135800e 0x56e29b85430f9e 0x4d60ca87d3026a 0x59c085806d0e4d))) (q (q (w 0xffc17a831302be 0x34003801101e2 0x56c2ed874b0d7a 0x23241594193832a) (w 0x64c15a86d7038e 0x4d42ed874b0d56 0x3400380110dfa 0x6543e9815b0332)) (q (w 0x12fc504400d83f2 0x436242810c8023 0x192a09ac53f1089 0x1fc43eb868b176e) (w 0x1c3f9831082b7 0x56c17688d4800f 0x2fc06389cb0436 0x1aac13e8bb5026a))))) (q (q (q (q (w 0x14fc2ed874b13ea 0x66400680fd032a 0x1d2c35e800703f2 0x6540cc853f0bb6) (w 0x2fc409400783f2 0x3f623e8a66801b 0x2c1209ac0b90215 0x2ecc28f415b8afe)) (q (w 0x11545bc41938a42 0x65e240841a832b 0x9bc53688eb1405 0x17b447f85a28333) (w 0x7e62b585390afe 0x307a103c47109fd 0x37d2106c5ed05ee 0xf9c1b74213890e))) (q (q (w 0x2e0c39f85db0a6e 0x18ec1f38de484a3 0xc9c1c582510e76 0x1c1928381070a) (w 0x1c9c109849b090e 0xffc0b181671aca 0xe041c2838b01e2 0x12fc5e14213800e)) (q (w 0x1c10986f906af 0xe360038bc28427 0x94439d82b91791 0x1aac64d870d01ae) (w 0x35943938a410ed6 0x1be41ff816302ce 0xe3424d84bf0982 0xc941c582130dee)))) (q (q (q (w 0x1c1c08385064e 0x267c669421382be 0xe041c2838b0426 0x1822109c423000e) (w 0x1c1ab425188b2 0xe362a9890886af 0x1c34288c27d18d9 0xc9421986df1502)) (q (w 0xe141ab8cd30426 0xd5e003838b0702 0x1bf635988c111a9 0x1b5a3ebcb6f062d) (w 0x172c13d8c6318ce 0x1c342e889b50c4e 0xc9c195842b0a22 0xd5c39d82130652))) (q (q (w 0x1c1c0838b070a 0xffc2698bc286af 0xd5e1ab800705ea 0x1c9c36b83e71a45) (w 0x1acc18b827304de 0x1c19383251706 0x13641ab86f90426 0xe2c1c2835701e2)) (q (w 0x1c5e1849b000e 0x84c17e87ae8427 0x84e21183570df2 0x14c4296825b0b31) (w 0xd5e357819284b7 0x2e121ffc5451679 0x1a0c59e44d98a9a 0xe041c2838b0a5b))))))) (q (q (q (q (q (q (w 0x2b5c5484599800e 0xca419285990dee 0xe2c1c083850426 0x9c42d446af800e) (w 0x166437b472787ae 0xe041c282131522 0x22c22ccc0070716 0x1a7c51982f90b56)) (q (w 0x1b642b585470346 0x10642288bd10172 0x1c19283290b9e 0x25ac59e469f8b32) (w 0x1bdc246801504fa 0x16642e784190d3e 0x1abc6698329064a 0x1c1c58381070a))) (q (q (w 0x1664218884e8b33 0x84c5a686af19a6 0x1c1c083850716 0x17bc2368cd48b33) (w 0x29b430585a1034e 0x23143988c011a6a 0x15ac3a087470e22 0x154437f846d8bb6)) (q (w 0xdc41ba801507a2 0x1bdc2a280711316 0x10642e785d3109e 0xc9c192831b0db2) (w 0x166436b80070652 0x11441ca860a8b43 0x1b6437b85450ad6 0x16842e785d3109e)))) (q (q (q (w 0xdd403783e88d3f 0x185c60b406f86de 0xc940378553109e 0xe2c1098b4d064e) (w 0x1b5c0038381070a 0x213a037c5a10b32 0x14dc2a986d908da 0x1c41b8837507a2)) (q (w 0x2b5c24086f7002a 0xc9418d841f00de 0x166436b8329064e 0x56003869f0b42) (w 0x1544037c07106e9 0xc9c19280150dfe 0x562cc86d7000e 0xe2c109842f1699))) (q (q (w 0x1b7c0038381070a 0x154c0374015802a 0x166436b80150e76 0xe141c58327064a) (w 0x1ba00ac0070702 0x1c2a98327064a 0x11b653d86de80df 0x1bc42783ff00ea)) (q (w 0x2d3419483250daa 0xe041c2838b0426 0x1be00a870d000e 0x54386842f08d9) (w 0xe041948213169a 0x1c1c58325070a 0x1bfc2a6853087ff 0x11b619581bf038e))))) (q (q (q (q (w 0x136c66a83911a65 0x1c7c3988513033e 0x1a8c353871115b6 0x8ea1c8c56b0636) (w 0x9bc522819f034a 0xc6c36a8c69055a 0x136437f86d708da 0xcac003832700de)) (q (w 0x17bc2f883910a63 0x1b642b585af0b56 0x1cec26c86ff0dae 0xe141c5806f07fe) (w 0xcac00383270702 0x1a3414182b08723 0x67c0d28c690c9e 0x160c29185150686))) (q (q (w 0x25f4355897b0e26 0x28cc3ae87510eae 0x136437f83910a0e 0xc9c18d86d508da) (w 0x1b642b5806f0dae 0x2d3419583ff0e76 0xe2c1c083850426 0x2f2c3004391800e)) (q (w 0x5438682b90592 0x1c1c5806f0c06 0x1a8c2f886ac8593 0x16040cf85311292) (w 0x1b5452f8a450b06 0x119c1f6856b0636 0x1b7c03786d708b2 0xe4419484510832)))) (q (q (q (w 0x1b642838213169a 0xc941c083850716 0x9ec37f826f000e 0xcac2e584d908da) (w 0xb2403786d7064e 0x106436f845d19a6 0xe041c283250652 0xe4422880070716)) (q (w 0x10bc20c86de8593 0xe4422882c9109e 0x84c5a68329064a 0x1c1c083850716) (w 0x1bdc53d8a908593 0x84c19483250592 0x1c1c083850716 0x1b7a164c0150e1a))) (q (q (w 0x17442eb884f085e 0xe141098b4d0592 0x1c34003838b0702 0x2e1437f4015802a) (w 0x1b5c00a85370a82 0x1c193832b00de 0x1be1178a5a802b 0x34ba164c54f1469)) (q (w 0x18dc08f431b8b9e 0x350444b868c864b 0x28cc47585a48657 0x37420f43858ad6) (w 0xffe06f8bf28723 0x8f628387610479 0x4c22cc0090029 0x12e4236c3e1184e)))))) (q (q (q (q (q (w 0x18e427f87d10a06 0x182c4d989a08a63 0x15341a58b8e8b33 0x16964628d528b43) (w 0x258c4628a191745 0x18060b98a3c8be3 0x2c3a2d2c9630b49 0xa8a30bc3df07ca)) (q (w 0x18362ea85c30c1a 0x16d402284d7079d 0x11dc007859518c2 0x2eb46b9836706be) (w 0x8cc50286190cea 0x2fa4018820505b6 0x37dc3068a3f023a 0xae42e78cf10d22))) (q (q (w 0x8ce27b863e823b 0x33b41ff85c91236 0xd7e6fb811d0572 0x173c5f8823314c1) (w 0xa646fb811d0572 0xd7c1178bf906be 0x4742a987da823b 0x4764188869128e)) (q (w 0x8be0e385071489 0x137208ec11d1159 0x25466742338062 0x13e214cc4df030e) (w 0x1e2c0e383d71906 0x4392829902f6 0x77c0f180bb0072 0x258c3408731052e)))) (q (q (q (w 0x1ad435b86b91182 0x241d689a10d66 0x18fc24684890f56 0x5c26f885504de) (w 0x2884525853702be 0x8cc20f810b07ee 0x66c06e80230062 0xa3440c81bb0b9e)) (q (w 0x566137815883c7 0xfa20ddc28d0375 0xde41a58b11073a 0x137c2ef83751ae2) (w 0x107c1fa83f70006 0x224a14bc0dd0b9e 0x206414b8c331c12 0x8c01882330b9e))) (q (q (w 0x6ea0f1c1e30376 0x221c23f81bb8466 0x3454280429783c6 0x374011810b0252) (w 0x120458784c50b6a 0x5f40dd847d08e2 0x1a5446087550f96 0x66c13e82971396)) (q (w 0x8ca0ddc1e3110e 0x78e06e80231542 0x42a0ddc1bb1159 0x5f42da80dd0046) (w 0x6ec64e88ac852f 0xa662d78a6c8377 0x1c544fa8759051e 0xd7e2b58c010e2e))))) (q (q (q (q (w 0x2f4226ec75d0c15 0xe741bc459587ea 0x21a40dd811c8c1b 0x224c5608c8a823b) (w 0x2e449841bb915e 0x122c23c80088d3f 0xd561aa8a508d5f 0x22ba36ac03118c1)) (q (w 0x107c22885d30cae 0x1a7c4a346578836 0x195c2ed874b13ea 0x2b0444983f50336) (w 0x195e434811d0daa 0x182a34fc3f7083d 0x12045fc46d58ae6 0x1c4446281ba8db3))) (q (q (w 0x5440cd814f0d6a 0x1c543ae81ba829f 0x20c44e5869b13ea 0x221c0a78297056a) (w 0x21e40a8819b0862 0x53e08e88690cae 0x20646e0826f0e65 0x17602e86f88377)) (q (w 0x6ea36fc431110d 0x1b7a0a7c11d029e 0x60403741bb8902 0x10c444384810db2) (w 0x21a432b887901b2 0xa4040406f823a 0x22c051809f044e 0x11f42388b0f0c2e)))) (q (q (q (w 0x185c11985b48c2f 0x1f2c443806d0c2f 0x5b40b181710f16 0x57c434806f0f56) (w 0x1ac30b406f829e 0x5c43c587cb110e 0x57c3d5816d02c6 0x1f2c0b3878a8c2f)) (q (w 0x7b415a85b5063e 0x42c44381f103ca 0x185c06c815f0862 0x4fc51b814483cb) (w 0xa40da81b3027f 0x3640af815103ca 0xa630b81bb0c2e 0x59c44382970f95))) (q (q (w 0x7bc035878b02e6 0x21a40a7806f0052 0xa632b8879023a 0xa52037c16d0631) (w 0x1c544fa87590532 0x4762b58c010e2e 0x17bc2338cd514bd 0x15ac536860b1a6a)) (q (w 0x30820a7c5390a0e 0xe420d9c1fd0092 0x11e420e41bb8672 0x65e06c819683cb) (w 0x10720f6c48109f9 0x7be2eb83f901a6 0x7c642d8bcb10d1 0xa564db8bcb1109)))))))) (q (q (q (q (q (q (w 0xa544438cf1115d 0x13dc2b041f183e2 0x224214bcc09083e 0xc7e13e826f0286) (w 0x42c20e8025158d 0x604240819717d6 0x318c18f88168723 0x137c20081f105ee)) (q (w 0x297444d41f199e2 0x13dc1b5810a863f 0x106a1b5c41d14f6 0x2c5c5f58be909ee) (w 0x17241fc8329140a 0x274414b436b86d6 0x37dc510836b03c6 0x7c4417894318c6))) (q (q (w 0x78e67887fb0802 0x31d20f8c0b90d85 0xe1c24b429782ce 0xd24004436b86fe) (w 0xf743ba4561966e 0xdfc1e085a08c2f 0x35222d0c76d04b6 0x195e21f83bf073a)) (q (w 0x1144232892f0839 0x2f441546c38802 0x5f431d847f1aea 0x1b664e48a40817b) (w 0x153441281dd104d 0x14044c3849b1062 0x14dc03a880102fa 0x79c41788290bce)))) (q (q (q (w 0xe1236fc0f11042 0x20943ba895104e2 0x17b41e883e70a9a 0x179c29b80751002) (w 0x20840f3882f1052 0x367a1c2c6df01e2 0x15ac52a82eb04de 0x20c45e588250b6e)) (q (w 0x20bc36f83d1070a 0x20a403a81e71002 0x3c441085e70a6e 0xe14525881e870b) (w 0x34cc4d1872c870b 0x2f14418898707a2 0x1b7e412856b0a8e 0x241413780bd105e))) (q (q (w 0x1b7a05ec5d9070a 0xe142ec890504de 0xf941ef8d48870b 0x1bfe48b882e8dbf) (w 0x26aa392c1030fa1 0x15fc0e3854119ae 0xe0c2428c3c8edb 0x9bc5e2882e8fbb)) (q (w 0x178441888010c76 0x1f864128c3513ce 0x1dd23f4c88d1275 0xde418a83e702da) (w 0x1d4c3ca802f05ee 0x298c3d9817d1446 0x27043ca47ed80ca 0xbd418a815f02c6))))) (q (q (q (q (w 0x1fb441080f10f66 0xb40c2810a862b 0x98413982010eea 0x236c18a47ed80ca) (w 0x181c3ae87510d7a 0x24143f685ed0ad6 0x20942ec87e91002 0x1cd218ac7e11276)) (q (w 0x9bc6ef8a0315a2 0x2ef42f3857d120a 0x176418a88310c72 0x24ec2dc85b7104a) (w 0x19c4af43158fc2 0x12fc2618bcf1a92 0x297c2be862b0972 0x141c001856b04de))) (q (q (w 0x24a3f0c8270a7a 0x71c3f0425f84be 0x30d42f385b7120a 0x209c41285d90c72) (w 0x2ff426d47e1862a 0xce083803289b7 0xbdc3f4c95109b5 0x209c41285d9120a)) (q (w 0x1f8441885ed062a 0x14e440e8aea8fe3 0x66c53247f3904a 0x200403287ed03fa) (w 0x207454a81bf0fe6 0x1fc44a8856b0a72 0x209c41287e11062 0x24ec70e4315862a)))) (q (q (q (w 0xb1a18ac315105e 0x42401947e199d2 0xe8c1d5839f0a06 0xce30a86110536) (w 0xbdc3cb87e9104d 0x16fc2f585f71062 0x2bb43928d490066 0x241415d88250fc2)) (q (w 0x24ec417863b0dfe 0x40c24c40338bb2 0x11fc6a882c70213 0x20bc31d86ff0066) (w 0x3543ee8d448067 0x27ec037429b800a 0x22e446e8a328757 0x1662392c5ed0b7f))) (q (q (w 0xe143d947e182be 0x166441881630c72 0x20942b5826f03f2 0xc33581f98f2a) (w 0x154c400806708a2 0xcc18a854d104e 0xa6c0848a988cd7 0x177c0fc83850302)) (q (w 0x153440088270cd6 0xcc18a84510aa6 0x1e5423587e083f3 0x177c511429b8302) (w 0x126c23584ff0f2a 0x25444be81dd1466 0xa6c29888310bda 0x2004413881f0ad6)))))) (q (q (q (q (q (w 0x14dc2a9854d19d2 0x7e44128033062a 0x15ac14d85308067 0x20bc40f890503bb) (w 0x176448489010bce 0x31b20fcc639104a 0x15ac18ac9e90b5e 0x20bc64482c68cd7)) (q (w 0xf8428181070cd6 0x20c431c882505ea 0x77440f47e982ce 0x1fa45e38a4b105e) (w 0x7764188639104a 0x1fa60c286df0a05 0x20a46268075103d 0x1d40ee880080eb))) (q (q (w 0x7e429b87e90eea 0x1d641088310c72 0x7760b182f50cd5 0x12144178795104a) (w 0x1ecc6a480751aa2 0x131c25c84bf0986 0x153441340759062 0x114424d86d883f3)) (q (w 0x11fc163466b80ea 0x19ae211866b105e 0x17b426085bf0f65 0x114424d8075104a) (w 0x208425e8d51105e 0x20d452045bf8cd6 0x1d424d88250bda 0x1b662c28d888cd7)))) (q (q (q (w 0x378c4df85f91a91 0x201408385030fa2 0x20bc31d86ff0b7e 0x158a3f6c66b1276) (w 0x247456982550be6 0x161c2c288db0e22 0xa5c54786b30d6a 0x1ecc1c7877502ce)) (q (w 0x12f42608d490fd2 0x151c3f682c715da 0x1bfc48282f704de 0x16fc335882f0c76) (w 0x20a440d849b00ea 0x1bfa03ac8250bb2 0x1d427f86030206 0x15ac23583aa8b7f))) (q (q (w 0x1e5413985bf105e 0x13fc0c281810eea 0x16fe40f8075104a 0x1e54335c2730755) (w 0x15ac0c281810eea 0x15345cb47e9904a 0x18ac31787ed8782 0x4c453e88310bd6)) (q (w 0x14dc412856b04e6 0x14042f3877507a2 0x16fc03a84510fd2 0x11443f4850107ce) (w 0x1fa641780750b7e 0x17ac41883c10c55 0x11d453e81311a92 0x14044c283d1073a))))) (q (q (w 0x151c14d826f05ea 0xe143d987e9120a 0x1d42ec882f0ad6 0x16fc2288825103e) (w 0xb1c08486fe8263 0x16fc09886031aa2 0x11fc60d88048213 0x1ecc17a8d9e8263)) (q (w 0x13fc27d817d07a2 0x16640b187b28537 0x114424080bd0f2a 0x4c4417856b0536) (w 0x1764482854704de 0x292c0848075104a 0x758212 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,163),(4,119860593524869),(5,67),(6,14647097636781151133702),(7,119860593524871),(8,9408979014756534509774),(9,119860593524883),(10,9798992004),(19,8117414157133615939717),(20,139649050722388),(25,1121520014354063412),(33,127557309071495),(46,1143994578895929470),(47,1139547061610004600),(55,175925081907217),(58,1153058408905474100),(59,8523259945),(62,56825896815999337094086789),(63,4685896367175616430100),(66,25703735349),(75,673467491848248150193405566990),(85,73676138250270),(87,7342691439533838475398),(90,12081062043),(91,3355697181),(97,1400678864720101417),(100,1008892638194090080),(103,1139511872942481555),(114,139102516584605),(116,1657384043480211504),(126,1153045213960839328),(134,1013431975707672733),(139,77075699505508196780597405),(141,9224371956933029240979),(142,4612149944717901332500),(143,1153060607929073883),(144,206716307038309),(145,1121530463137497257),(146,9408852910117267865652),(148,9482761497894420971616),(149,4464580491329805754397),(153,69824693051421),(154,101165808287765),(155,197370860421158),(158,9408979025203170083004),(159,623988277361513036796581281932),(160,9408879922918536241297),(161,3726521555206640369705),(164,703178657696796497518950326292),(167,7707625165531022586390526279647270),(168,139102516093015),(170,1013430876330262687),(172,1333122117302272036),(173,572013784034836511),(178,122060489285767),(180,1121517267924459677),(183,106389051217826614903808017),(187,515036255277603405470345863208),(196,6287809437951726278513988089298948),(197,170982581944430),(198,8744747586221180690580),(199,9335178538108174434461),(200,4685941425714630213670),(201,886463599641382996314285588558),(202,1711436585126076507),(203,123709353918621),(204,563017031013408809),(206,572025876313972756),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(217,8560325179281939660936),(219,9445872510600199495884),(220,94569275629700),(221,134154714497157),(222,98967590576260),(225,3578947602616963858461),(228,81921737293877),(234,85771571437601),(235,95668787273862),(236,126455515504774),(238,68726254985245),(241,9187577550725788926076),(242,9002997513400737833108),(243,16979255381),(244,572010485298626591),(245,29058547750),(246,8302034749398522790045),(247,120960574726291),(248,1387190605624811561),(250,30528955852337957577236509),(252,1121524412400320564),(257,1769972931565568044),(259,9445746397715938058400),(260,1445715960773869616),(261,10920940921525658525704),(262,1720583986340683901),(264,66527433310261),(265,118207298977924),(266,32946955232168386186657838),(267,102266259734690),(273,10773389486384832880644),(274,15975366782983526973452),(278,9445872477612233072813),(279,32644834516288609481728036),(281,120960574595205),(285,6287809451552621441090624690470916),(286,108210667240147478122979360),(288,1044962121103302792),(290,170427658133519),(292,120960574922900),(294,128452426897000134244352014),(295,126455716831366),(296,1711436586065551445),(298,520010609877134895316269239687404719472671),(300,1121523314164293729),(301,9371990951566763475142),(303,1076473571243581574),(305,51509735027119074476479515990885048324),(308,572013784303591477),(315,1319612968828518444),(319,762603104460553606615871422470),(320,31435797858557162812678176),(325,15436030057),(329,1116971880478416927),(330,9408961008051854213216),(331,1441185968370737169),(332,208915598712883),(334,227057674674207),(335,846777897163456660),(340,2924865),(341,1148555357825917087),(347,85770027999260),(352,1860040527677186086),(353,15385134030717125541914),(355,1139528367697461300),(356,136904701550761),(357,197370861019174),(358,140754200461493),(359,9445881521098660233422),(360,9445746393866841620625),(361,1148557009912037548),(362,114855811842966642972205093),(363,1139514621251829917),(367,13134545706772720951337),(369,138551150149807),(370,138551150149788),(372,623989487504961895271482228884),(375,1783483730783207455),(376,140204712927445),(380,1711436585126035507),(381,139649251532840),(384,1035926878462746676),(387,1148522919883980959),(388,98966717890612),(391,1878056573507805204),(394,68726725001248),(397,623997043697225916068012851396),(398,1010270297069634516180458315824),(399,9298280543609596903526),(401,588028202835370778104799794103038349844486),(402,1148557008301703387),(403,896305396087570564),(404,950348591616016516),(405,122115601665565293843791916),(409,1459212464192790532),(414,64080743172415903786737800),(418,1468220762757849094),(419,1468229558850871302),(426,1040455223410835663),(427,983032594112199574789814927438),(428,8560329705974398263431),(429,1035945575865442438),(431,563006585048571940),(432,75264635322571110884180116),(437,1135030266232430748),(441,8302025738897511932049),(446,15053020595190753755202),(448,923326993851793540),(452,13208422760010325221414),(453,986377388634980484),(454,140204713124009),(456,73752776990693435527897236),(458,25569468520),(460,9408979024647776305248),(466,1612420065151197225),(467,1148557009912176828),(469,4612172457767900258321),(471,1468229559052197894),(472,1657381843852976176),(476,9335047913926496157736),(484,25502392427),(485,175928370511901),(501,1148538315798208669),(505,2150158273189152981948456065581074),(511,959370087072440498),(520,1153061707440578720),(525,120960574849172),(528,1130537661654278292),(546,120960709206197),(548,67405731997284298554245260),(549,27649843304),(550,1098999269652856979),(556,981897982155833478),(561,17614238568165740544017971682778382365),(564,1148554809278136489),(566,123709689569486),(585,8265136760400524206236),(586,1135030266232471708),(588,1153045214095073440),(596,106389051208812818512216095),(598,139102516387987),(600,3023169),(619,1144037465621446814),(620,9187519004479382159494),(621,38387896273771052065603625),(622,237502901092444),(636,1657385142991847465),(644,9150413810862975590520),(645,1884387),(648,4161183776),(651,122060220833990),(659,1139531666433941652),(660,1121523314164293758),(661,1720444884831887391),(662,8043708269819177902121),(664,1148554809278431392),(683,20771337609745775615891122542405337132),(686,227056332455986),(688,981902929958592674),(689,17614319690372888063741565640026431525),(690,1148557008301646014),(691,11807312357147015454757),(700,202326851526763),(701,572003885477396509),(709,13503584176538181550126),(714,1121514519011033236),(715,131407076245678),(716,563009333223563296),(717,14094753694022032531518),(720,76775977069039782261850310),(722,1878069770264682532),(730,139648648118398),(756,139104932864169),(760,15385147562958699012137),(765,139102516822173),(767,1148548761762881695),(768,175928370339857),(770,9445881522747256512685),(774,1044956623343747208),(779,941366133653930000),(781,1148536116574019782),(783,134705074331846),(790,1153061709319626942),(802,1751936540138848260),(803,1121531005711491109),(804,1751958533056086060),(805,1787965337157812228),(806,14020088513049064480837),(807,1823994134176776196),(808,24764162152),(809,3514711),(810,1878069770264682516),(811,1004424226965717044),(812,66498779238544706290983045),(813,1445714860993806384),(814,9335169515514951745656),(816,3350793),(817,9998612718994336612418),(818,3481873),(819,1711460225901371432),(820,614087777406189935886229307409),(821,563009333223464977),(822,3514653),(823,3547421),(824,1139534415614607388),(826,73751743860435318383739014),(827,3547423),(829,3252517),(832,3449129),(833,68726255165481),(834,3547433),(835,37782843027617681242398752),(836,14499618272979467206722),(837,1783483730447679532),(838,1819512527466643500),(839,1842030525603495980),(840,16711590057),(841,14942340130748496445506),(843,9371909852130196578344),(844,4686036011753105244222),(847,1098998719897436308),(848,4686036001307274756144),(850,3137847),(853,3547447),(854,1878068121400131634),(855,995412629462950021),(856,25569517621),(862,3547457),(863,3252569),(864,1747442840008957956),(865,73752334255292427660927028),(866,3318085),(868,3318087),(869,3318105),(870,25994783133581884581265412),(871,3318111),(872,959367887847751827),(873,14610298737421724516418),(874,208915598639149),(875,756685010740740136),(876,21104030009140724628202379155176013868),(879,8302016732799110881332),(880,139102516822221),(881,196266382622740),(882,139102651064525),(883,123709488251087),(884,633902378470203566485497168028),(885,3383639),(886,1044962122311188648),(887,1441221702968410143),(888,4686036011203483729982),(889,20669964308),(891,1134987379439861884),(892,1143994578694602878),(894,21542453301),(899,3514721),(900,1008886589873487968),(902,810728206269186100),(904,3416421),(905,3449189),(906,3481957),(908,33249260523574189116170278),(910,3449191),(911,3481959),(913,20804255763),(914,4686036000207293612063),(915,13577290084191100542993),(919,222122824515616),(920,3481969),(921,66527433195552),(923,13577299093589848334373),(924,29140279615517),(925,1117012568181407864),(926,4686017987454964072479),(929,572017632325476383),(930,1153045214430683343),(934,9335065928322052685958),(935,1445724206037114900),(937,101166412464276),(938,20804157471),(943,66498779238544706425299091),(944,13208337187768711503919),(948,1720545490481561662),(950,1612459099424612393),(951,828750302298750992),(952,572025877991694367),(955,8302034753246813479069),(956,1148541615004549255),(962,25300549680),(967,1044962122310926471),(968,136904701550776),(971,1121523315976626344),(972,9445872513900345000140),(978,74772227088453),(982,21475631135),(983,8859074590),(986,21475344425),(987,85838345315523856779345932),(994,1441205211233591313),(998,8458527442285725221245236665458724),(1000,1153045214430617760),(1002,77380587606836833867243668),(1003,34088216297504),(1004,1153060607593455764),(1005,136904768659637),(1006,557134981030346132099586736261),(1007,175930383532063),(1008,725148266731896873),(1009,237503035449436),(1011,25233924137),(1013,463926290513526825),(1014,1121527714492850367),(1015,9445881507354093740192),(1018,25301082165),(1020,1148541614467727558),(1022,1616862093402497118),(1026,1153060607929000084),(1038,197370861035621),(1052,572025878931496991),(1054,1040432681073320071),(1055,207266465562686),(1056,114362498449541),(1058,66527433236500),(1059,69827109388341),(1060,66527433310240),(1061,572023680109117471),(1063,1116972980930379896),(1065,959359089606967336),(1067,9445881522747390509214),(1073,1819512526996881452),(1081,202318260559913),(1088,123705862897680),(1104,88517128732700),(1106,1071984270166507655),(1108,1153060607123234964),(1113,21475090461),(1114,123159665344633),(1115,1720444885033271358),(1117,1441221706256875551),(1118,1013406683718885509),(1119,3023205),(1120,3383607),(1121,1013431972687224913),(1122,3416445),(1123,77682671222023288881840157),(1125,1153061708313116883),(1126,544759509646406076895413289100),(1127,1720545490481430590),(1128,5172588922933209345002986626514996),(1129,9335047913926496256052),(1130,20804255797),(1131,1148557009912430812),(1132,13208337187768913027151),(1133,3383679),(1134,3137917),(1135,4686035996358398689309),(1136,4686035992510107738141),(1137,116557091602462),(1138,1098995421160833157),(1139,117112082702469),(1140,138003004956805),(1142,37783433363966486458892368),(1143,71334740735372763992096820),(1144,134702322122872),(1145,13208364209916567396422),(1146,25703686248),(1147,1841981044291584004),(1148,7674732831760427630725),(1149,227796987340456418969676578828),(1150,20804182054),(1152,140754200363221),(1153,9482761497894420971572),(1154,101712879058984),(1155,9408979012007419617453),(1156,140204713124072),(1157,73752739705359132359704672),(1158,4612172453919945277469),(1159,170977615298580),(1160,17181909161),(1161,14647178701573504253956),(1162,98966717513780),(1164,11275468849),(1165,120960574963893),(1166,210015244730462),(1167,69825296908320),(1168,9408979022453115945148),(1169,122406174444905658178387972),(1170,2629943),(1171,3121463),(1172,2287634982310930284564),(1173,833251701023899676),(1174,621503028255454755554388623508),(1175,81919253839900),(1177,959359089606295592),(1178,756686656652083240),(1179,1724939137671037008),(1180,4058752127207566000169),(1181,136905640345652),(1182,136905573728425),(1183,1116974629257904180),(1184,139104663568468),(1186,139104663273524),(1187,1143996227424780340),(1188,262470492037476332793191841836),(1189,9150296695275316969501),(1190,1333121018595975206),(1191,9002970478057333629075),(1192,1035926878865449012),(1193,1121517267924459668),(1194,20804182047),(1195,1153060607123431581),(1196,963872030854643752),(1197,1076480171736342663),(1198,756693250768879644),(1199,127557107761288),(1200,262463237744544753136515039236),(1201,3416373),(1202,1148557009174143191),(1203,210560637861920),(1204,238718271262851104),(1205,3726679181193598279709),(1206,88521222914078),(1208,3449209),(1209,544992733677486097),(1210,21542936680),(1211,544992733677617184),(1213,3383655),(1215,1144051206965936168),(1216,1008875042450612265),(1217,27918753854),(1219,1153061707440586911),(1220,1008908029410410536),(1221,120960574849181),(1222,1612345848116297775),(1223,9445872513899069612189),(1224,34088417542176),(1225,13208765030283403345958),(1226,208915598712924),(1227,1711437685778554909),(1228,117111746961556),(1229,1153061709319880926),(1230,544992732737953821),(1232,21475172384),(1234,572025878662783014),(1235,572025878327214118),(1236,1121512867863625780),(1237,170432825540646),(1238,1121489226619396244),(1239,2150128559605231334346751075393563),(1240,1044962120431427623),(1241,3121473),(1242,17181909173),(1243,140204713124024),(1244,13208413748962578186278),(1245,454892702778335270),(1246,66527433056285),(1247,1153060607123661005),(1249,31434358922440823179313160),(1250,38387453524886736060530736),(1251,1139514621721690274),(1253,20669964324),(1254,114861087508179586827198500),(1255,1139531116677685405),(1256,9002961468658854166676),(1257,108210298332288151586324518),(1258,1143983582973698089),(1259,1711437685778645084),(1260,170432825565222),(1262,563017030140674077),(1263,279252317310844960),(1264,279252317310812180),(1265,990909030104211589),(1266,175926021529632),(1267,136905574113449),(1268,563017030878871584),(1269,1333122667058085896),(1270,208915598884909),(1271,229256563826780),(1272,1008898681346891816),(1273,1860055372158091323),(1274,3547445),(1275,1148555359906676799),(1276,114861087508179586827198532),(1277,176480005750876),(1278,1157562001888608356),(1279,169331569106985),(1280,3136225744847934586909),(1281,13577366648683569217577),(1282,9002839869819446468756),(1283,1860056471401119782),(1285,3481897),(1286,1148548761561579679),(1287,20804059167),(1288,1153061709319880894),(1289,1098995421160833117),(1290,69827377725472),(1291,11363649242107862032389),(1293,1927609366165757972),(1294,169333045501972),(1295,936835043887792261),(1296,136904768659640),(1297,101165808459909),(1298,8301958157414907936913),(1299,139102651064477),(1300,1134986279256465449),(1301,1135044007711178792),(1302,140754200363177),(1303,170427859386399),(1304,3137895),(1305,1711436586065633372),(1306,136904768659625),(1308,136900540366996),(1309,175926021455889),(1311,16712007861),(1313,1720444885033295959),(1314,267426484283635801780595769380),(1315,34088081997856),(1316,1098996520874180756),(1317,140754200207544),(1318,29059457086),(1319,196271215050844),(1321,123709756727494),(1322,9445881521098324426911),(1323,77380661366798129219485894),(1324,69827377799209),(1326,136905574113464),(1327,33249445004553216239992870),(1328,9002839869819446362245),(1329,1720444885033213983),(1332,1153060607928934560),(1333,9445746396066401747101),(1334,208915598884965),(1336,9372081014208897974367),(1338,1139511872942538909),(1339,12819169447),(1340,1044962122310688903),(1341,117112082825397),(1342,37783433354957087375491120),(1343,1022418282630906004),(1344,118211795779765),(1345,77380587633871626576822432),(1346,1067447680156934276),(1347,981899629007347752),(1348,1135011021691650204),(1349,1711436585125978141),(1350,1445725306757038142),(1351,4685968442362444513312),(1352,9335034403677772824780),(1353,1873531532598312977),(1354,13208364209916567396390),(1355,1044962121102721159),(1356,14362591365),(1357,1715941285204647998),(1358,4685936913315822567455),(1359,13577375661930608123952),(1361,66497856797758229383905413),(1362,139104932913336),(1363,208915733127260),(1364,8781650092015765151889),(1365,1612358492500041769),(1366,1153045214429700129),(1367,9002970490149545255045),(1368,4612140932571448344608),(1369,4686035992507624718367),(1370,1720444885033402430),(1372,1098999270056042692),(1373,9150287688079015387221),(1374,990909025943101573),(1375,98964167532596),(1376,139646433435753),(1377,138546787590249),(1378,116556353577044),(1380,8117526758669507674244),(1381,4161183764),(1382,3557023764),(1383,8781690632659889864870),(1385,210015244501051),(1386,4612240021110173220910),(1388,1148557009912316094),(1390,626465669999504546960073957460),(1391,1153061709319749822),(1392,1612358492500041798),(1393,1720444883154198590),(1394,15053020599039849799746),(1395,1139547610023395497),(1396,13577299091390624178253),(1398,1153060607929049303),(1399,37783433336941040001228877),(1400,16643858473),(1401,9445881522746920779935),(1402,15906611372),(1403,77078171589914098054824056),(1404,1148536116573946015),(1405,13208337187768711561257),(1406,13208337187768912887849),(1407,1720444884026662943),(1408,980563370873363782899528482848),(1409,140202162667727),(1410,572017632325533727),(1411,68725651120160),(1412,886440029462144621684600930405),(1413,1720545490481061935),(1414,170427658084359),(1416,1144034166146474110),(1417,65893984233300869403254917),(1418,1148557009039925461),(1419,959367887847833764),(1420,13134644787616139747396),(1421,9445872506202152755387),(1422,25503432811),(1423,208915733127269),(1424,126035128849273411945013284),(1425,208915598762076),(1426,208915598639163),(1427,1117010915759259768),(1428,127008492937429),(1429,1603340298196131876),(1430,1139542110049312935),(1431,940942028867007175288410570820),(1432,114861087508177387602452557),(1433,13134568226422474448964),(1434,134702322122836),(1436,96717976684280812919078944),(1437,108312969494662),(1438,119860593524836),(1439,1819512526929788972),(1440,77078319285482020820205758),(1441,98965240840208),(1442,1720444884026376251),(1443,623995532539951397781544075412),(1444,633901773896676362166604251298),(1445,107598235323386771133505541),(1446,981902380337037398),(1447,1148548762098712766),(1448,25300549670),(1449,29058646048),(1450,1044951675071275144),(1451,3800484181232660586504),(1452,1445725307562344510),(1453,4612154448320549060676),(1454,309521886043808464729033900100),(1455,29058572326),(1456,1612345298226110505),(1457,1044962121573073032),(1458,2941239),(1459,10957834409676634619940),(1460,8228216247351033626654),(1461,238051180060713),(1462,262474421489161483201370275844),(1464,66527365947421),(1465,207266465505321),(1466,118211795656837),(1467,127557107327109),(1469,1400676115739484201),(1470,118211594543263),(1471,1044949476047986823),(1472,1044951675071168644),(1473,27717001310),(1475,8560298179126598172808),(1476,38388007008278688777617437),(1477,1044957722989609096),(1478,127557309087877),(1479,1044951675742814406),(1480,572010484828864543),(1481,463904849701183520),(1482,463897152649953311),(1484,9445881522747927675086),(1485,114362498449543),(1486,26390829465631),(1487,112713230590085),(1488,572013784303214623),(1490,7822356348138817650820),(1491,139102919499972),(1492,4685968442361035096095),(1493,14610321265866765189166),(1494,117111747141780),(1495,139654017458350),(1496,14646949005897947717636),(1498,170431214927919),(1499,170431214927879),(1500,13208337187768711651407),(1501,140202431144134),(1502,9408961004756541432034),(1503,959381083127947397),(1504,1153045213557817503),(1505,8191322731717166416004),(1506,69827377799216),(1507,139104932864184),(1509,1148554810553540792),(1510,1148557008704381135),(1512,1121513419298078868),(1513,101167217770629),(1514,92369648123944),(1515,940872212810579066202964213789),(1516,14021128846213060010052),(1517,92367097765928),(1518,828761847977091205),(1519,13577290084191100600337),(1520,950348591616041092),(1521,1720444883556876350),(1522,1720444883556900895),(1523,7637744759774295195784),(1524,108313439436965),(1525,101165808386183),(1526,959375034069352613),(1527,7859141737249454227588),(1528,73751264213560905136504964),(1530,756691059061342248),(1531,9187550532977523703905),(1533,1098999269787607236),(1535,57128128270896396512624776),(1536,1603340847884836900),(1538,1153045214430232721),(1539,257522057164172478927826354196),(1540,1098999269653364869),(1541,1139533859148005463),(1542,5152306513329557611513798836142216),(1543,1121517267790217349),(1544,140752589545631),(1545,1148544913002610895),(1546,139102516387973),(1548,572010482211487775),(1552,70126183868677649702387846),(1553,46732801204253),(1554,120960574529669),(1555,123709689569415),(1556,25233924199),(1557,1013431976714305681),(1558,1013431976714281105),(1560,9335088447423123341340),(1561,140754200461543),(1562,1148554810553598177),(1563,1387155418031472669),(1564,15385147558008279416877),(1565,1148545463832297679),(1567,9445881514501254799550),(1568,9408965503957450866831),(1569,12819210398),(1570,1013430876867518624),(1571,117110136447136),(1572,127557309087913),(1573,77078356174435229577347228),(1574,140754200207529),(1575,136904701288617),(1576,27918278760),(1577,7859141737249454235781),(1578,544992733677477917),(1579,1044962121572974728),(1580,9408843898519966613556),(1581,1139528365549494324),(1582,1121513419297685637),(1584,139652406214782),(1585,16712106153),(1588,20804059155),(1589,1098995421161300116),(1590,4161159200),(1591,6509969439),(1592,6509994015),(1593,122060220809351),(1595,1121523315238346888),(1596,311994441502579288907440308268),(1597,15906414764),(1598,175928370397215),(1599,136903493353641),(1600,122060220833927),(1602,14315123789751604518916),(1603,21475876912),(1606,1153045214564941981),(1607,4612172463818771496996),(1608,1148557009912447198),(1609,20804788274),(1610,16711999669),(1611,140754200354951),(1612,9150598491985956544632),(1613,20804788277),(1614,16711852201),(1615,169334790332466),(1616,9335061429123894853728),(1617,1022637306046628744474680197158),(1618,1153061706366836926),(1619,9408979025202230313134),(1620,1400686560898859058),(1621,8523259952),(1622,1139527816062607517),(1623,127008694296791),(1624,7822356348138817724551),(1625,3763487110841554223108),(1626,2576128491667288936085707345477676),(1628,138549136490620),(1630,1013431426018943123),(1632,210015244632123),(1633,8523620383),(1634,262463237744553761983627837444),(1635,16980582569),(1637,25703202848),(1638,4685936921015491215398),(1640,14093884489946423287870),(1641,1008926177124515936),(1642,33551491928950896100589612),(1645,995408230879887496),(1646,9002970490153370960005),(1647,8560118009301034123397),(1648,1044962121035686024),(1649,103915929854108),(1650,119687567288493311217205314),(1651,20871110685),(1652,14765695109),(1655,563006585048571945),(1656,1139547610023633080),(1657,101165808377992),(1658,1396172513494868009),(1659,1720444885033345086),(1660,222108462866476),(1661,9408956494009484279928),(1662,9408956492908697215096),(1663,10921017483819036778504),(1664,1337625720956297257),(1665,127557309087889),(1666,14315105791298295660560),(1668,1135026966690889852),(1669,1139534415213011140),(1671,4686017987454964064285),(1672,1135030815786934396),(1673,1044949475913965713),(1674,1144038015041675390),(1675,139104932913377),(1676,1711436585126027349),(1677,1035947774888738918),(1678,21542936679),(1682,20871364649),(1683,208915733127276),(1684,29058646069),(1685,69827377815605),(1686,9150598493085333971064),(1689,1657384043480219689),(1690,208915598770235),(1691,1720444885033345118),(1692,4686036011203080994878),(1693,21475344429),(1694,262470492037476332793191866412),(1695,14647034586384019038212),(1696,1819524075560099884),(1697,28992020584),(1699,69827109388382),(1700,981897982156111924),(1701,981897982156013608),(1702,27917795366),(1703,77380661434346622716108958),(1704,9335065932723052249140),(1706,1013411082570801300),(1707,65894242622850078675615876),(1709,828755250907349137),(1710,9408979012007554154656),(1711,14315123785353289572356),(1712,68010268698575905854128144),(1713,9445881521098123239623),(1714,981897982155915292),(1715,1387164214124494893),(1716,77380587521267338415693864),(1718,1720444884831682607),(1719,123705863471134),(1720,8560325195776425787526),(1721,139104932913333),(1723,123707206213789),(1725,1013422629388877957),(1726,136350113235064),(1727,9150598490336890830968),(1728,9150598490336890331256),(1731,936862535101046920),(1732,2535563671855448907461402672087084),(1733,9445881522747390402718),(1734,4612140932571448213521),(1735,990909026882805908),(1736,572025878663102551),(1737,1139527814586032285),(1738,1400666216913584157),(1739,66499000473372251483439244),(1740,2150190453584585906418744278794244),(1741,13577299091390355341329),(1742,175928370511889),(1744,7637744768021773295752),(1745,127557309071505),(1748,32038969473756369778688004),(1751,1657384043480358929),(1753,1720444883556876319),(1754,463926290513469460),(1757,136349240860792),(1759,11275280489),(1761,123153423343712),(1762,810740300024455220),(1764,1044951670910386247),(1765,1076474674043977864),(1766,1071984270166843558),(1768,463926291117547561),(1769,572013784303312937),(1770,9445881522747927412910),(1772,69825901404201),(1774,77077249176143169047486504),(1777,9445872513900345000145),(1778,1153045214430625949),(1779,860291444757594268),(1780,169330495365149),(1781,69518990584005408399466544),(1784,1387137825644060713),(1785,69822545526804),(1786,123709958094993),(1787,140754200207541),(1788,9371954852392610824233),(1789,828748653032251528),(1790,8781695141208057848015),(1791,123152349585504),(1792,8264605268563613523988),(1793,27717001269),(1794,463926290513543209),(1795,56631627259945),(1797,20737679413),(1799,9187487447943291838560),(1800,69518990584005408399466537),(1801,572013783363788831),(1803,123709689569413),(1804,495452590638088233),(1805,572017632728621097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752835 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3205ec5cf1571 0x2b82084c0f301da 0x2aac4824131903a 0x20e43d9429b8bb2) (w 0x20bc08488210612 0x1d431c88310c76 0x1ba019c8250066 0x12c38643859232)) (q (w 0x16fe2e283f90dda 0x1bfe23b84791205 0x1dd438586bd1b39 0xddc1e883dd09d2) (w 0x114437f8d490696 0x5ac2df8c6b083a 0x1784510810505ea 0x208425285cf13ce))) (q (q (w 0x208c18487b30212 0x3174184c54d0066 0xcec3068ce88b7f 0x1bb45fb83c51a92) (w 0x4142df85c507ee 0x279c01988231442 0xc262a683090b9e 0x19c1ee8d87143d)) (q (w 0x16fe1ad8cda878b 0x57c0bd8a9d0f65 0x1836137806d0216 0x1dd41eb82f71389) (w 0x15fc25185390c1a 0x20c4019882304de 0x31fc400460d936e 0x3332306c82f0c1a)))) (q (q (q (w 0xe9431546ed85ee 0x310c35984d512f6 0x18b41758c4b062e 0x11dc3ca8d4902e2) (w 0x18d43ec88a90912 0x128c37643a58bee 0x9bc0e383a51062 0x208c2ec860d120a)) (q (w 0x209a1d2c82f0066 0x136a1d2c3a50612 0x15fc14d82f70596 0xa6e2ec8905038e) (w 0x31ec4bd899306e1 0x378c47786b3009e 0x5ac24783171386 0x310c3d98d491896))) (q (q (w 0x284426984c9099e 0x176470c857d1922 0x71c13785390a0e 0x18d42fb85cd0c06) (w 0x2bcc3d942cb9062 0x18d416582eb05ea 0xfc465442cb9062 0xc721f8c28518d2)) (q (w 0x28cc699833308a6 0x1c44462872b1666 0xd0c291871b12f6 0x8bc0d283f10c9e) (w 0x141c2b58a5f0b02 0x1b1429c81c704de 0xac457280c2863b 0x208418e85af0bde))))) (q (q (q (q (w 0x67c67c868f01e2 0x14e4005856b045e 0x176448281c704de 0xbb401988231052) (w 0xae417a87b305e6 0xe9c6c982e08187 0x3524102820f058e 0x18b46538af3099a)) (q (w 0x30c417863515b2 0x1c17582f50f66 0xae414d88310a36 0x9ec20a85ca8187) (w 0x230462582ad0c0a 0xc5c2be86b31422 0x5c42fb86351c32 0x9bc06c892f1062))) (q (q (w 0x146c28583a50536 0x20bc16381e71276 0x71c01988230846 0x30e06185d9120a) (w 0x3c45138c431895 0x1b946a4420f905e 0x83c56c862d0992 0x7e2107c82f0c6a)) (q (w 0x209410788210186 0x30e41789b71212 0x1d6417863500e9 0x7e2107c38d105d) (w 0x178440082c70596 0x30c412893b0c6a 0x1d4411882f0c3a 0x318c4004075841e)))) (q (q (q (w 0x20c449d89510e86 0x2e0c35940c380ea 0x3064137890483f3 0x24ec2ec80c314ba) (w 0x30e0b580751062 0x100441780f1058d 0x1a2a061c0c30f66 0xcc411420f86ae)) (q (w 0x1eca061c0c30537 0x64458284a3122a 0xbdc4a8826f0a82 0x209c0e380331046) (w 0xb1e40080751062 0x207c16380ff0611 0x71c0c842c78186 0x20920c8c54105ee))) (q (q (w 0x1e4441389511c36 0x1d44188801058e 0x318a03ac0c3103e 0x274a03ac0751276) (w 0x1b7a061c6ab0e3a 0xb1e27f8503096e 0x11d416884851a91 0x3002163c183058e)) (q (w 0xb2e2b78a9f0436 0x114422e8ce9103d 0x4243d984ab0e4a 0xa0c4b042d181e2) (w 0xc762e78c3285c3 0x18843b580c30ec9 0x57608c815c8187 0x172a199c54d0bcd)))))) (q (q (q (q (q (w 0x33a408443578166 0x97e1e6825e871b 0x207c08483f50375 0xf6c41184330c3e) (w 0x6ee1de8c5b0cae 0x354440f84331045 0x35220ddc1bb11a6 0x35221d2c3db195e)) (q (w 0xf361ce847107b6 0x2c0c41882d11049 0xfd4417839d1a92 0x3c44de87b285a3) (w 0x2afc20ac79507e3 0x207c0dd82d108f2 0x6ee21884331042 0xb460dd83cd1045))) (q (q (w 0xf6c6a484750829 0xb4440f842f1042 0x2afc1ce81bb1046 0xb46465861a8377) (w 0x20b21e6c0331059 0x10560dd829b8536 0x13361e083bd05a1 0x110c1c3834f059d)) (q (w 0xb3a26dcbbb0cae 0x10b440f460d8a9a 0x20842f085cf0d1f 0xe1c221860d09b6) (w 0x195c0dd882d082a 0x136e17b86208887 0x13a438088db116d 0x1d2306c4ab05fa)))) (q (q (q (w 0x1b1638088db1486 0x1d4078860d0f65 0x128c36284e88c1b 0x2452306c60d1042) (w 0x1ecc23c881f085a 0x18340b8816b0f2a 0x11441e884431062 0x110e0dd882d082a)) (q (w 0x292c17587c51209 0x1b1435e8831194a 0x110c2488d490e16 0x180c1ce841509be) (w 0x18360dd882d00ea 0x232c48083670635 0x183427484a31062 0x195c22883d102e6))) (q (q (w 0x180c20a84df0922 0xf040dd882d00ea 0x185c1ce84431a92 0xc6e1ce84431a92) (w 0x195c18d85171041 0x180c20a84df0922 0xef40dd882d00ea 0xc6e1ce84431a92)) (q (w 0xe746a484790d1d 0x1a1c4124443882a 0x20a440d8c631002 0x12540b885cf00ea) (w 0x137c30184430f2a 0x6ec4168075082a 0x1aac4fb82ae8887 0x29f439a85af0bd6))))) (q (q (q (q (w 0x20942b585471b5e 0x173c03a8c631002 0xf441ee877504e6 0x12441e0865708a2) (w 0x18fc1ce8443070e 0x1d4301841509be 0xc6e0dd882d0636 0xe1c1de85170921)) (q (w 0x3c43d943bd873a 0x2452248c16b0887 0x524189460d8636 0x11e42ca87950172) (w 0x2794482414988a2 0x5fc0848a2305ea 0x1c1c2748149092a 0x1d743ad86bd0cde))) (q (q (w 0x1d426f860308a2 0x20020a4c82d0922 0xc5c130826f03fe 0x6fc2be863305d6) (w 0x209224ac5230a3e 0x20b403a8523932a 0x18343d983e90292 0x3524220842b06ba)) (q (w 0x137c18d8821077a 0x20b403a8603082a 0x114432b839d0376 0x15ac412414987a2) (w 0x10c41c688208377 0x19442d4431b8292 0xf9c3ba827306bb 0x14fc18d8823077b)))) (q (q (q (w 0xc6e0dd881f07a2 0x1cb469989050bc9 0xcb429c8b330e22 0x173c20c8367104a) (w 0xf440dd831b105a 0x6ee40f83f70292 0x316a18dc4311041 0xfdc0a48c090212)) (q (w 0x20bc03a8945105a 0x2a9a0ddc81f0376 0xfc44104367872a 0x12a45eb43f1885e) (w 0x3c430587b30b3e 0x1d2413288c50e0e 0x20842ed87330e82 0x206c23281710862))) (q (q (w 0x9944ce87b2882b 0x1b54592864901e2 0x176c3a088c51052 0x11441c64441957e) (w 0x105421a86f50882 0x105655f84230802 0x275c6a48b031061 0xe3422884790916)) (q (w 0x10543ca88250ad6 0x176c3a088c507ea 0xf5c0b7438d957e 0x105655f882c82df) (w 0x1c3221ac60300ea 0x2e6c00a444181ea 0x236c17b87688b3f 0x20b421a844b1182))))))) (q (q (q (q (q (q (w 0x351a225c60300ea 0x180c03a882d086a 0xacc0df8ace8c1b 0x1d2c355860d0936) (w 0x15f421a82f70bb6 0x316c2258951069e 0x112e3018075105a 0x1e543ba8637058d)) (q (w 0x5ac0b181671046 0x180c03a882d18b6 0x183659d8374858f 0x9bc400855103f6) (w 0x6fc163831704c2 0x25d43a586ab0566 0x1ecc03382f50bb6 0x3c4076810901e6))) (q (q (w 0x20b421a8c5b069e 0x112c418860300ea 0xa0c1428cc48c2f 0x99415982af039a) (w 0x1d2c18b86ab04d6 0xbd42ed82c712ea 0x3c408487b3002e 0x10d462d88291036)) (q (w 0x185c413844b1062 0xb1e3018075105a 0x20221ac06717c1 0x2a41f94235846a) (w 0x26f43ca40a9887a 0x10f606e8aae87e7 0x1652225c0dd1579 0x42406e882d0672)))) (q (q (q (w 0xe36163882f071a 0xc9a163c2c7105d 0xc9e28b8c81015a 0x113a220c0f70881) (w 0x365a057c419015e 0x17f4167451788f2 0x19462e784188c2f 0x18bc5a4825d1335)) (q (w 0xc9c4a946578bee 0x13f2193c3f5181e 0xbdc3e2468f8306 0x28c0bf80808d8b) (w 0x23144fc46df8142 0x3543ee46ff8e22 0x2b82392c181000a 0x18323a1cdb31462))) (q (q (w 0x37c2306c0ed069e 0x1d2c4fa89ed0b5e 0xc5a3a4c741118a 0x205c137897505ea) (w 0x30123b4c1510eb7 0x21d23e2c1830902 0x298c40c47e9916a 0x1fce4f588088fe3)) (q (w 0x1fde40381e71011 0x204e43281e710e9 0x1884188859d0bb5 0x258c46d86b50e82) (w 0x166a2cec5ed0d2a 0x1cfc46d874b0d7a 0x1d0446285ed0c0e 0xe161c287728b37))))) (q (q (q (q (w 0x20ae238847d1a95 0x1ba41ac4311015 0x1a0c447485584da 0x33406e8014911b) (w 0x22a65a885da912f 0x87e188821f0c0d 0x1cea458c4b70a01 0x17a45cc47108fa)) (q (w 0x11fc650405f8b9a 0x232e2eb894e9193 0x78a192c4b90649 0x18ec40241e38b9e) (w 0x133626784cc91a7 0x2b721b0c5cf06c1 0x143ee48eb87be 0xe961f083a48fbb))) (q (q (w 0x8ba168c4cf05a1 0x1ba4172422f8a7a 0x1ba65918b0085cb 0x24a12acb2b04a9) (w 0x24e052809f04a6 0x2242129cc8710f1 0x205a477c89b0a76 0x45422c48ff8a96)) (q (w 0x81454441158232 0x17bc21d86089207 0x21b40f3885c8877 0x16445d7836e922b) (w 0x16462a68bf70696 0x51624382dd0289 0x1c2248bc5ed1465 0x3232384c0ed01e6)))) (q (q (q (w 0xbdc061493188ea 0x251625f8d5c9287 0x11324a7c63d0fa1 0x27d461b40d181a2) (w 0xf9468d444d8eba 0x79c0a8885e92a3 0x140c53588ea92df 0x346a475c183090e)) (q (w 0x21bc42f8d0b066a 0x12dc615497992de 0x25bc437897912fb 0x25f24bcc4870306) (w 0x60c0f3886f090e 0x25461ef895092fb 0x1b7413583d906b9 0x16143448949042a))) (q (q (w 0x188c31285f30b0e 0x137c44a884315a6 0x22743e082fd012a 0x2264444828b11ea) (w 0x130468d838f0c76 0x13f4281849b097a 0x121c4a2897d12a2 0x2560f3886f0306)) (q (w 0x25e41ef84bd09f9 0x121c475863b1132 0x1f121aec0950306 0x21bc0a888990c76) (w 0x25604a885f06ba 0x13fc68d84470bf5 0x226431d84870fa2 0x21bc0f3885f12de)))))) (q (q (q (q (q (w 0x111e1ed8d1a86bb 0x26fc1ae84ef023e 0x217c4b788990c76 0x203a1aec86f03ce) (w 0x14ac6268763061e 0x24842f58889113a 0x17c05c8139031e 0x5e43e08957104e)) (q (w 0x121c31d835d0a06 0x79c42f896f1132 0x217c44c88d310de 0x17e43781e712de) (w 0x37920c7c7451a35 0x63a1aec63b090e 0x2bb4243835d07c2 0x21220c7c05f0c76))) (q (q (w 0x22740b382fd0516 0x1e0c26084bf0f82 0x63c44c805f012a 0x13062438c8d06bb) (w 0x63c44c828b0e79 0x59c31b889d04e6 0x25626080950f06 0x5e44e7844709f9)) (q (w 0x17c24380950f82 0x12f425b8d1a812b 0x43202fc05f012a 0x17e1ae805f0302) (w 0x25640b8151100d 0x63e52a82eb055d 0x16dc0c787550f91 0x326c4578639052a)))) (q (q (q (w 0xb320c7c4df04fa 0x81a166c0751276 0xd7668882078976 0xf7c223ca290e71) (w 0x11c42408d090f52 0x1ce43d444c1873a 0xf941cd8a29032e 0x36405b87a889df)) (q (w 0x1f4468483f7083a 0xae4417827d0b9e 0x13bc08187c903c6 0x20bc51587c90982) (w 0x226a0f1c1e30572 0x153444888171ba6 0x78c28044c18aa6 0x18e40788a4b0206))) (q (q (w 0x8744b044ef897e 0x23ec49482b3021e 0xafc460866d025e 0xc2c34a869d02c6) (w 0x228c5158c370346 0x3143e4827d10a2 0x179a087c2eb0f52 0x224400b810f06c6)) (q (w 0x18ac317838b04ba 0x294c0b285fd01da 0x133468480f11262 0x13fc2808451073a) (w 0x219c25f86390ff6 0x1ad451d410f89de 0x1e2417a8c3712c6 0x5f40c287a90f92))))) (q (q (q (q (w 0x219c087815f0302 0x18e4166827d09de 0x13fc1ce8500821f 0xb3413e8a00825f) (w 0x1ea408788af05ee 0x1ea2087c50102be 0x9f40af81811402 0xc140b1807e843b)) (q (w 0x1ea45158d5480ff 0x219c49d80b9018a 0x63a15fc8170b9e 0x28ac49d827d121e) (w 0x24f440b418f857e 0x6146ad42bf831e 0x13be13e89e0899b 0xafa2f9c4811859))) (q (q (w 0x15f426d42bf9456 0x11f468446238a5e 0x140428184c30972 0x78e52581e30206) (w 0x140c2428c230f51 0xb3426184b91a12 0x111c3d4468990ce 0x1a22223c181030a)) (q (w 0xafc25c84471a22 0x1fb42804689859a 0x16dc317862b0bce 0x111c3e4462b9796) (w 0xb3415f862b02fa 0x18ae0b68928888f 0x18bc3d482eb018a 0x24c43c48a290346)))) (q (q (q (w 0x34441f388910bfa 0xafc22381030a02 0x1a243e44447859a 0x111e2008447098e) (w 0x78c081835d130d 0x78e22388671496 0x1b43c4826d0c55 0x30cc2a6864706f2)) (q (w 0x1a544608cf51136 0xe843d480c5186e 0x34446848503090a 0xae4417827d057e) (w 0xd760f188af05ee 0x1ea41f38a290af5 0xd7425d89310a02 0x20bc0f188af057e))) (q (q (w 0xd760be8bc10572 0x3444684847d0a05 0x2f041ae8867040e 0x2f4c37b435d82fa) (w 0x33cc3f580ef00ea 0x28a41b688911136 0xd741f385e70666 0x226a1b6c17d057e)) (q (w 0xafc19988911b6a 0x11f4433882f018a 0x131468484850f52 0xdb428185010976) (w 0xa34166436d82fa 0x1f221aec35d06da 0x22bc448835d1742 0xafc199889b03c6)))))))) (q (q (q (q (q (q (q (w 0x226c64b84d88667 0x76c2dc889116f6 0x111e6d9889a86db 0x109c19f836d1866) (w 0x1aa43298a7107da 0x21dc46a86ab0ed6 0xc1415f82b9105e 0xd743e481e3115e)) (q (w 0xc74223436d8666 0x1aac3b5836d10ce 0x22bc1828a7111aa 0x20bc1ae87c903c6) (w 0x24021b6c3330572 0x20bc0f188af0982 0x43a223c3330572 0x219c1b6818109d6))) (q (q (w 0x31403f410f888e 0x12f468484850f52 0x43c28088b10936 0xd743e481e3115e) (w 0x20bc223886706da 0x2a4a03fc3330572 0x61461b878912c6 0x379428187a902be)) (q (w 0x22bc18282bf00fe 0x9f41ae87c903c6 0x219c19982b9105e 0x12dc688407f888e) (w 0xae4417821d09fe 0x78c4578333060a 0x219c1b6835d0f92 0xaba087c07f088e)))) (q (q (q (w 0x9f453587a91b2a 0x1e240b387d6843b 0x87468483df1452 0x1fc087839d09ea) (w 0x9f41b6844710ce 0xccc15c882f060a 0x78c457835d0f92 0x64418f407f857e)) (q (w 0xafc07780f314e2 0x43e03f8639115e 0x3ac0768a710321 0x2f4c52e86f71136) (w 0x1fc31c88af057e 0x1d449d82b9021e 0xae43b6831e821f 0xa5c359897b1182))) (q (q (w 0x1fc31c88af05fa 0x6143e48789057e 0x1d449d810f02fa 0x9bc31c88af1956) (w 0x2e3a03fc2bf00fe 0x3092087c36f0742 0x4342b041e38902 0x46423a844e843b)) (q (w 0x7dc11482788233 0x36c0da829f1206 0x6fc67382b28453 0x8a617a87a90452) (w 0x8a413cc8ff1379 0x1ea40be87c9030a 0x8a606d810b0302 0x159a15fc17d0215))))) (q (q (q (q (w 0x21da18fc6ab0d7a 0x10cc218886716ea 0xd760e387188667 0xdb603f842f1155) (w 0xdb61b6842d1109 0x2eac135819f045d 0x193c32587610d1a 0xb0463482b30a42)) (q (w 0x141c0e388c112f6 0xdb463f88668743 0x17244734447856a 0x2b0c4de44c198a6) (w 0x219c2608cb90f92 0x111c45582b506da 0x172453044c18f52 0x13ae65c84d9887a))) (q (q (w 0x1b445e98beb0ded 0x14861a78d0289eb 0x22122b3c43310cd 0x3b437b457b8866) (w 0x9bc523462b81e6 0x130440b816305ea 0x9e44554647824e 0x191c0e3889b0f22)) (q (w 0xdb44338cb90f92 0x18ac43b84c1102e 0x23fc3b44647824e 0x191c15c88ab0c97) (w 0x21dc1b684c110ce 0x32e43e481630c56 0xd2c2aa4647824e 0x34441b883790ca7)))) (q (q (q (w 0xce423e84711a12 0x37c15a87fb1b1e 0x1a260828cb90572 0xbd445588ff12ed) (w 0x9bc15c86890f92 0x18f2346c2b5102e 0x13f42818ac90ef2 0x58c3d4848119d2)) (q (w 0xae43fd837f0d1a 0x246a346c6890f92 0x92234ec3f708e2 0x2fb2354c47d01be) (w 0xe4458b8a050982 0x37c20d85d70ff6 0x111443b891b0b92 0x1e241ef868c8da3))) (q (q (w 0x1ea40c08975052e 0x1a743548d090c8e 0x22ac15a88ff102e 0x1a243e482f500fe) (w 0x1a2454c88850da2 0x1a3644284450da2 0x1fc45582b50c95 0x1ea434487c902c6)) (q (w 0x192e442868d0902 0x71c03f88a91155 0x21dc1fa83551136 0x23fc3e482f50c96) (w 0x22ac15a8689102e 0x1a743548d0900fe 0x9bc4bb464b910a 0x1b4647f875a8d13)))))) (q (q (q (q (q (w 0x1ea40b1807f1156 0x1bde442868d0902 0x37c0be84eb057d 0xafe32588850bae) (w 0x13ae15f86f70f91 0x1f7a27ac0df09e9 0x186a37bc89b1a3a 0x24b437b88af1ac6)) (q (w 0x22ac3fd84f71206 0x1e240b0835500fe 0x21dc25e87a9099a 0x3cc33a87530982) (w 0x130443b8a8107ea 0x192c15f87c909d6 0x1aa4684868d0902 0x175c06f88850d3a))) (q (q (w 0xd5662384f4857f 0x21dc260cb750c55 0xae445584eb8862 0x22aa1aac2bf06aa) (w 0x9b452343338666 0x226c0bf81c70f12 0x2a6432387910f52 0xbd436888ab0982)) (q (w 0xd5408187c902be 0x13ac15f44f5902e 0x1304223887689d7 0x111e27a84eb1156) (w 0x29741b585bf05d1 0x137c2eb8ce90672 0x40408180ef057e 0x5d406f80f11972)))) (q (q (q (w 0x32e41998355088e 0x274215fc447057e 0x175c06f843d0046 0xcce15f856685d3) (w 0x12f41a4825f159d 0x71c0498a1f1136 0xacc1f38079037e 0x1d2c14b86ab0f12)) (q (w 0x205c47f85db12ea 0x10cc4428d770302 0xbd4315806701e6 0xdb443b80f10f92) (w 0x15ea049c2bf10ce 0x9e415a825f8452 0x1f2403380930f52 0xdb443b80f10c56))) (q (q (w 0x18aa049c2bf10ce 0xdb443b82b504be 0x97e03882bf10ce 0x22aa04dc09b030d) (w 0x274212fc69104be 0xc1446742798b76 0xae45e9862a852f 0xdb443b80931156)) (q (w 0x1f22049c2bf10ce 0x9bc0e3815f173a 0xae44788a5d1136 0x97c40b80931156) (w 0x219c1b6887701e2 0x404114425f857e 0x219c1b688770c56 0x40612f8093057e))))) (q (q (q (q (w 0x402114c33304bd 0x8a444280930206 0x4061a683768127 0x323a081ccc1041d) (w 0x83e2b582a50336 0x10cc40f838d0635 0x11441ca85228453 0xafe4118033105a)) (q (w 0x1dd2037c27300dd 0x1d2c35e806f1bea 0x8a4411431b8bb6 0x92c2b185148453) (w 0x29b418885ab0bde 0xecc3a586bd1a6a 0x34cc598826f1406 0x23142b587470e62))) (q (q (w 0x176c2a387410e22 0xb1c414881b0a8e 0xf3431f831c8667 0x20b441382c70c06) (w 0x23421a6c81f0666 0x1b0c2a689990b8a 0x1e5440f85cf125e 0x22fc289435588ca)) (q (w 0xa6c1aa82c686d7 0xccc4168827069a 0x49c49783088537 0x5c42cc4309903e) (w 0x2dfa1aac795069b 0xc241aa443d86a6 0x15ac14d83cd1046 0x209c199882d058e)))) (q (q (q (w 0x148421688208537 0xcc41183d70eea 0x20b414d854d07a2 0x182a184c8270666) (w 0x2314019882308ba 0x151c13785a90e5a 0xa6c18482c70ad6 0x207a14dc333105a)) (q (w 0xc26228845d1316 0xa6c283871f15f5 0x2d0c1968371067e 0x15ac69983d11b5e) (w 0xcc4118547058e 0xd521e6c333105a 0x521aac79508ca 0x111e5118cf30096))) (q (q (w 0xf343ac83090c15 0xb1c2b58355065a 0xccc41680331046 0x69401d8054879b) (w 0x71c1178afb03c2 0x6541be86610a0e 0x1c54342897b0eb2 0xf3459987170e1e)) (q (w 0x34cc6d783d307aa 0xa6c2a3881b1052 0x20b4019882304de 0x156163856b0666) (w 0x206c4148bb70741 0x69439587350d56 0x28cc2d682f91802 0x2ccc19683550612))))))) (q (q (q (q (q (q (w 0x151c2b5829b0e22 0xccc41680331046 0xb1c02a872d118a 0xa6e15489a080ab) (w 0x654519846119a9 0x15441242a98ad6 0xbe61418c6c80ab 0x7fa184c33b0835)) (q (w 0x6f4113820503b2 0xde40d98351066e 0x1c415d8c7706ee 0x11746c641d98aa6) (w 0x84c1fe8651103e 0x208c0b9807506a2 0x257a102c2f50066 0x11043d9820500e2))) (q (q (w 0xe6c0a488250aa6 0x8160ec83e30eea 0x65428f85811671 0x1cac35e88c512f6) (w 0x14e45ef87350e5a 0xdd4413833f0a0e 0x9cc102806918ee 0xf8c1cd877502e6)) (q (w 0x206c414838f03b2 0x15ac2a980331046 0x12520cac075104a 0x66c59086b50e36) (w 0x2d42e585dd0366 0xfec0a481bb089e 0x20c42fe85390a0e 0x124403a88270262)))) (q (q (q (w 0x308205ac0331046 0xde401881498576 0x31642fe82cf016a 0x209c28581311062) (w 0xcfc1a4834f0ac2 0x1d441285530fa6 0x2d60348003032a 0x18fa0a4c51b0291)) (q (w 0x17142f0842b18b2 0xcc03a86030b72 0x16345dd800880eb 0x209c03a8bf70b42) (w 0xdd419c80310292 0x208c0018069016a 0x4240ca85530066 0xc402a88008063))) (q (q (w 0x71c0b58b9c8063 0x89c01681bc80d3 0x2d5412c81ff03fa 0x10b441140758aa6) (w 0xc4410881f0066 0x176402a89048063 0x200463f80308067 0xf2a018c03300aa)) (q (w 0x8a4416403385ee 0x16f430c40558062 0x4261798648816b 0x1520a4c2391509) (w 0x15ac1de4125824a 0x316c4178825157e 0x154018882d07a2 0x6ee240868e832b))))) (q (q (q (q (w 0x10bc40f819707e5 0xc441680551042 0x14dc6898dc4837b 0x4943d98335037a) (w 0x10bc40f8195098e 0x154018882d1042 0x6f60188414824b 0x1e540de82bf0635)) (q (w 0x207c26f81250376 0x20bc02a8821085e 0x654018882d18b6 0x131c0bc81ec824b) (w 0xbd40b3897283b3 0x1ecc2638776840b 0x1bc3ca8481040a 0x207c2ed874b0d7a))) (q (q (w 0x20b402a8821085e 0x4943ba81950062 0x152092c831037a 0x1520cac125074a) (w 0x814221422787ce 0xc0409282270eea 0x656018882d032a 0xfc2113c3870c2d)) (q (w 0xc44168795157e 0x8a6092838d103e 0xf1c15e81f31719 0x1e450f810b014a) (w 0x3524386806101aa 0x8a4242847501e6 0xc4076818509fa 0x20c40928055097e)))) (q (q (q (w 0x6543bb4061832a 0x1544188125097e 0x1ecc55f820481ab 0x1dd4018882d01aa) (w 0x2afc39940d580c2 0x3543ca827302da 0x1843ba8031105a 0x1ecc29b820481ab)) (q (w 0x158438680f1171a 0x8a4242847501e6 0xc441687d301da 0x3540308775032a) (w 0x83202ac12500aa 0x1cfc35e88c511b6 0x176c030c74b0e82 0x20b402a82c7037a))) (q (q (w 0x136456440318062 0x3561da851e80ab 0x2d32092c3970c99 0x34ca0cac4b90986) (w 0x15ac57d85130f4a 0x1fcc02785410a0e 0x282c38a871f0e62 0x6f60e3854103b6)) (q (w 0xab469a85af0551 0x21ac0de86a70eb2 0x297c2e8819f1796 0x71c6778031148a) (w 0x15ac41b826f0a82 0x141c43c89b710ee 0xdd20dec87510da 0xcb40fe8c21009a)))))) (q (q (q (q (q (w 0x11741af8b5b0336 0x28fc43588590062 0x1c42a9846918fe 0x141c0de85391012) (w 0x21e44db88770a36 0x28e20dec87510da 0x182c03a875d149a 0x21ac404845d00e2)) (q (w 0x179c01886390d06 0x29742a688590ba2 0x15ac0de886f0f22 0x21e44db887710da) (w 0x11343ce41bd90ea 0x117403a89ad0c16 0x11a417a886b0f76 0x1c413e8879037a))) (q (q (w 0x2a9443b8c7f10b2 0x153451f80310576 0x57c3a941bd90ea 0x6742f680b913d2) (w 0x21dc2b581bd05ee 0x28fc01882bb154a 0x50a0dec8750a9a 0x83617b826f04fa)) (q (w 0xb0a114c5fd0c5d 0x8e62fa828305fe 0x217212cc45f10cd 0x1442154c151085e) (w 0x10c443d42bf85ea 0x2ae07780aa8587 0x223a163c147184a 0x51c05542ff8862)))) (q (q (q (w 0x272a03cc0790157 0x2cf2180c9f5063e 0x133c57b431b877e 0xb8614282e0863f) (w 0x3bc199c0eb0029 0x21dc1b688668677 0xdf6264822686ab 0x1a62071c0e311c9)) (q (w 0x16e43cb438d8bda 0x46625d8118871f 0x546128b7d0d5d 0x3d61fa80f701ea) (w 0x16240e58b0b0499 0x167a122c303048a 0x3662126c0ed069e 0x9f446a82b10486))) (q (q (w 0x92623e82488487 0x3b4181c0f30029 0x29221d0cbd30737 0x349a1d2c5d70cea) (w 0x10bc4344395872a 0x1e6a1e3c879077b 0x217a1e6c79d085e 0x1e6a1f8c86f085e)) (q (w 0x21ba1f9c45d08ca 0x302c435441592de 0xaa6154886c8883 0x2bb2104c2090631) (w 0x16bc30344438c76 0x11a603f8884889b 0x21aa114c4b90451 0x17344f3449183ce))))) (q (q (q (q (w 0x30940688014892b 0x2c17a825481a3 0x1ad438886b311b6 0x13061f2850284ab) (w 0x17142158105170d 0x297226cc797069e 0x1a0c018438f871e 0x13d62e88a5c89d7)) (q (w 0xa421c8c0d90721 0x1a0c3d0444d889a 0x147e1f28d4a89ef 0x14863cd81e70f39) (w 0x148e0d189630f99 0x148e29184510be1 0x21da2b3ccc30f61 0x10b442e457b8d06))) (q (q (w 0x167e21688068b13 0x15ac38888c51399 0x16fe27a84ea8b7b 0x22142e685d91215) (w 0x16842948c0c8be3 0xaec4f380710b72 0x280a2d0c54f0802 0x27541b645f584de)) (q (w 0x3254018887903ce 0x318230bc5a11032 0x30cc2a684ed171a 0x1e5c2e2842b0b72) (w 0x186e30b834f0b42 0x18ae17a816b13bd 0x1f2c323c27d0346 0x221c15c80f10062)))) (q (q (q (w 0x168440c838f0c36 0x21a22d0c6171126 0x1f2a30bc5a10592 0x1a5446089550b6a) (w 0xc413e81a3051e 0x185c51f80051032 0x13aa30dc54d1126 0x16437c44eb992a)) (q (w 0x68c603405980c6 0x107405c894704fa 0x151c282847700c7 0xcb412d83f70c7e) (w 0xdd41ee8b1107ce 0xc742e78353087a 0x168443488930a9a 0x18fa325c6171032))) (q (q (w 0xde458883e7174e 0x153432580150672 0x186c2d08869063a 0xe7427983e88c97) (w 0xd4c1a5801519d2 0x18fa326c37906ea 0x9f44b5466189e6 0x171c15380310ceb)) (q (w 0x183c4ad87ab17ee 0x221c3308477091a 0x224c2e784f3082e 0xd4c1bb88190052) (w 0x192c3268339002a 0x153430d831d0c2e 0x18a20bc5a110d2 0xf045fb85c50a0a))))))))) (q (q (q (q (q (q (q (q (w 0x224c2e783e90a8e 0xddc19a832d1032 0x193419c801506a6 0x153430d831d0c2e) (w 0x221c20b85a110d2 0xdac69940638c96 0x96c2a3856b0a0a 0x18c68b83db00fe)) (q (w 0x541a9837707a2 0x192c326832d0672 0x21a4449831d0a9a 0x186c30b88190b42) (w 0x13cc05e8d1480c7 0x171453c8328817b 0x96e2a6865119d2 0x2f4402080210df1))) (q (q (w 0x16441e085c50a66 0x221c12d839d07d2 0x1ffc1b28369017a 0x1684434854d063a) (w 0x8630d806300b2 0xdbc1a980670df1 0x8430d80630a9a 0x8419c805c8043)) (q (w 0x1684434861b00c6 0x4fc0458bfe8043 0x1c444628b2e8083 0x173c5fd40598ad6) (w 0x24357830880bb 0x2f617682f880c7 0x182c59285711a79 0x256c1bb413f84d6)))) (q (q (q (w 0x188a12dc3750a66 0x269c3a881bf11b6 0x1dea17cc5ed154e 0x2f1405c8273099a) (w 0x1874301863f033a 0xaec51a885d05ee 0x153c15d85e70a9e 0xd4e2a78a2c8613)) (q (w 0x1e6c1f9866b0ef5 0xbd43dc89ad02f6 0x1d451c815f18da 0x216c13e828d00e2) (w 0x21742b583530c72 0xaec1848021146a 0x313c01840758a9e 0x1254433407580ea))) (q (q (w 0x31b203ac0750592 0x1ef451c82f502be 0x24343cf8e0f0192 0x20f443d827d0ad6) (w 0x1d415d8c4f0062 0x16e417c80208193 0x153c2f381230c72 0x18e4516412384fa)) (q (w 0xbdc205819c8593 0x28b409186390042 0x32403a854f0576 0x11a2064cc4f0062) (w 0x21b2064c0c9092a 0x1d421685d9037a 0x21431240c98192 0x48e17b842b0936))))) (q (q (q (q (w 0xb4085815f12d1 0x337c0fe82610336 0x14a4076801500ca 0x845de86290856) (w 0xaec2f385bb04fa 0x153c4f385b906b2 0x15f41a78122833b 0x2764205890e8247)) (q (w 0x14bc23481bf134e 0x16ec2e6812317ee 0x9f42a789e70b72 0x1d40648c4f0062) (w 0x3246278031033a 0x326248885a80eb 0x18bc2be85eb0331 0xbcc63c41238c62))) (q (q (w 0xb84159419985ee 0x820cec00b055e 0x163461f41bd85ee 0x1a0c68b846885c3) (w 0xbe626387bf0f62 0x48e3df81230f61 0x5f4097852d1a95 0xbe456c84690246)) (q (w 0xb8417a89b50062 0x48e17586390452 0x11a4097c5cd1865 0x26d443d80310d06) (w 0x6f409182299016 0x260440542e180ea 0xc217cc63508d2 0xb8417c8309992a)))) (q (q (q (w 0x48e03a81bd0246 0x26dc43d85bf08d1 0x18d411441bd9016 0x202c43d868308d2) (w 0x1d40de82b90062 0x8a64da8030837b 0x202c1378bc510f5 0x6f60de802100ea)) (q (w 0xc2170ca3f0061 0x21ec4ff82f99ae6 0x9bc18886b512c6 0x1d40de84691016) (w 0x84c54841bd8246 0x11fc004800f0026 0x1ac453642138906 0x1dc40643538bda))) (q (q (w 0x11a427a803106a6 0xd4e03a81bd1a2e 0x1dc358866708d1 0x345c1a982b90062) (w 0x1d721a9c075037a 0x12e428f43599a52 0x61427f85030fa2 0x604486879286cb)) (q (w 0x114418e8531100e 0x15ac694875d0c16 0x26d4018827d101a 0x1bf43da436b8c72) (w 0x18e44da803106d6 0x345c23483530042 0x48e0de80750246 0x315a0dec3a50061)))))) (q (q (q (q (q (w 0x15341c784d900da 0xd4e09184df00ea 0x1782082c10518ed 0xdae2a687970b72) (w 0x5020f2c3f703c9 0xb542de41418696 0xb56462856b0dfe 0x48a1b7c42d0245)) (q (w 0xce405543a58b12 0x2ae1d2854d1b46 0x2cfa1d2ca79152d 0x15c4250849d0d26) (w 0x9f4005859909d2 0x11741b0885c87d3 0xa4405c83e908a2 0x1aec4b187071be2))) (q (q (w 0x9f41eb86010d6a 0x222c2a68a3f0062 0x1d4406817304da 0x2ae05587810246) (w 0x114422e8d8f10b9 0x37c414883e90172 0x1af435a870b12c6 0x28fc018827d0c02)) (q (w 0x1c13681730a9a 0x203444583d10246 0xf7459e441780ea 0x36428b82c70916) (w 0x162403cc07902f6 0xfa446342c78f42 0x21743838791063a 0xc64583842d0d76)))) (q (q (q (w 0xf4409182c708ca 0x9bc20b87811116 0x1e82163c075101a 0x48c163817100f2) (w 0x36a203cc4170f02 0x2c3558301161a 0x1e42c442c784fa 0xc2203cc0ab0246)) (q (w 0x1efc17a816b0a22 0x1e6436812300f2 0x1e403a84eb1011 0x3bc5ee83328157) (w 0x11744f7433382f6 0x105e06c879287d3 0x173c01886830b3d 0x48c03a8a5d0ba2))) (q (q (w 0x2aa248c0ab00f2 0x5046a540ab86de 0x24ac3b9848b08f2 0xdbe0b881731b1e) (w 0x2ef430585c51425 0x82435a857d118a 0x48c13983d70632 0x1a7c00444958b9e)) (q (w 0x3ac36b8b770672 0x12543b9814101de 0x48c03a85d906de 0xdbe2a685cf000e) (w 0x1e4c4fa846509b9 0x125605c80d90522 0x137c18e836f0c7d 0x201c24a86030246))))) (q (q (q (q (w 0x1d42b586830156 0xc413e80790246 0x1ec2055c4910572 0xdbe13e868318de) (w 0x1d409180ab0612 0x1a0c3df407980f2 0x171457c863e8157 0x1d43cb834f06d6)) (q (w 0x1e4301812309be 0x1d405587b08613 0xc415c838e8157 0x1e403a83090156) (w 0xbd4288803080f3 0x3254091807902d6 0x22444fe812e80f3 0x2cf2055c61d00f2))) (q (q (w 0x14cc2e2834b0dc2 0x247c2be81bf17ee 0x364c3d08171151e 0x128c5c8885d0f7e) (w 0x8417b800703ce 0x1e4448826f0246 0x1d4055854d101a 0x340c18d842a825f)) (q (w 0xd3c08284d90b8a 0x2a94097886d0f2e 0x137c03a854d1122 0x7a2097c0790246) (w 0x8407887bf0956 0x203413781230156 0x6fc45241e980ea 0x2a3c48f838b0afa)))) (q (q (q (w 0x1e8420e8171019a 0x2e9c6c984770672 0x21742a687bf07ee 0x21b40f384a31722) (w 0x20342e6826f03d2 0x1e403a80071122 0x48c055802105ee 0x18d432b40ab825e)) (q (w 0x126c2558021025f 0x7a62e680070246 0xc5c45d81710f19 0x14541ea85628613) (w 0x2b4c10a85ab0b52 0x1c443988ae3123a 0x156c2c3858511b6 0x2a3c35986b50d72))) (q (q (w 0xbdc137800b062e 0x8361068808842b 0xbdc055826f0285 0x9f418e86350042) (w 0xc6e2a68a3f0062 0xd8400783c117ed 0x79406885c5066a 0x12342fd898b01b2)) (q (w 0x3462e7854d0246 0x3443c9817118d9 0xbdc03a81230636 0x9f418e86350042) (w 0x3462a68a3f0062 0x6fc1968b671299 0x1714282853317a2 0x342461d834b0b1a))))))) (q (q (q (q (q (q (w 0x1ea406c81e51332 0x68c31f85470cea 0x34440b825f0062 0x1d42ec85cf063a) (w 0x2ac03c812309be 0x18ac3e440d18a9a 0xc413e81a301e2 0x176440b825f06aa)) (q (w 0x2ac03c80750246 0x382c147407981a2 0x5cc10a425f84fa 0x79c251877b0a8e) (w 0x137c26c820d0fee 0x179406880ab0246 0x242401085cd00ea 0x82106c0790a9a))) (q (q (w 0x153403c890904be 0x10ac23d844884bf 0x17145c08d4b0056 0x1e5c1a7810506a6) (w 0x3fc12f81a30fee 0x338406880ab02fe 0x17342f2820d00da 0x3fe2a6807500f2)) (q (w 0x1fdc12fc0f10acd 0x8403a80d10246 0xc6e03c854d1212 0x10ac21f81e904a9) (w 0x17146b2878d0612 0x414078826f0a8e 0x70c2908797069e 0x338407f831b0346)))) (q (q (q (w 0x8417b820d00da 0x1d409185e51212 0x1e42e680d10a9a 0x1e417c80ab04fa) (w 0x1d670b8b8c8043 0x96a03cc0091aad 0x2742024c03f0092 0x2ae4f180e70466)) (q (w 0x28c04f822b0101 0x3460078458813f 0x3fe2428cbd08ea 0x1302068c01301a1) (w 0x133c4cd41058306 0x3c03c41238b1a 0x185421f80d0801f 0x17dc31a85cd074e))) (q (q (w 0x11ec24780d080f3 0x11dc24480d08387 0x8361a78bba83d3 0x62e2f6818b1935) (w 0x1f44115c4b901a1 0x3fa082c10509fe 0x8ce31c85310822 0x2c7a12ac5530591)) (q (w 0x217a12dcd3711ba 0xbdc3d188df193a 0x1fc01880211a56 0x1f2a164c49b0d22) (w 0x34435a84bb1166 0xcb419a83c30dfe 0x240217cc37906ee 0x21a403882f909da))))) (q (q (q (q (w 0x1a44018827d121a 0x22742a985390ad6 0xb243d588930042 0x3122164c07f04aa) (w 0x24440c0844709da 0xb242a980710576 0xa44207860a8593 0xbe64b188c50dfe)) (q (w 0x168c2d4839319a9 0xc6e37087988613 0x3502164c5e90591 0x30042d186c90436) (w 0x1c4c398819319ee 0x1d5c3ac8bb911b6 0x141c48b88ed0ea2 0x14e42b5857f103a))) (q (q (w 0x18ec516431d8bda 0xd86348803086a7 0x28e21b5c07f1a56 0x154c0c0844716aa) (w 0x1bba1c7c2bb00e2 0x1ac4553439384e6 0xe3c3d183a788d6 0x1fc1b5885f06c2)) (q (w 0x154c0108c9d06a6 0x30840168bc286a7 0x28e42a9802101e6 0xb615d807119e6) (w 0x8420080290365 0x6ce03882bb0aa6 0x1fc17a8d8d1125 0x14e45ad436b95ce)))) (q (q (q (w 0x11ac1b5438f8a0e 0x5f43c587ab0f96 0x1fc0af81850302 0x6cc43482bb15ce) (w 0xbe0178d708367 0x1e2c018816709dd 0x312417a83e70d22 0x1be42da804b0f96)) (q (w 0xaec0388cf30aa6 0x12e0d98a390172 0xb40258003005d 0xd4c03881b31472) (w 0xb2412a8021000e 0x18ec08f402d8aa6 0x231414c82f8805f 0xbdc4f0404b8ad6))) (q (q (w 0x309c080411f84fa 0x331c31f410181a2 0x6ce30e802d1222 0x20620acc1c702b1) (w 0x8ca12ac80b186a 0x1a8c3c9895512da 0x15ac13e804b121a 0x8ca14cc80b101a)) (q (w 0x104441542c98302 0x1ec217cc6390a62 0x6140be89190e72 0x1e4c14c880705f2) (w 0x42214cc80b0592 0xf9c1c2410985da 0xd4e19c8d708593 0x13fc1f084b71a95)))))) (q (q (q (q (q (w 0x10721b5c4990a06 0x17e423b85d3015e 0x2bfc0b58cca815f 0x15fc07882fb0f62) (w 0x18d431d88191016 0x103e010880f102e 0x89a0dbc383036d 0xb3a208c0210972)) (q (w 0x16ec2db8b03097e 0x11266fb8030888f 0x6da22cc5391631 0xd445cd41b788ee) (w 0x1064429839d08ef 0x124619a83f5168e 0x12562e085fd168d 0x201c25dc0d91331))) (q (q (w 0x310405144c18866 0x13663578ce8899b 0x3772275c3f51606 0x170420f44ed89aa) (w 0x1cdc28a44f58b6e 0x10bc40445058ade 0x1d7c36b4517900e 0x10bc04a451f8cb2)) (q (w 0x10ee21d84b4812b 0x12d640780211029 0x1b5a290c56b1019 0xfd46358cdd015a) (w 0x14a616a8c50815b 0x2b420c803f19b5 0xfd45818d4b066a 0x246c01840ad9776)))) (q (q (q (w 0x14b617b883e8833 0xc2297c9bd0f25 0xbd405c80d71596 0x2de2d780b68a63) (w 0x11ac35a88c50c12 0x14c43c985339166 0x2de05b89dc8a63 0x14c405c8acd1269)) (q (w 0x24140558bee8a63 0x114422288090862 0x1d5413d85af0c12 0x153601885d71182) (w 0x12a2a7c6391369 0x83c01845638a72 0x83c1f489828b0b 0xc448285d1101a))) (q (q (w 0x5ac29882f50a22 0x203c2ec80f10f62 0x205c403845d0042 0x137c06c84908b13) (w 0x173c1fa8c6b0706 0xccc48c44918b12 0x5c418c88b30f62 0x2fa420d848b0f26)) (q (w 0x24145d68b17140a 0x24cc01885cf0bb2 0x17fc24d816e8b23 0x1ec419985970ee6) (w 0xb9c521854d1032 0x114424587931206 0x2c5c5028be90836 0x17644828bad07fe))))) (q (q (q (q (w 0x173c404837f0042 0x205c24889330062 0x1ad446286b311b6 0xb9e2c886bb0e0e) (w 0x24620bbca8702ed 0xdc41ad80470142 0x106c1fc8435073a 0xdfc01087cf18d6)) (q (w 0x11e13083350b9e 0x9fc4fa856b09b9 0x11c42980350143 0xc643db823f00e6) (w 0x286c35a866d0626 0x203440888030caa 0x1ce25d879308ca 0xc6429b82d50d69))) (q (q (w 0xea41ce804706f2 0x31ac20d83f9086a 0xcd440680730172 0x2f52023c5cf0f9e) (w 0x1ec43c980d900c6 0xb9c023816b02e2 0x12441c1837f102e 0x18e2168808808f)) (q (w 0x167a039c0d70061 0x11e2488809008e 0xc4c18c823f0141 0x11940b886550d6a) (w 0x36401a8793101a 0x10b4403893510a6 0x2e440b88111006 0x3c429887b0806b)))) (q (q (q (w 0xd640b80351012 0x1b5a050c0f10f61 0x352c1a885fd06ae 0x2c0c19c80ad0a16) (w 0x173c023802107ea 0x35e01a85890b2a 0x203213fc4d11a95 0x114406b8819063a)) (q (w 0x2044211858912a6 0xd4010880f102e 0x14dc2b58b5c81af 0x203c28386271202) (w 0x135a173c5eb0042 0x172a1abc4df17aa 0x2cc20f832d05ce 0x1d52059c5cf07f2))) (q (q (w 0x1642e586a304f6 0xdc4196841305ce 0x1ec436b8539007e 0x173c1ab84d50166) (w 0xf0c406850b08a2 0xfe010880f077e 0x38c19c843506e1 0x173c3e7803f000a)) (q (w 0xc2002c3bf0786 0x1440b403f8512 0x137c24b80d7006a 0x16023843f1a96) (w 0x24145f580550215 0x173c2ec87cf02be 0x17245f840558062 0x2414055c0ab1236)))))))) (q (q (q (q (q (q (w 0x2ce01885cf0bb2 0x2062055c5cf0155 0x2034695836f09aa 0xfdc6a58021101e) (w 0x173c00280b3083a 0x167c01a8047102e 0x1a8a002c0d71012 0x29ec196875500b2)) (q (w 0x14dc107827b0b92 0x2cc228880d1442 0x8440785d9120a 0x10b440380310ba2) (w 0x38c1b7880c81c7 0x34d44a440e38f62 0xc6411e875904d6 0x2ccc35a871b0e2a))) (q (q (w 0xeb429c856b05aa 0x7941968d4b101a 0x11c40888030836 0x114401a8021101e) (w 0x11943c9846108aa 0x205c22e88070b9e 0x112c0158040841f 0x79436b851f1a96)) (q (w 0xa3407580ef0836 0x57c0b980550ee6 0x201c3c985cf041e 0x11c228845d08ca) (w 0xd406b880901c6 0x2a1c50f402b902e 0x38c045838717aa 0x1e4c40b80d71012)))) (q (q (q (w 0x5cc3b9803502e2 0x1562cf88088083 0x352c02a85cf03c9 0x5c43c9804100ab) (w 0x10606b8035008e 0x2f52031c0d700c5 0xc4482810b05d2 0x24641fc8176841f)) (q (w 0xcb418c841f04c2 0x14e416a8b5b0d6a 0x84407880d0a0e 0x18c40385cf070e) (w 0x2024071804700aa 0xac40b803501ae 0x23744cb40478082 0x15640c86971a6e))) (q (q (w 0x18e46285210c15 0x5ec03684950999 0x246440383d10b9e 0x10b427482eb04c2) (w 0x1ad438183130632 0x202407184df00c6 0x14015804100aa 0x35c0238793006a)) (q (w 0x1640b8021101e 0x1a2c06080bb1225 0x9f417686f30562 0x844078793160e) (w 0x27d4189823f0d46 0x128424e813f0eba 0x20244018811000a 0x10402386b50632))))) (q (q (q (q (w 0x15640b80d70056 0x15c40d6867b19c9 0x169430580c10ad6 0x1402a88c50caa) (w 0x20244088803160e 0xac02080470f26 0xeaa002c81701ae 0xccc3b989190a42)) (q (w 0x1401885d9120a 0x38c01580470f26 0x205c01a80d71012 0x228c0a88860800b) (w 0xd616c80308057 0xc2020c1b10061 0xa8401840478572 0x18e152803080ab))) (q (q (w 0xc2071c2a30061 0xa9c01840df81be 0x5de14f8030827f 0xc2070c0e10061) (w 0x34c01840cb8196 0x36e06d803081a7 0xc2073c0e70061 0x175401841b18ba2)) (q (w 0xa262eb8030847f 0xc214fc2b50061 0xa1c01841b5836a 0xa864748030850f) (w 0xc2151c28d0579 0xb6c01842a585ba 0xad64788030854f 0xc215cc9070061)))) (q (q (q (w 0x8b401842bd94f6 0xb665028030845b 0xc216dc9c70061 0x2b2401842dd94fe) (w 0xba659a803085cf 0xc21abc8e70061 0x263c018435b965a 0xe0e5e9803086df)) (q (w 0xc2171c28d05c5 0x1114018439d96ea 0xefe3ed80308753 0xc21e1cbdd0061) (w 0xa3467143d192ae 0x10fe6a780308827 0xc208bc1170061 0x32b4018444594ea))) (q (q (w 0x33e06780308897 0x379a172c28d05c9 0x394018428d851a 0xffe1ff803081cb) (w 0xc20f7c1ef0061 0x1a7401844559196 0x5160a280308923 0xc2049c0930061)) (q (w 0xe84018427984f2 0x125635480308743 0xc2199c3330061 0x2ac01844978a9e) (w 0x2194010885e8063 0x11e424580d08157 0x13362a2886c8917 0x13460a881e70f71)))))) (q (q (q (q (w 0x96c2bf842511e5 0x147e1378b9289bb 0x14c605581e710dd 0x16622a6c06f0f0d) (w 0x1d3c4d0454f8ad6 0x11b61ed846c8b13 0x92c1d98b311291 0x92e2b585f51a66)) (q (w 0x36244a4832f00b1 0xece2b588c51a32 0x164637f84090c15 0x14042368caf044d) (w 0x35fc2814227897e 0x165624c8c9914d6 0x9361a788410499 0x15445678a770c65))) (q (q (w 0x17142e08c3b0b1a 0x1ed22cbc34f0856 0x5c4343459f85ea 0x15cc13b82228b43) (w 0xfd458142238ad6 0x258c462844c84ef 0x27a428789de889b 0x168e2f682f704fa)) (q (w 0x33a406680070701 0xf8419a824908ee 0x11de67483028703 0x2c422745b5819a) (w 0x1b9c23b8013096e 0xe042da841d0b6e 0x19543a0438187ea 0x1b9c068444f8bb6)))) (q (q (q (w 0xe0423e847107ea 0x11cc24185608703 0xab42d88afa88ef 0xe0c19d447d92f6) (w 0xdb60f3836c8907 0x33321e1c1850785 0xac2182c4ab060a 0xf343d345b58b66)) (q (w 0x4f62e6813c8b73 0x844378e071011 0x16ee43a802d10da 0x21bc0168dd91011) (w 0x2f2c43c886d0042 0x21d42dd80470362 0x16bc09b83888b77 0xe2209bc2f70186))) (w 0x15fc35380c30e3e 0x61c2f713b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(2,1135044006570106920),(3,163),(4,119860593524869),(5,67),(6,14647097636781151133702),(7,981900731069595794),(8,9408979014756534509774),(9,119860593524883),(10,9798992004),(16,2040039),(19,8117414157133615939717),(20,139649050722388),(21,558512881428783188),(22,16711950505),(23,1139547610023706843),(24,75263749797770985303343156),(25,175930384064541),(26,103915459944500),(31,12013690932),(32,95119098552372),(33,127557309071495),(35,16711622708),(36,1044962121774317703),(37,15385147564608570695733),(42,9002857885867223318580),(44,15385147564608570753092),(46,1121517267924459716),(47,1139537164662710374),(48,25301082237),(49,9002839868169239298100),(52,463924091154669599),(55,21475074065),(57,10537312308),(58,1044958823239434373),(59,8523259945),(60,9408979025201760682172),(62,56825896815999337094086789),(63,138555177050236),(66,25703735349),(73,16912449588),(74,756672915240050728),(75,673467491848248150193405566990),(77,8265082694661584437404),(79,515044717463179285298995593348),(80,118208774602782),(84,2150170652589545835751205056823317),(85,116556286443604),(86,77078023979931611310653480),(87,626464763342024317485643481222),(89,75263749797762187867357224),(90,9335178530961013309619),(91,563003283896262685),(94,483360),(97,572014334193344550),(100,1139533865390080096),(101,10000425012),(103,1139511871331786804),(104,14631420108),(105,117107988783156),(106,108202919607636519910367311),(107,9298280527665604337704),(109,10000310324),(111,14295408692),(112,86321663090740),(113,9002857885867223187508),(114,139102516387892),(115,117107988668468),(116,1657384043480211504),(122,118211795476637),(126,1153045213960839328),(127,123709890871453),(128,8560302679977849061511),(129,4259929638372505564529667108889528488354496556),(130,77380661308244732228640913),(132,213862125658156),(134,1013431975707672733),(135,1044956623813607622),(138,7600977380114030616710),(139,77075441242078467832651828),(140,9224385467181551575197),(141,9224371956933029240979),(142,4612149944717901332500),(143,69822545395732),(144,206716307038309),(145,9445881522747994726607),(146,1711436586065436741),(148,9482761497894420971616),(149,4464580491329805754397),(151,77078356174464369454448802),(152,572025879065829446),(153,69824693051421),(154,101165808287765),(155,572017632795746342),(158,1148557009912299708),(159,9002857882567748780084),(160,1148544912465322129),(161,3726521555206640369705),(162,76472859846120726573711412),(164,130302598029444),(167,7707625165531022586390526279647270),(168,139102516093015),(170,1013430876330262687),(172,162734633459748),(173,572013784034836511),(174,67103463518288104782012558),(178,122060489285767),(180,1121517267924459677),(183,12986944728738600034321),(187,846777896022474804),(196,6287809437951726278513988089298948),(197,69827377872949),(198,8744747586221180690580),(199,9298280544162104180776),(200,69825901346857),(201,886463599641382996314285588558),(202,9408852910117939150934),(203,123709353918621),(204,33551602663459633196646444),(206,11437458741348236861444),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(216,16712114228),(217,16711491711),(218,92919806599220),(219,1153060609204117717),(220,94569275629700),(221,8302034749398522765457),(222,64987621964039613358063668),(225,139103053660317),(228,81921737293877),(234,85771571437601),(235,95668787273862),(236,9408852904619977990301),(238,68726254985245),(241,123709353599109),(242,1098998719897116820),(243,16979255381),(244,139103053717710),(245,29058547750),(246,8302034749398522790045),(247,120960574447668),(248,1387190605624811561),(250,30528955852337957577236509),(252,21542985822),(257,1769972931565568044),(258,66527433056273),(259,9445746396066267529375),(260,495455338007756832),(261,10920940921525658525704),(262,140203236483287),(263,527413237523670068832086949928),(264,66527433310261),(265,1139534415615705294),(266,38387232150448702870593568),(267,102266259734690),(270,557140121105158535093331165341),(271,14020966716627682312237),(273,309517956960900548364993863684),(274,15975366782983526973452),(275,1153061707440644256),(276,17181909044),(277,1148541615004565708),(278,9445872477611964604468),(279,3984960646211441074212),(281,1148554809277939869),(282,918838238302544004),(284,229256697700378),(285,6287809451552621441090624690470916),(286,108210667240147478122979360),(287,16980549684),(288,1044962121103302792),(289,6287809451552621418574275821060100),(290,128462463042712374295805999),(292,123709353992340),(293,34714767708308335775039008675479532493956261969961),(294,127008023118020),(295,126455716831366),(296,1711436586065551445),(297,1441291533097287728),(298,75264635327046117369839656),(300,9298113844446847803421),(301,572025879065829470),(303,968366287385010216),(305,51509735027119074476479515990885048324),(308,572013784303591477),(315,140202162692303),(316,950360687451996212),(319,67405658192317795200655400),(320,31435797858557162812678176),(323,12550823988),(324,16443416628),(325,15436030057),(326,860291444220592181),(329,1116971880478416927),(330,9408961008051854213216),(331,1720545490481430559),(332,631424681866483966765556998184),(333,23958200352),(334,227057674674207),(335,12416524340),(336,138003004563508),(337,136351858360373),(338,139100905775156),(339,139100905906228),(340,139102583201892),(341,1148555357825917087),(346,134698496884788),(347,85770027999260),(348,9408979012007419551796),(350,117112082825268),(351,3557031967),(352,1860040527677186086),(353,123153423302743),(355,130870130921742206844944388),(356,11806929632000511115293),(357,111234310058350045316292653),(358,140754199478324),(359,9445881521098660233422),(360,9445881514500583710918),(361,1148557009912037548),(362,15385543905566645878885),(363,1139514621251829917),(364,9002839868169843277876),(365,1139514621251829812),(366,1022418281489924148),(367,13134545706772720951337),(368,16712007732),(369,138551150108725),(370,77380661330745687801036853),(371,8117526748222268145716),(372,134698496589876),(375,1783483730783207455),(376,140204712927445),(380,77078208492408342666543144),(381,139649251532840),(383,136346153525335),(384,238048428597289),(385,14429601924),(386,4685936921015692345375),(387,1148522919883980959),(388,61146678563865985976694842920517632044),(391,1878056573507805204),(394,68726725001248),(397,77380587633871626241220818),(398,38388006936221095813677142),(399,9408956492909435781240),(401,588028202835370778104799794103038349844486),(402,140204712927451),(403,9187478468785342161058),(404,950348591616016516),(405,122115601665565293843791916),(409,101165741252660),(413,1302660),(414,64080743172415903786737800),(418,1468220762757849094),(419,1468229558850871302),(422,4612172460519632216093),(425,70126184003809825900249221),(426,138552828133500),(427,117112082309172),(428,25568985141),(429,1139542110049198132),(430,4058747622506614882345),(431,563006585048571940),(432,16711491636),(434,77380661308244732765413416),(435,572025880273813596),(437,77379554481079563276517416),(438,8322211925),(439,9445872513899069415476),(441,8302025738897511932049),(446,1153061707776221399),(448,15101255893),(449,101165808263220),(450,1441244249399296029),(453,986377388634980484),(454,572025879401316414),(455,563006585048891460),(456,9003024534996757266589),(457,1441221701894660113),(458,572025880273846376),(460,9408979024647776305248),(461,1761412),(462,118211795263540),(464,118209849327668),(466,1044962122311270535),(467,572025877857476637),(468,120960709206068),(469,4612172457767900258321),(471,1468229559052197894),(472,1657381843852976176),(473,567611759361752436411184634296069907660844),(476,9335047913926496157736),(478,1144030862041358423),(479,136904768659508),(481,1013411080959991860),(482,932352885542494341),(483,1144031967324389497),(484,25502392427),(485,175928370511901),(486,963886878959804444),(488,1153060607123234868),(500,1878069770869022805),(501,1148538315798208669),(504,1035945576267456614),(505,954848891298914397),(511,959370087072415796),(519,9482747968402700075048),(520,1153061709051338971),(521,103915594154037),(522,1139537163924217958),(523,959359089606197276),(524,120960574963764),(525,120960574849172),(528,1130537661654278292),(538,116009349562505),(541,940940215515247798287283634206),(542,1044962121102794887),(543,77380661434346622581719092),(544,1139533865389334624),(545,1139547610023682263),(546,1139511871801630772),(547,9445881518349881188567),(548,140754200207412),(549,1139527816062410804),(550,1878069771338424340),(551,4612231011163078828052),(554,959370087072161844),(556,1603350193733673028),(561,17614238568165740544017971682778382365),(564,138555176222816),(566,15101280465),(571,9335065932723656384674),(574,1022632168038130917407990292518),(577,101165808476212),(581,121510330744989),(584,123709756710964),(585,8265136760400524206236),(586,123709353992244),(587,140204444491828),(588,1153045214095073440),(596,106389051208812818512216095),(598,139102516387987),(600,3023169),(602,92367030632488),(605,14295867549),(608,7563921761278098153512),(614,117655865204822),(616,1139497575264215070),(619,1144037465621446814),(620,117111814070405),(621,210015244730478),(622,108203546891511168301310039),(629,1148536116774936709),(630,9408843892470236569640),(631,34088417493012),(634,138003005079700),(635,702630264903639068),(636,1657385142991847465),(642,111234309981779505667915821),(644,9150413810862975590520),(645,1884387),(648,4161183776),(651,963886879765110824),(655,56629009915936),(656,92367366234152),(657,126038375570807626536493097),(659,1139531666433941652),(660,7858979576872717582437),(661,1720444884831887391),(662,25301082222),(663,6198808636835712270367),(664,9335088446873300566118),(665,68725181243421),(678,1441288229865062429),(679,563005484932866080),(683,20771337609745775615891122542405337132),(686,227056332455986),(688,981902929958592674),(689,15385147564058814881845),(690,1148557008301646014),(691,756691607340458024),(700,202326851526763),(701,9298122839000980299817),(706,4949363559028124375487693542096948),(708,4612100378732915851284),(709,13503584176538181550126),(712,126044536783330444751708245),(714,77380403053824951515848824),(715,1148544913472413903),(716,563009333223563296),(717,207266465685566),(718,1391682112235446334),(719,21475172383),(720,37782843027617681242398749),(721,4686036002406786310176),(722,1878069770264682532),(730,20804427814),(732,1117010369560412188),(733,123709420404822),(734,1878069771070382116),(760,9187487424301442580576),(761,1013431976244519057),(762,1657393389731881001),(765,139102516822173),(770,9445881522747256512685),(774,8560329699923728597126),(783,134705074331846),(790,1153061709319626942),(802,1751936540138848260),(803,454916892235472927),(804,1751958533056086060),(807,1823994134176776196),(809,1117020814585684136),(810,1878069770264682516),(813,1445714860993806384),(814,9335169515514951745656),(817,9998612718994336612418),(818,3481873),(820,614087777406189935886229307409),(823,3547421),(824,1139534415614607388),(826,454916892235472925),(827,3547423),(829,3252517),(832,3449129),(833,68726255165481),(834,3547433),(836,544992733677559840),(837,1783483730447679532),(841,14942340130748496445506),(843,9371909852130196578344),(848,4686036001307274756144),(850,3137847),(853,3547447),(854,1878068121400131634),(862,3547457),(863,3252569),(864,1747442840008957956),(866,1441221706256818193),(868,3318087),(869,3318105),(870,25994783133581884581265412),(871,3318111),(873,14610298737421724516418),(874,208915598639149),(875,756685010740740136),(876,21104030009140724628202379155176013868),(879,515044718053547153251739172996),(880,139102516822221),(881,196266382622740),(882,139102651064525),(884,119697677108564913964826656),(885,3383639),(886,572013784303648806),(888,4686036011203483729982),(889,20669964308),(894,21542453301),(895,15385147566807795408964),(899,3514721),(900,123159731798112),(904,3416421),(905,3449189),(910,3449191),(913,20804255763),(914,1013422626704695429),(915,13577290084191100542993),(919,222122824515616),(920,3481969),(921,66527433195552),(925,1117012568181407864),(929,4685936921015491280927),(932,1697925782552551465),(934,9335065928322052685958),(938,20804157471),(951,828750302298750992),(952,572025877991694367),(962,25300549680),(967,1044962122310926471),(972,9445872513900345000140),(982,21475631135),(983,8859074590),(986,21475344425),(987,85838345315523856779345932),(1002,77380587606836833867243668),(1004,1153060607593455764),(1006,68009641239055924328562821),(1007,175930383532063),(1008,725148266731896873),(1009,237503035449436),(1011,25233924137),(1012,1117015867253227606),(1013,463926290513526825),(1015,9445881507354093740192),(1016,115461787475859993350438943),(1018,25301082165),(1020,1148541614467727558),(1022,1616862093402497118),(1026,1153060607929000084),(1033,1139547059529613432),(1038,197370861035621),(1045,8302030245798761267240),(1050,1008898683628609576),(1052,572025878931496991),(1058,66527433236500),(1059,69827109388341),(1060,66527433310240),(1061,572023680109117471),(1063,1116972980930379896),(1065,959359089606967336),(1066,175924612145169),(1067,9445881522747390509214),(1073,1819512526996881452),(1081,202318260559913),(1088,123705862897680),(1094,1116961435118116905),(1099,14295408774),(1104,88517128732700),(1113,21475090461),(1114,123159665344633),(1115,1720444885033271358),(1116,9150598491986426708088),(1118,1013406683718885509),(1120,3383607),(1121,1013431972687224913),(1122,3416445),(1124,1139532216055480416),(1126,544759509646406076895413289100),(1129,1139547610023633044),(1130,20804255797),(1131,1148557009912430812),(1132,13208337187768913027151),(1133,3383679),(1136,4686035992510107738141),(1137,116557091602462),(1143,1135033558257049705),(1147,1841981044291584004),(1148,7674732831760427630725),(1150,20804182054),(1152,140754200363221),(1154,101712879058984),(1156,140204713124072),(1158,4612172453919945277469),(1162,139102583947364),(1163,1711437685778587740),(1164,11275468849),(1167,69825296908320),(1168,9408979022453115945148),(1169,122406174444905658178387972),(1170,2629943),(1171,3121463),(1179,1724939137671037008),(1180,4058752127207566000169),(1183,1116974629257904180),(1184,139104663568468),(1185,4686022494356885004326),(1186,9408979012007419895968),(1187,1143996227424780340),(1188,262470492037476332793191841836),(1189,9150296695275316969501),(1190,1333121018595975206),(1191,76776087821558519619510432),(1193,1121517267924459668),(1194,20804182047),(1196,963872030854643752),(1198,756693250768879644),(1199,127557107761288),(1200,262463237744544753136515039236),(1201,3416373),(1202,1148557009174143191),(1203,210560637861920),(1204,238718271262851104),(1206,88521222914078),(1208,3449209),(1209,544992733677486097),(1213,3383655),(1215,1144051206965936168),(1219,1153061707440586911),(1220,1008908029410410536),(1222,1612345848116297775),(1224,34088417542176),(1226,208915598712924),(1228,117111746961556),(1230,544992732737953821),(1232,21475172384),(1234,572025878662783014),(1236,1121512867863625780),(1237,170432825540646),(1239,2150128559605231334346751075393563),(1240,1044962120431427623),(1241,3121473),(1243,140204713124024),(1244,13208413748962578186278),(1245,454892702778335270),(1246,66527433056285),(1249,31434358922440823179313160),(1253,20669964324),(1264,279252317310812180),(1266,175926021529632),(1270,208915598884909),(1272,1008898681346891816),(1273,1860055372158091323),(1274,3547445),(1277,176480005750876),(1279,169331569106985),(1283,1860056471401119782),(1285,3481897),(1286,1148548761561579679),(1287,20804059167),(1288,1153061709319880894),(1290,69827377725472),(1291,11363649242107862032389),(1294,169333045501972),(1296,136904768659640),(1297,101165808459909),(1298,8301958157414907936913),(1299,139102651064477),(1301,1135044007711178792),(1303,170427859386399),(1309,175926021455889),(1314,267426484283635801780595769380),(1315,34088081997856),(1319,196271215050844),(1321,123709756727494),(1323,77380661366798129219485894),(1324,69827377799209),(1327,33249445004553216239992870),(1329,1720444885033213983),(1332,1153060607928934560),(1334,208915598884965),(1345,77380587633871626576822432),(1347,981899629007347752),(1349,1711436585125978141),(1350,1445725306757038142),(1354,13208364209916567396390),(1356,14362591365),(1357,1715941285204647998),(1361,66497856797758229383905413),(1363,208915733127260),(1364,8781650092015765151889),(1366,1153045214429700129),(1368,4612140932571448344608),(1369,4686035992507624718367),(1370,1720444885033402430),(1373,9150287688079015387221),(1376,139646433435753),(1377,138546787590249),(1378,116556353577044),(1382,3557023764),(1383,8781690632659889864870),(1385,210015244501051),(1386,4612240021110173220910),(1388,1148557009912316094),(1391,1153061709319749822),(1392,1612358492500041798),(1396,13577299091390624178253),(1398,1153060607929049303),(1399,37783433336941040001228877),(1400,16643858473),(1402,15906611372),(1405,13208337187768711561257),(1406,13208337187768912887849),(1409,140202162667727),(1411,68725651120160),(1412,886440029462144621684600930405),(1417,65893984233300869403254917),(1418,1148557009039925461),(1421,9445872506202152755387),(1422,25503432811),(1423,208915733127269),(1424,126035128849273411945013284),(1426,208915598639163),(1427,1117010915759259768),(1428,127008492937429),(1432,114861087508177387602452557),(1436,96717976684280812919078944),(1439,1819512526929788972),(1440,77078319285482020820205758),(1442,1720444884026376251),(1445,107598235323386771133505541),(1447,1148548762098712766),(1449,29058646048),(1451,3800484181232660586504),(1452,1445725307562344510),(1455,29058572326),(1456,1612345298226110505),(1457,1044962121573073032),(1458,2941239),(1460,8228216247351033626654),(1461,238051180060713),(1462,262474421489161483201370275844),(1464,66527365947421),(1465,207266465505321),(1470,118211594543263),(1472,1044951675071168644),(1473,27717001310),(1476,38388007008278688777617437),(1477,1044957722989609096),(1479,1044951675742814406),(1480,572010484828864543),(1481,463904849701183520),(1482,463897152649953311),(1484,9445881522747927675086),(1487,112713230590085),(1490,7822356348138817650820),(1491,139102919499972),(1492,4685968442361035096095),(1494,117111747141780),(1496,14646949005897947717636),(1498,170431214927919),(1499,170431214927879),(1501,140202431144134),(1503,959381083127947397),(1506,69827377799216),(1507,139104932864184),(1510,1148557008704381135),(1514,92369648123944),(1516,14021128846213060010052),(1517,92367097765928),(1521,1720444883556876350),(1522,1720444883556900895),(1523,7637744759774295195784),(1525,101165808386183),(1530,756691059061342248),(1536,1603340847884836900),(1540,1098999269653364869),(1541,1139533859148005463),(1543,1121517267790217349),(1544,140752589545631),(1545,1148544913002610895),(1546,139102516387973),(1553,46732801204253),(1556,25233924199),(1558,1013431976714281105),(1560,9335088447423123341340),(1562,1148554810553598177),(1563,1387155418031472669),(1564,15385147558008279416877),(1565,1148545463832297679),(1569,12819210398),(1570,1013430876867518624),(1578,544992733677477917),(1588,20804059155),(1589,1098995421161300116),(1590,4161159200),(1591,6509969439),(1592,6509994015),(1593,122060220809351),(1596,311994441502579288907440308268),(1597,15906414764),(1598,175928370397215),(1599,136903493353641),(1602,14315123789751604518916),(1603,21475876912),(1609,20804788274),(1615,169334790332466),(1617,1022637306046628744474680197158),(1618,1153061706366836926),(1619,9408979025202230313134),(1623,127008694296791),(1624,7822356348138817724551),(1625,3763487110841554223108),(1626,2576128491667288936085707345477676),(1632,210015244632123),(1633,8523620383),(1638,4685936921015491215398),(1640,14093884489946423287870),(1641,1008926177124515936),(1642,33551491928950896100589612),(1648,1044962121035686024),(1652,14765695109),(1656,1139547610023633080),(1657,101165808377992),(1658,1396172513494868009),(1659,1720444885033345086),(1660,222108462866476),(1661,9408956494009484279928),(1662,9408956492908697215096),(1663,10921017483819036778504),(1664,1337625720956297257),(1666,14315105791298295660560),(1671,4686017987454964064285),(1682,20871364649),(1685,69827377815605),(1686,9150598493085333971064),(1689,1657384043480219689),(1690,208915598770235),(1692,4686036011203080994878),(1693,21475344429),(1695,14647034586384019038212),(1697,28992020584),(1701,981897982156013608),(1702,27917795366),(1711,14315123785353289572356),(1712,68010268698575905854128144),(1715,1387164214124494893),(1716,77380587521267338415693864),(1718,1720444884831682607),(1719,123705863471134),(1725,1013422629388877957),(1726,136350113235064),(1728,9150598490336890331256),(1733,9445881522747390402718),(1734,4612140932571448213521),(1735,990909026882805908),(1736,572025878663102551),(1737,1139527814586032285),(1741,13577299091390355341329),(1742,175928370511889),(1744,7637744768021773295752),(1745,127557309071505),(1751,1657384043480358929),(1754,463926290513469460),(1757,136349240860792),(1759,11275280489),(1761,123153423343712),(1764,1044951670910386247),(1765,1076474674043977864),(1766,1071984270166843558),(1768,463926291117547561),(1770,9445881522747927412910),(1772,69825901404201),(1777,9445872513900345000145),(1778,1153045214430625949),(1780,169330495365149),(1781,69518990584005408399466544),(1784,1387137825644060713),(1785,69822545526804),(1786,123709958094993),(1788,9371954852392610824233),(1789,828748653032251528),(1790,8781695141208057848015),(1791,123152349585504),(1792,8264605268563613523988),(1793,27717001269),(1794,463926290513543209),(1795,56631627259945),(1800,69518990584005408399466537),(1801,572013783363788831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752835 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250a1c4c4511559 0x15042dfc57f038e 0x1eea2e3c5ed0b83 0xd8443a45d185ea) (w 0xaec63f885886c3 0x327c6fd45d590ea 0x36bc4fa877d00e2 0x182c396879d0eba)) (q (w 0x15ac29c804b121a 0x21d415d802110de 0x175e2dd886b08ba 0x21b22f0c1091abd) (w 0x17541b0827d0bae 0x26dc0d9887886c3 0xd8443b88750576 0x1b1450386b28367))) (q (q (w 0x20240e385bb10d6 0x21d4010886f0366 0x20242558ba886c3 0x84437857f0366) (w 0x57c2dd886b10ea 0x21b417a8dd08bab 0x2024010886f059a 0x175443c86350366)) (q (w 0x21b22eac87510ee 0x175e0d8857b8af6 0x20242ea86030af5 0x1a8c156457b8366) (w 0xcb40e382f500b2 0x16142e4841f04f6 0x37c018845110da 0x175c010886f0a82)))) (q (q (q (w 0x21d40d988090c06 0x57c17a8ab08063 0x17540d9880904de 0x15ec018885908ba) (w 0x21b42dd886b0baa 0xc415f80468063 0x21b2018c15f10ea 0x1e7441b88710b42)) (q (w 0x1eec0d9880902ea 0x107e2dd886b0062 0x21b22bdc9ff10d9 0x11c13e826d03ea) (w 0x1e742dd886b10ea 0x20240bd877d02ea 0x7d601887bb0366 0x21d4010854110dd))) (q (q (w 0x2bea2d0c1b31012 0x14c2d882850d9a 0x16844e189ab00a2 0x1acc25388c112f6) (w 0x71c17b86c506c2 0x21ac010886f106e 0x1df4136815f0b76 0x1eec0d9880902f6)) (q (w 0x7d44db88790062 0xc643a841f10ee 0x84437835d10d9 0x6cc404826f10ea) (w 0xbac6e8886c80a7 0x21bc029857d1422 0x18d40d988090042 0x71c061887510f2))))) (q (q (q (q (w 0x202443a802110de 0x160456a40538366 0x139c305860909f2 0x1ed44d082f309ca) (w 0x230446287310d66 0x9f415886a30d4e 0x844378837038e 0x21ac0d9880910ea)) (q (w 0x150402988770b76 0x202443a802110de 0x1a43d740538366 0xc4010886f0706) (w 0x21ac43a8053008e 0x6cc404826f0b76 0x14e0b8879c8063 0x42a034c03f01c5))) (q (q (w 0xf7c04f40e380e6 0x119432a409f86fe 0x7d622b84628367 0x1102142c6b51165) (w 0xfdc007435d88fe 0x1af442a436187f2 0xfe626a8b4e87ef 0x202c00284311029)) (q (w 0xbac189441f9012 0x54440a817115b2 0x115c17d831288af 0x194c6d1445782e2) (w 0x176404f88f9177e 0x1ec204fc18507be 0x139e5ea84638a5e 0x118a04fc06d013d)))) (q (q (q (w 0x1ec2045c09f0116 0x6ec1b984c30fe2 0x236c0c2808b0902 0x202404a85db0e7e) (w 0x1e4a045c3df0702 0x176c3a586bd00de 0x253a045c08b0ee6 0x17b429587b102f2)) (q (w 0x11b427e409f8c3a 0x27c40c84c30302 0x1cfc46d808b0902 0x2540a885d90bb6) (w 0x2f6c1c383811012 0x1ccc1b289188117 0x2f6c045882b09e2 0xe143c9409f82be))) (q (q (w 0x20320ddc1811bea 0x20ac20d832d17b2 0x20ac04f81ba86cb 0x2f6c2ed874b0d7a) (w 0x33a4273409f8116 0x12e40688335032e 0x2f6c415809f09fa 0x14841ca409f8116)) (q (w 0x2545ed809f1032 0x105a04fc3811012 0x22c1b2809f0592 0x2314388874b0d7a) (w 0x2545ed85db0e82 0x20d4045c3811012 0x19ec2b581ac812b 0x1d2c35e83cb05de)))))) (q (q (q (q (q (w 0x27e045880b1022 0x27c2ed850f1019 0x6cc2d28c390182 0xa14045880b08ca) (w 0x18242d780f10f62 0x22c40584650c16 0xe2a04fc0951012 0x13242fe811b02ca)) (q (w 0x13ac6a5811b88f2 0x202c3e78b030982 0x25440483f50116 0x27e40c809f0f26) (w 0x27a0b2c4cb04fd 0x2024045880b04be 0xd5c36b409f812a 0x20241fa80f301da))) (q (q (w 0x176a04fc09f012a 0x27c3ab89711b7e 0x2540788808813f 0xee413b88190ace) (w 0x254404808b1016 0x202a0d6c09f102e 0x2ba045c08b1986 0x2b41a885610992)) (q (w 0x2b637085d30f9e 0x20241fa809f102e 0x22c40c41b3812a 0x3dc429408b8366) (w 0x6b4293808b0f62 0x254404809f102e 0x344057842a8117 0x1b845be80f702ca)))) (q (q (q (w 0x2b204ac3f50f9e 0x330c40c409f87ea 0x1ec41c0880b013e 0xe044054095812a) (w 0x22c40a809501ae 0x34ac06f820e812b 0x2054010880f02fa 0x37c059409f8116)) (q (w 0x20640be82f8815b 0x27e0458815013e 0xbc059c46d09f5 0x27c03f863b08fe) (w 0x2b2017c08b102a 0x22c40a815f057e 0x1f7a04fc02f0f62 0x35e531876b0d7a))) (q (q (w 0x3de40b80951012 0x206407b81671ac1 0x27c27f863b0c72 0xbc3d8808b102a) (w 0x205415f8496813f 0x202406b88190116 0x1e4c40b8163012a 0x1ec404f847f0902)) (q (w 0x1444482402f805e 0x2b641758171136e 0x2054017880b000a 0x1af422b409f8116) (w 0x844078be30ed6 0x1a5c40c80051012 0xbec017880b012a 0x27e0458815013e))))) (q (q (q (q (w 0x20647098d930f61 0x36405687d90c6a 0x1234010880f0f9e 0x202c002809f0f26) (w 0x205404a8809005e 0x41c281402f8116 0x11fc46981b708da 0x27e2e78cf10c76)) (q (w 0x1e4a056c08b102a 0x1dac6c986bd0796 0x187417b84d717c6 0x254010880f0f9e) (w 0x22c40a802f0936 0x112204ac0ad1016 0x205404a88190c6a 0xafc3d840f78116))) (q (q (w 0x12243c984ed02e2 0x329a083c02f091a 0x1f6406c8413051a 0x3dc083813d0c0a) (w 0x202c04a88190c6a 0x22c40a8021015a 0xbec04288b6812b 0x205c017849b1032)) (q (w 0x14dc14c4085812a 0x173c2248085186a 0x254002880b102e 0x2062042c08b102a) (w 0x202c042863904b6 0x205c017849b000a 0x2054010880f012a 0x1892017c80d0116)))) (q (q (q (w 0x1cfc46d808585f6 0x22e2bf861d1852 0x21630e857f0109 0x2560178433100d) (w 0x64a056c21b1395 0x188410185ab0d8e 0x23841b640f7968a 0x4f62d78c38820f)) (q (w 0x1d020b2c4331029 0xcb440a85db00b2 0x19c51183710bbe 0x43c07685370dae) (w 0x15841ed80f30932 0x121423a88171a96 0xbc3e78451090e 0x81202cc181101a))) (q (q (w 0x952087c80d0a72 0x241420785dd1a56 0x294c1b1810f102a 0x32bc6b084fd101e) (w 0x288c3ee8d4b096e 0x3c407687b10dae 0x1641b58c4509be 0x1660798bf50302)) (q (w 0x43e0178165100d 0x1ec20c9c0591016 0x4bc02384d318e2 0x142e687cf136e) (w 0x6b412f8818835b 0x64e02c880b0326 0x18d416984cf1b15 0x203c0e1815b1032))))))) (q (q (q (q (q (q (w 0x246440a8021000a 0x4ec0ba895d012a 0x164405812702fe 0xb5c16940958326) (w 0xb4431685931886 0x70c1a487cf0c6a 0x64c02c880b000a 0x2c4c65886d68277)) (q (w 0x56c1308919150e 0xd24076813b1032 0x203c0e1847b091e 0x202c0178021000a) (w 0x51c04a819300b2 0x202c017880702ca 0x2e3a02cc0a100b2 0xdfc01785970aaa))) (q (q (w 0x14144a440958692 0x330424f84a715d2 0x236c0428731047a 0x1c0438286bd12f6) (w 0x141c40188110e16 0x2162bf880d0a72 0x20346df85390969 0x1c0c38880848277)) (q (w 0x206440e84dc810b 0xdb4406813b0466 0x10bc40a8021101e 0x201c02c88090302) (w 0x16440489f1005e 0x125a02cc02f100e 0xcfc09888191bd2 0xcb403683e706e2)))) (q (q (q (w 0x1c4c03784590ee6 0x1d743ab86bd13ea 0x84407841f0c16 0x11ac2b58517102a) (w 0x203421181e706da 0x1643c9802f100e 0x125c4fa8de882b7 0xc7430588190eba)) (q (w 0x203440888170ad6 0x1643c9802f100e 0x5960ad8021101e 0x37a43d889630509) (w 0x18ec22182cd1ad2 0x1e4c01788070c06 0x64e0ad880900b2 0x64c40b846b02c9))) (q (q (w 0x1643c9802f100e 0x2e64249812e82cb 0x8431a837d0b9a 0x134c17282288327) (w 0x18d40c984cf00f2 0x56c40480210f9e 0x164405802f000a 0xd14364872e800b)) (q (w 0x1dac01e83d30d7a 0x2f943a1830509d2 0x21405081710956 0x203440880051032) (w 0x56c4048021101e 0x5c4017880708be 0x59440580590f26 0x40a01ec10f000b))))) (q (q (q (q (w 0x8f4570857f076a 0x2044283808b0596 0x1af409d815b101a 0x25ec3a087110e96) (w 0x1d1c398873f11b6 0x35ea03cc005102a 0x165c1cd8d4b00ce 0x202425f8caf069e)) (q (w 0x265440b408582b6 0xf0404a408b901a 0x256002815b1012 0x12fc31b83250165) (w 0x614036833c8207 0x1ec468782611232 0x32bc23680f1049a 0x202c09d80590f26))) (q (q (w 0xbc0ad8809007a 0x282087c005102a 0x43c407807902c6 0x202402c87930bb6) (w 0x1440a813b02b6 0x205c235808a80f3 0x1643c9802f100e 0x259404a8010805f)) (q (w 0x176c3a088c5005e 0x1e440c84bf010a 0x1440a815b1012 0x1601e880b0276) (w 0x1cea008c4730425 0xf046fe402f896e 0x16631b8804807b 0x57c0be85d1062d)))) (q (q (q (w 0x5242fc861880f3 0x2741f28d81046a 0x58c15f40858146 0x375420986148117) (w 0x1ff457040958bee 0x184c57a8614813b 0x43e2f782508143 0x4ee1f982590f51)) (q (w 0x146c0108abb0155 0x21a40f388788293 0x5961a787f882b7 0x1dea0c9c9550f91) (w 0x23c1e741ad80de 0x6ce2ec8030811f 0x18420ddc9370c41 0x1052101c5f70c6e))) (q (q (w 0x80400241218242 0xe8c1cf83708403 0x32c01f8062841f 0x8d65b28afa8427) (w 0x213a034c0cb00d1 0x52065c0ed01e6 0x8e5f5810b0046 0x1202dc05b0009)) (q (w 0x182a016c02d0d06 0x7f4002425188ca 0x956076801483fb 0x158212cc95f19a5) (w 0xd441fa86e5015e 0x1e1c217877a815f 0x5ac3c6425b8efa 0x2bc215425f82e2)))))) (q (q (q (q (q (w 0x133c06840af87ea 0xdb4015427f8992 0x3e009800e8057 0x652009c5cd031d) (w 0x18e4208418f897e 0xa1620a8530832b 0x6da14cc53911b1 0x133c2cb41b78ba6)) (q (w 0x4be2e6812e8593 0x2d02165c55b18f1 0xc8405442cd8042 0x6662ad81988153) (w 0xe4a082c1830209 0x1564111418382ce 0xb462e9831a8447 0x2cfa0c4c1a10311))) (q (q (w 0xaec00242d384fa 0x1216bc5e70577 0x154c00240418082 0xbbe2a8800485cb) (w 0x1213ac2750009 0x1ac00241f383e6 0x1c6038800480d7 0x12032c0650009)) (q (w 0x73c00241b5836a 0x7460e88004839f 0x120e9c1d30009 0x7dc002429f853e) (w 0x7fe0ff800483ef 0x75a002c1fb0009 0x76c0dc41d783b6 0x7ee0ed85548373)))) (q (q (q (w 0x17920edc1db0545 0x1c41ba42a38576 0x176c291874085f3 0x75e12b81d685f7) (w 0xc1c0ab803500f9 0x225201ac0e102a6 0x2d4a03ec89f0042 0x31f20abc2f502d6)) (q (w 0xbd41378cf5124a 0xc6e1e984a8860b 0xba001c00306a5 0xe5443c402f897a) (w 0x16c00a431d90ee 0x9dc26c811a8643 0x46c13b8cd28237 0xb543a0433d8fca))) (q (q (w 0x3646e185288693 0xd46220888510f6 0xd4217dc54905f5 0xcf606c8999067a) (w 0xbd41a8c0f10f79 0x1f9c3a586bd0f6a 0xbd46e1884886a7 0xa7c1d0815f12da)) (q (w 0x1aac4aa435386a6 0x3c43a587bd06c7 0x2eec12c43658bb6 0x1c443e834f0592) (w 0x96629b854b0a7e 0x22d412c836506a5 0xbd4424433d867a 0xd9617a84ee86a7))))) (q (q (q (q (w 0xdae17a8d25145d 0xe84359815f13c9 0x374415980471182 0x8443e81c705ea) (w 0xdce1a8888310f6 0x288c17a815f0a21 0xaec17282e10e12 0xcf4441835106e6)) (q (w 0xc86032832086a3 0x67c08482d51a99 0x10e437a81c7148a 0x21f4283887f0802) (w 0x15ac29b80730042 0x220c17082e504de 0x34d41d94373867a 0x8ea1bac56b118a))) (q (q (w 0xdd43518d4d18d2 0x160c2c0806304f6 0x297c0cd81a5033e 0x15ac28381c7148a) (w 0xb941b9885b04de 0x1cc0d882e10a6e 0x21f443f883b008e 0xdce19e88830042)) (q (w 0xdd6206840b071d 0x9840a78b5f0eb9 0x69c0fe8201037e 0x216c1ba811d0336) (w 0xaec03882e51442 0x8443e883b0d06 0xcf44418373023b 0x26643cc414f90f6)))) (q (q (q (w 0x17dc31a848d01b2 0x53c23485cd0192 0x53e1a8833d1106 0x15c4169c69305a5) (w 0xcf6304860b0bde 0x283a1a8c2ed0311 0xdce0e382f51a4a 0x242448081291441)) (q (w 0x221417d887a8253 0x1c221c3c441070b 0x174c13b88c91812 0xe161c383f5070a) (w 0x31a45da835102b1 0x23045058351855a 0x71c13e86950d36 0x71c4dd887a870f))) (q (q (w 0x220c13e802110fa 0xb5443d4385870a 0xccc3bf806f0d6a 0xa5406f83730f7a) (w 0x4a4023887d0a6e 0xe2e144879f0042 0xfd4609820d19a5 0xe4e1378b94841b)) (q (w 0x1ef40b1820d10fa 0x1e7c1fa80f118d6 0x14a2106c28901be 0x1104442887b0a92) (w 0x37c1c58883041a 0x220a106c14f070a 0x1a221c2c0210a96 0x220c1c5c2f502c6)))))))) (q (q (q (q (q (q (q (w 0x3c43de83850042 0x1e7c0108883116a 0x1ef21c2c20d029e 0x21f42a180f10716) (w 0x314235844e8717 0x1e7c1c588b48747 0xe2e1c2820d029e 0x53c3cf80c51c01)) (q (w 0xe1443e820d10b6 0xeac3248d04876b 0x67c2c181c70582 0x3a4699832f0806) (w 0x1cc422c85150bea 0x1d443ab87590e26 0x21ec283856b0c16 0xa5429b846b04de))) (q (q (w 0xed402381b105c2 0xe1443e838b1106 0x1e7c43f820d10b6 0x3c445a41b1829e) (w 0x37a4170420d9106 0x1d744fa820d05ca 0x11ac20081b10c16 0x21ec2b5814f0f3e)) (q (w 0x221407880c8852b 0x37a064c401052a 0xb5453680b9143a 0x1d044fa8295918a) (w 0x21ec160c5db0e96 0x3c44418441110a 0xcbe3de80c910b6 0xcbc094c2e50251)))) (q (q (q (w 0x32442d81b1029e 0x220a064cdff0f7a 0x32443e80211b86 0x836010820c865f) (w 0x21ec19782c11109 0x220c10680f10882 0x1ef4064887d0042 0x1e7c6e189bc8193)) (q (w 0x8340948882841b 0x4a60a780c90362 0x1e7c0648c2310b5 0x26f2106c129029e) (w 0xb94170425984b2 0xcbc12c8882865f 0x6c40a7879f041a 0x47443d40c98192))) (q (q (w 0xdb408ec883065e 0x216c064886b116a 0xd22064c1b10252 0x4a642285db0172) (w 0xbdc29689b10565 0x324443874b0d56 0x1ed4177414f869e 0x1d2c35e82f7029e)) (q (w 0x3244438dc30bb6 0x42c0af8848829f 0x221a0d8c0db053e 0x6c2106c0c9108e) (w 0x53c43e820d16e6 0x221c6e185db05ee 0x144a0a7c7090192 0x91c65a8575024a))))) (q (q (q (q (w 0xacc10f85b10506 0x1aac38888c51926 0x1bc43a587410d7a 0x17b417b85db1a72) (w 0x11044428dc3024b 0x20ec43d814f10d6 0x53e064888710fe 0x220c010853910f9)) (q (w 0x21ea0d8c87b029e 0x21f406488871bb2 0x8360a788830042 0x8344c482e50bc9) (w 0x53c44188850b9a 0x87e17282d6841b 0x7fe0df826103fd 0x476106814f0239))) (q (q (w 0x472123c63f0451 0x6c410685ed0b7e 0x53c441802110fa 0x5da08ec0c9110e) (w 0x18820a7c0db036a 0x19c38441b192ce 0x3246fc420d823a 0x302c441802110fa)) (q (w 0x96643d820d10d6 0x19f2092c5490249 0x2d5c0f084251706 0x1dfa141c1c70a7a) (w 0x21f4141826d00da 0x221409288830042 0x21fc41d887b04b2 0x47402780c9110e)))) (q (q (q (w 0x474038820d10d6 0x496032810a823b 0x93e100824f03f9 0x30a12cc2e51441) (w 0x282136c541038e 0x2861858c43058a 0x2442b839f1635 0xe6c0788aed09f6)) (q (w 0x12fc09180110aca 0x9742fb80a08013 0x54c25f861f12ca 0x1594003810308ee) (w 0x131406840a1844e 0x67c0ce4123840e 0x13fc238846c82a7 0x97626180d0844f))) (q (q (w 0x8aa113c2270a01 0xa0e07e82270986 0x412162c0650029 0x42a082c637090e) (w 0x1cc0c080f3058a 0xf7c06842c5853e 0xbd43dc42d787ca 0x1aac078830b91aa)) (q (w 0x366a1a4c5db0e96 0x10cc064438584e6 0x28631b80a08717 0x1aac05080f10325) (w 0x1f020c9c5db0e96 0x3c446a824305ea 0x30e435588c5164a 0x1d2c3a0873f0aba)))))) (q (q (q (q (q (w 0x2fc06384050816 0x64c13e88450bb6 0x64e1c5828b0016 0x64c42f853f0691) (w 0x96a1a4c8b50327 0x37a410283cd020a 0xc9423689870f76 0x176c3a589f50bb2)) (q (w 0x21b2082c637085e 0x10bc08283550096 0xfc429f85db0e82 0x33e2082c1930692) (w 0xf2c1488a171246 0x11b44c3830a873f 0x1d2c3558637064a 0x22f43cd430b8bb6))) (q (q (w 0x9cc327877b0176 0x2184399872f04c2 0x272c00e86bd1066 0xed62ed874b13ea) (w 0x29b430585ef0611 0xc2617685e10ad6 0xc341848d6710b9 0x235447e81cd076a)) (q (w 0x25544e5801d11c6 0xc2c433827d0de6 0x27d446287310692 0x1d2c3a087470d56) (w 0x217c41988610bb6 0x41442f853f020a 0x1e8445987be820b 0x1ba45838bb08613)))) (q (q (q (w 0x8f460084090662 0x1f0211ec56b08b2 0x57c184823d06a6 0xa7c1d080f1058a) (w 0x1c443a586bd01da 0x1cfc4bd8741118a 0xe2c05080930bb6 0x22cc3dd423d820a)) (q (w 0xdbc23685b9130e 0x176431b85f7064a 0x176454585b8858b 0x38e0c080e28613) (w 0xb141aa856b0611 0xa7c071842f10da 0x23143a586bd00e2 0xdba162c5db0e82))) (q (q (w 0x8f4162430d8bee 0x8f614581050716 0xc0a1a4c53f0829 0x8fc14f814f00d2) (w 0xe82034c105054a 0x36bc3bd829f02fe 0x1cc403488670ad6 0x41442e85db0e8e)) (q (w 0x8f442d885f0a7e 0x3c44de87b880d3 0x217c29f80690f36 0x8143bd4069847a) (w 0xe8407881850f72 0x217c29f8105053e 0x1a645a8069047a 0xdbe038829f01c5))))) (q (q (q (q (w 0x120a1dac10500d2 0x2dc442f43b982fa 0xee43dc83b50f36 0x8f4082829f00d2) (w 0x7f4026824e80d3 0x2631b8008809b 0x2eec164895f01a1 0x4161a782ef00e2)) (q (w 0x1d41fe80490651 0x126657834f02ca 0x8f60c0846d0a05 0x18dc5e68011064a) (w 0x12c61b8355079a 0x176c3a5874113ea 0x12413e886d0a8a 0x10bc003806905de))) (q (q (w 0x3ac19040118716 0xbbc024404b8216 0x15614380548093 0xe2c03480070091) (w 0x21b42a282c48093 0xe2c21780110092 0x12608280688023 0x2b1418540eb916a)) (q (w 0x1b02162c01101d6 0x23543058109072e 0x1d0437f86ab118a 0x176c2b58d670e96) (w 0x272c00e885d158a 0x219c13e88610de6 0x1d0456285da8617 0x44162830b12c6)))) (q (q (q (w 0xbd45628c54858b 0xdbc1dc85b90f72 0xb142ec8049053e 0x2e7a008c01101d6) (w 0x3c43e040498852 0x2b7c17587b481d7 0x2dac3a542c58c6e 0x64c1f885430bb6)) (q (w 0x70c30c41938022 0xc2e1b18d428387 0x443f383630e95 0xe5e07887c88643) (w 0xe8c4508a230f19 0xc841cb81db01e2 0x64c2ec80090736 0x442a5838b09be))) (q (q (w 0x131c1b187ba8013 0x176c3a586bd058a 0x64e008842f0a96 0xc04176896111f9) (w 0x31c3a587490d56 0xd5442287e7017e 0x21c441b854b0326 0x44004842f0716)) (q (w 0xec65183448013 0x2d844dc898d0b6a 0x33fc0e3819f0a0e 0x152c3e087bf02b2) (w 0x4fa01dc26f12f6 0x672063c0e11546 0x38617a88731a76 0x1cc43a586ab0d7a))))))) (q (q (q (q (q (q (w 0x3cc00a80170e8e 0x442a585db01da 0x19c6bd80d08327 0xe6c1a78caf0592) (w 0x1cfc211803a858b 0x176c3a586850d56 0xb1407887c30a96 0xee0c9838b0022)) (q (w 0x3420c9c6370619 0x9341cd8bbb066e 0x16f2126c34f0592 0xbb4436824b033e) (w 0x21c441b87b5021e 0x1cc43a088c50e22 0x176c3a586bd0e8e 0xd54008842f0a96))) (q (q (w 0x63c28041938326 0x18dc1928a6908da 0x9bc2a587328497 0xec0c9838a858b) (w 0x15ac43640098012 0x92c1aa80090612 0xec217826f00f2 0x1d04462874b0d7a)) (q (w 0x441c5854b0bb6 0xee1db84f88013 0x3cc00a801701c1 0x1af407680f10f72) (w 0x1d1c398874b0d56 0x1e600880090fce 0x19c46f240e1916a 0x261c3dc899d0f36)))) (q (q (q (w 0x18dc137832508da 0x384004854b10ce 0x3a40cc41938022 0xec421d43098bea) (w 0x42c03388e2861b 0x19e37981db0172 0xee1d7803b068d 0x15c46fa81ad08dd)) (q (w 0xfbc304860708a2 0xc3401d84270b5a 0x137c30e81c7038a 0x1bec17a87b9098e) (w 0x33e436786c90212 0x2cc41ec403b90c2 0x6bc02880e90b52 0x78400c864f0446))) (q (q (w 0x1b6c01d8c6903be 0x21840848cf90cf2 0xbcc17684df1066 0x16a4461860a8077) (w 0x5f4033803b0ae6 0x176417a87b9098e 0x1a1435586bd0a96 0x2314388874b13ea)) (q (w 0x1cc439f86eb0e82 0x3840c987e70e8e 0x2403c88590022 0x243c287e68013) (w 0x26008826f0022 0x37c2008c1091909 0x3cc0de403b84fa 0x19e1d480df0c1e))))) (q (q (q (q (w 0x1c372827f015d 0x5406e84f480f3 0xfd463982cf01da 0x9dc1be80d1066a) (w 0x1e42ec86430012 0x2459480090702 0x1f244de87a8815f 0x42612f835281c3)) (q (w 0xfd40c9c0df18d5 0x1b9407041ad8512 0x34426980090976 0x38605784cf0992) (w 0x133c26484bb01a1 0x4220d7c009015e 0x4260d780af09a6 0x4240d7c1050515))) (q (q (w 0x38409487be8213 0x134c0048109035e 0x97a070c2c5015e 0x134c00480e10976) (w 0x2bc26784c901a2 0x384144819281c3 0x1324068800907ea 0x12fc06480af099e)) (q (w 0x156c26d40af815e 0x25fc2f240c98abe 0x3862e682e51212 0x28bc0e6800d13c1) (w 0x1b4c18986b31182 0x5ac13e845b08a6 0x102c4f0400d85ea 0x3c43e3816b05ea)))) (q (q (q (w 0xa8a070c27d01c2 0x64e2e6810985ca 0x1f1a08fc40b023d 0x6f60b581af81e2) (w 0x3860708193023e 0x226205ac5c30169 0x289c4324105820a 0x1e4456411f81c2)) (q (w 0x97e07887b88447 0x2504084427782d6 0x2c9a070c0e1023e 0x88c66187c71812) (w 0x42643283f51282 0x422066c0cd0605 0x38422887a708be 0x1c269812e81c3))) (q (q (w 0x3860c980e08213 0xd9208fc2bb04b1 0x46c39d89990172 0x330c0b588ad1606) (w 0x1f1a08dc00707ea 0x21943d3811b01ea 0x384455845d08ca 0xcd413f863e81eb)) (q (w 0xc9c02e82e51202 0x46e00384df08a2 0x46c22e8277057d 0x97a0c9c0e101ea) (w 0x3d40c9811b08ba 0x7fc2d3419381c2 0x16043908735152a 0x1f24006815707a6)))))) (q (q (q (q (q (w 0x1c444880f10a72 0x226c45188511456 0xb9408d88670042 0x3607a80e10326) (w 0x3860d186e305bd 0x1e8207ac0d90f45 0x2e407a80e101b2 0x8402e8953065a)) (q (w 0x46c638825e8237 0x114422e8465111a 0x3024066411b801a 0x250443283f5083a) (w 0x55e08d88ab08a2 0x64e3c3872d1b5d 0x31f20abc40b02ad 0x7fe187826f0d6a))) (q (q (w 0x340ab81af111e 0x8409380f482af 0x1e8c0b882808447 0xcb444485470446) (w 0x84137805d12a6 0x1f040ff88888447 0x3aa0ffc0210212 0x102c0ff889d1986)) (q (w 0x3422882230156 0x55c010811b1136 0x68c14d8c0083ff 0x15a45b4885d02d6) (w 0x1c43488d7025e 0x2e44a9826d025f 0x114405c895310ce 0x7fc0ab811b001a)))) (q (q (q (w 0x9bc3f588908347 0x17dc31a82d08447 0x384449427787ea 0x174196827701c3) (w 0x1144111826d025e 0x303c0668952825f 0x68c09740cd87ea 0x7fc0ab811b001a)) (q (w 0x68e2058db4825f 0x1efa13bc305072d 0x42618288930212 0x9da13fc0f10f95) (w 0x9b422881a30212 0x55c08d800d025e 0x17c43e400d83fe 0x9b44a288688213))) (q (q (w 0x4240b4885b0302 0x2f1c42d411b8042 0x114408d82bb02d2 0x12fc059411b801a) (w 0x1fba059c639032a 0x34ac434812f8c72 0x5a4055885b0302 0x34228811b08d2)) (q (w 0x55e006820c8237 0x55c31d84430479 0x2d64189416988a2 0x7142038322832b) (w 0x9f41b583011be6 0x1f04341826f05fa 0x842f680f10b8e 0x71c1b541a38016))))) (q (q (q (q (w 0x4bc44e87cb03ff 0x11440c081a301e2 0x5a4234811b0042 0x5208dc157001a) (w 0x288c079812f99e6 0x46c0c082bb00e2 0x9b4055411b82ae 0x3820abc11d0702)) (q (w 0x1744a9832d0172 0x840ab8869113a 0x21a202ec11d0166 0x11a406680ab1a56) (w 0x2cc02e82bb178e 0x9b4708405d823a 0x28bc13f40cd8042 0x71c6f486951182))) (q (q (w 0x8406687ab113a 0x2ce228820d0166 0x11a4235802d0f41 0x83405982bb178e) (w 0x34228811b00ba 0x2ce1c0886480bb 0x3c401787250195 0x33602e800d1106)) (q (w 0x30b43c381670a21 0x3c43e380cd05ea 0x3402e888308a2 0x22ac23580b2819b) (w 0x1e9c09980b281c3 0x3402e8883019a 0x22b408180e08167 0x220c06687a70166)))) (q (q (q (w 0x36228800d00ba 0x169a02ec57f0375 0xb942f340b384ce 0x3862c386d8819b) (w 0xde2081c0650195 0x1c10b411b89e6 0x55e00382da8267 0xca20b4c0070e99)) (q (w 0x1c08b41a3800e 0x6ee0038d92822f 0xc1a106c0071b1d 0x1c21a4217800e) (w 0x876003821c847b 0xe42133c00705cd 0x1c01a4277800e 0xd625581ae800f))) (q (q (w 0xa0670186b30065 0x1f1c2b589fb1165 0x22b403c80f11156 0x1e6006888f0502) (w 0x21940628365035d 0x220c3d3817100f2 0x31633a888e80f3 0xa6e21b86bf0d15)) (q (w 0x1ad407888b30f8d 0xe044328de912c6 0x31b203cc7a700f2 0x31bc3e342a385ea) (w 0xb16441827d01e2 0x37d43c381671475 0x1c94460802f0d66 0x18f424380cb1926))))))))) (q (q (q (q (q (q (q (q (w 0x9f40c08595115a 0xb1407887c705ea 0x158c447402f80f2 0x28445582af0d46) (w 0x9f41c08865005e 0x3c43e382f51132 0x75c5674079858a 0xb3e0b5821483af)) (q (w 0x32bc236824d005d 0x2b52017c079058a 0xc043f14079875a 0x17c6f5424d85ee) (w 0xe0442f824d1136 0x17e1378021113a 0x8431c84470bc5 0x2a9c17e8a9a849b))) (q (q (w 0x222444987bf0bda 0x4c0788021005a 0x17942e680cd0c7e 0xbe2009c2bb05ca) (w 0x136196819b009a 0x15ac03884591802 0x11a463887c8819b 0xb942f280f10b9a)) (q (w 0x31c43df42c58576 0x3343d687c085a3 0x1d743ab86bd0e26 0xb46168856b0c16) (w 0x21ec066856b149d 0x3c416282d110fa 0xaec1728013049a 0x12ac16740138042)))) (q (q (q (w 0x93607887c1019b 0x151c44e805f10fa 0x8444480210026 0x224c680894c80bf) (w 0x17c162c26d038e 0x17e006802f0026 0x3c42f886470f81 0x2224341889b0142)) (q (w 0x1efa167c61d0042 0x381c07882cf03fe 0x3402f8013059e 0x12bc04e400d805e) (w 0x1082009c5ed0682 0x11b40ec402f8b6e 0x27632d831880bf 0x3e621e8cf301f1))) (q (q (w 0x1e9c24680d90fa9 0x22b426f86410502 0xdb445589411026 0x6520ecc00d10ea) (w 0x7642f68d9109ca 0x21d445684a305ee 0x359c67c41d9801a 0x1a4c35a89630a22)) (q (w 0x127413e81711672 0xbbc44c42cf8942 0x66c05d80050476 0x69c29c81988337) (w 0x9f44b4809d0412 0x19745a0419985da 0xce406e8da109ea 0x1e1c0bd8d7d19d2))))) (q (q (q (q (w 0xbac0cc826104e6 0xb3c270856d0a22 0x227c426849b0942 0x3443a81d909be) (w 0x197c02b40dd911e 0x4b404c80370c8a 0xa4427480bb012e 0x6a44b186650e0e)) (q (w 0x25a435a86b90d76 0x9f413983d70632 0x15e6748d7c806f 0x25e0bd8da10cba) (w 0x7cc32e8ce10005 0x2e43b7820d1afa 0xc6435a89630522 0x9f4006809704c2))) (q (q (w 0x1e1c0bd8071028e 0x6fc130819a812f 0xc644e58291142e 0x1aac4fa8b5f0796) (w 0x2c1c128875d0d7a 0x25c45584650ad6 0x227c42680dd006e 0x25e038888f04fa)) (q (w 0xbac3188ca51b95 0x1cec6be85110672 0x12ec1f5864319fa 0x1c404b87a70376) (w 0x22aa04bc1d909be 0x31434187a70376 0x1f1a04bc88f012e 0x25e13e80970546)))) (q (q (q (w 0x26607788970215 0x1cec6be83390789 0x1e9c3e384bb07d6 0x5cc0b8816b0f0e) (w 0xcf204bc1d9012e 0x2192062c3191366 0x3443a8097085a 0x304407e873a812f)) (q (w 0x21206ec17d040e 0x98413987870112 0x33a405c88971be6 0x18f44a0847f041a) (w 0x1f1c0be840101ba 0x25c44187a70116 0xe9c1b64085915a 0x22b4038808510ca))) (q (q (w 0x2263d3800d10ea 0x15e04580570f8d 0xce46d081f306f1 0x42c0378d7d0f0e) (w 0x3bc3ae88970d7a 0x114445c84f30c16 0xa0c447856b00ae 0x5f41cc88ab00e2)) (q (w 0x220c3d3808b0f8e 0x223a02bc0970112 0x15c432890d0ad6 0x5f404483991156) (w 0x220c3d3808b0f8e 0xafa02bc27d012e 0x12ec67d85f30526 0xcaa044c0971106)))))) (q (q (q (q (q (w 0x12cc21c8ad30d96 0x1dac6b38089115a 0x255435186ab12c6 0x78c4478d7d0f8e) (w 0x220c43a889f10ca 0x226006827d012e 0x37658f89271925 0x57401382e30121)) (q (w 0x554616873b022a 0x25c4418181021a 0x1134205860a804f 0x16346e64091918a) (w 0x1bcc1ba889905de 0x3fc305875d13ea 0x6fc175802708a2 0x24435182b1055e))) (q (q (w 0x3bc06e88ad098e 0x220c447856b1afa 0xdb40f3827d012e 0x3443a80570112) (w 0x182c03c8608804f 0x33ec616845101fe 0x99445680a500f6 0xc4453183e704c2)) (q (w 0x2314359876b0f0e 0x1a8c46086ab02ce 0x1f1c4aa82f5057e 0x1c4044836d004e) (w 0x21d442680570302 0x9e04b8883001a 0x204a02bc16301ad 0x2234013407988fe)))) (q (q (q (w 0x2e9c1b480848113 0x11b404488ab1026 0x220c006817d09fa 0x2463d3894b012e) (w 0x6542d78143111d 0x242052c16105fa 0x246013878704e2 0x9244b181f1111d)) (q (w 0x5b418c88130d6a 0x34b41f085030c7a 0x25c441800d02fa 0x35e013878704e2) (w 0x126c06b80a50f8d 0x1e1c13888ad0122 0x1d72048c7a7004e 0x22ac2f6860907ee))) (q (q (w 0x1e9c048845100f2 0x25c4418027001a 0x142203cc787115a 0x220c0c0802703b6) (w 0x76c13b4091812e 0x22ac1b688131282 0x25c441800d10ea 0x2443e340a5804e)) (q (w 0x21d445680a50ee2 0x1e603c8091801a 0x1b400680851025 0x2234455407980f2) (w 0x2440138079010b 0x5f41cc808480f3 0x9c03c80971106 0x9c138894b010b))))) (q (q (q (q (w 0x22aa048c7a70f0e 0x2440c283990112 0x1e604b80791106 0x2143e38167057d) (w 0x4d456640898f0e 0x1e40c0802703b6 0x22403680971106 0x262013c0850f8e)) (q (w 0x1e60bd806b0576 0x272042c00d0061 0xf542b6820104c2 0xb3c15d82e500e2) (w 0xa444982c50a72 0xdb4251889d114e 0x2272044c0210016 0x24601380210502))) (q (q (w 0x21a43e580790f15 0xbdc546803280f3 0xdc44940338afe 0x9c045803300f2) (w 0xdb404882c50016 0x5c404280270112 0xd545158258806f 0xd4203cc2e51212)) (q (w 0x24242bc8889038e 0x1cc4448827d0042 0x1adc35c88c10d02 0x1e433a89a10d66) (w 0xdc0b8800d004e 0xe3c026835e806f 0x217c15d807110ba 0xb942328021023e)))) (q (q (q (w 0x2bea026c42d004e 0x84444854116da 0x16ac2f785710ab2 0x1ad44bd88c50c12) (w 0x268405d80c10d66 0x1342c485990d06 0x9c042803708ca 0x9a43d5403782e2)) (q (w 0x343ce87a100f2 0x381401380210f46 0x9c01087a30f42 0x10b43cd404d84fa) (w 0x13dc17282bb1442 0x9c006879d009a 0x87a01bc11d006e 0x1e6013804d8c76))) (q (q (w 0x9f40e389bb1229 0x3403c809f050a 0xdc26f84690042 0x34ac4494079804e) (w 0x2260108888810b 0x2240428639043d 0xdc048c027005a 0x35bc141409780f2)) (q (w 0x222404281ff0c72 0xdc01380210d06 0x37a201bc09700f2 0x2174444888b070e) (w 0xdc01380210d06 0x25a01bc09700f2 0xde01b807909ee 0x334203cc3dd01a1))))))) (q (q (q (q (q (q (w 0x9f417b8c930d4a 0x47c01340978afe 0x6ec5c887c08133 0x1f6431a889d0042) (w 0x49c013802101ea 0xdc246811d04de 0x36431a87d8813f 0x27c01b848d058a)) (q (w 0x3401381b30132 0x27c111889a813f 0x27e01380210132 0xa1404b89b702b5) (w 0x6cc1b688670042 0x25e01382bb001a 0x25c1c389ff1229 0x219c142885b10c2))) (q (q (w 0x6cc1b68021013e 0x234a04bc00d004e 0x56a04fc07f01b2 0x604026826d0466) (w 0x137c03f8109013e 0x9c010800d012e 0x7ac3ae4097806e 0x11842ab409f867a)) (q (w 0x264406282ed05e6 0x294272809e814b 0x9f40e383870076 0x3441d6803b84de) (w 0x36425d81e51116 0x47400585cf006e 0x26404b86831112 0x9da04cc0270042)))) (q (q (q (w 0x21204fc5cf0576 0xb444481810466 0x26401380970042 0x288c471402d806e) (w 0x2163dc81750576 0xf4c2c083411271 0x31c404285410076 0x9c010885f10c2)) (q (w 0x2c04b802d006e 0xc4216800d0062 0x24401dc00d023a 0x16042924085812e) (w 0xcf2048cb6d05a6 0x43c048837b08ce 0x2fc16387210eba 0x37c414786f30342))) (q (q (w 0x150413e81c7070e 0x604119889d114e 0x2c018807710ba 0x34042826f0d06) (w 0x25c01b80270042 0x226a006c03b005a 0x5443ce4027882a 0x136c453402d8f52)) (q (w 0x21ba01bc55f0ab6 0x1f2a01dc89d015e 0x221a03bc7bb015e 0x321a042c86b015e) (w 0x4243d14091815a 0x143435640979136 0x1d2c4fa8741051e 0x2961eb80b28133))))) (q (q (q (q (w 0x32bc056c46d16c5 0x224c057886c8167 0x30ec2c683f8817f 0x17e1f5805e8183) (w 0x224203cc3e300f1 0xac43840c593fe 0x35e004815a8057 0x3dc31285ab01a9)) (q (w 0x32617b80c909b6 0x2bc443838110d1 0x4e4146809481ab 0x11b427d818f0492) (w 0xc9431b824b046e 0xd7443c82031242 0x35c22081510ba6 0x48a04ac00d01aa))) (q (q (w 0x1e7206cc22701fa 0x21a206ec7ab015e 0x4f430440f58012 0x46406840f7918a) (w 0x9240aa802f06c2 0x1efc3d081790902 0x3f604880c8805f 0x15ac16a80b90899)) (q (w 0x426218800c8173 0x29666a80a51291 0x370c43680710165 0x2ce00685450a6e) (w 0x2cc00685451111 0x43e423800c8167 0x2b603882ef0159 0x3401d80b3021d)))) (q (q (q (w 0x466094800c822b 0xd742e980fb1505 0x21dc31b85f7100a 0x21e4004886d0232) (w 0x2cc08e800d021e 0x2b665780ac8167 0x2ce08e80b3022a 0x1efc28783590c0d)) (q (w 0x176431e80d881f7 0x4560be800d0c3a 0x16742ed80fb1395 0x17b43b88061022a) (w 0x340598151023a 0x2b0c108406185ee 0x340a882f700c2 0x2b1408740618166))) (q (q (w 0x34059842f00c2 0x33a419c811a80c3 0x5f406cc0d90676 0x8aa07dc0710a6e) (w 0x12ec3c08df519c2 0xafc15b81670902 0x1c407d87bf0116 0x3d429b85451582)) (q (w 0x362045c00d085e 0x3660be807105de 0x3d207dc1c90019 0x474217806101b2) (w 0x1f2206cc00d0166 0x1d5406c87bf0172 0x176c3a587410d56 0x3d40a8827d0116)))))) (q (q (q (q (q (w 0x474006842f00c2 0x74c3c740618166 0xfc414581288117 0x340598423004e) (w 0x952030c0611112 0xd3c07982f90672 0x10c403040b985de 0x138c1c640d9801a)) (q (w 0x1eba08ac5a30a1e 0x21e406081e919d2 0x1bf41e540c1828e 0x26f2060c0c105d6) (w 0x18406080770a8a 0x21b4177800d0a36 0x30ec1b040c18172 0x37425d85fb0b8a))) (q (q (w 0x21e4177800d0182 0x151409440c18172 0x3443680c110ee 0x146c03084310172) (w 0xf41d240c1801a 0x30542e283610346 0xb425d85fb095a 0x176a01ec00d10ee)) (q (w 0x166c2ce828f022a 0x1844368281007a 0x2e4006827d0a36 0x10c406082f705de) (w 0xf628d8061001a 0x306004843310d1 0x1fd42ed84331589 0x18401e80c0822b)))) (q (q (q (w 0x18408a800d0a36 0xf6006803d0a36 0x90a017c295005d 0x2c09580f7164a) (w 0x3442280bb118a 0xc4c10d823a8183 0xbc05d80c10e66 0x25544e58b1d003a)) (q (w 0x1af435589f5118a 0x3ec422874b0e82 0x36413e800b0bb6 0x474145800d02a2) (w 0x76006803d0212 0x1ea44228a1704c5 0x1f24084811d00be 0x1aac4fa89551ace))) (q (q (w 0x22bc44885db0e96 0x36400e88ef0056 0x54413e803d0016 0x14ec094402b801a) (w 0xf4015803b017e 0x2c1cf402f801a 0xd4a02fc27d1ace 0x6ec3dd80c182d6)) (q (w 0x21dc04a805f005a 0x1af44388401005e 0x1d2c3558bb713ea 0x9f405f853b0bb6) (w 0x3401e802b0076 0x74477810e8057 0x340a8802b007a 0x2641dd80a8803b))))) (q (q (q (q (w 0x211469c86f10aea 0x21b429d85db072a 0x21c4200827d05ee 0x21bc015800d0bda) (w 0x322017c03d003a 0x1af429d80910afe 0x1aac122897b13ea 0x9f439f88db0e96)) (q (w 0x4843a3886f0056 0x74017887710da 0xef200ec03d001a 0x3401e801d00d2) (w 0x42469580608057 0x14fc087402f8056 0x3401e802f004e 0x10cc08e40278056))) (q (q (w 0x21e4695886e8057 0x74006803d00d2 0x236c07e402f804e 0x1cfc35e89f512f6) (w 0x30c2ed81cb0e96 0x1a443c83490afe 0xd5401e802710de 0x76006801d005e)) (q (w 0x32013c30b0019 0x3c403b402f8866 0x108c006810f004e 0x3201dc01d004f) (w 0x30c442f405f8a7e 0xf4017805f1136 0xbe01d8281003a 0xec02fc53f0165)))) (q (q (q (w 0xbc00e8423001a 0x74211805e805f 0x14740c5405f801a 0x744d28cc301d6) (w 0x17c017803b007a 0x14fc44e402f8076 0x2bc01e803b005e 0x9a00ec00d003a)) (q (w 0x9e00e800d0a96 0xbe013857b0039 0x7401781510189 0x176c3a589f5001a) (w 0x27d4017403b801a 0x342ed81090e96 0x940cb87a0805f 0x22845f5810b002a))) (q (q (w 0x272c0c480a70176 0x3ec17d82f305da 0x1aac18087550de6 0x742ed874b13ea) (w 0x76c13e811d001a 0x176c3a088c50792 0x3401d801d0bb2 0x43c1e34025805e)) (q (w 0x3401380250012 0x9e218811c804b 0x74006854b0049 0xc5c1e88052801b) (w 0x137c30e82f70c82 0x15fc296401d801a 0x1764137801c804b 0x1af42cf401d82a2)))))))) (q (q (q (q (q (q (w 0x230423e402f8e96 0xabc0e088628077 0x34c031403d8566 0xf201fc00d007e) (w 0x34123403d8432 0x17e006829e80a7 0x18600a8065049d 0x73c0ab80550265)) (q (w 0x16c10081fd045a 0x7440ab4055801a 0x184032814f03fa 0x341098055002a) (w 0x16e0b887a280ab 0x18617a816b0a3d 0x3422280730045 0x1961b681b280c7))) (q (q (w 0x5da034c00d027d 0x3406d4091801a 0x26600680e6812b 0x8fa053c00d0355) (w 0x3414440a9801a 0x2ee00682868167 0xa92061c00d0541 0x3415340c5801a)) (q (w 0x34e00684188193 0xae206cc00d0569 0x3449f40db801a 0x3ae006895881cf) (w 0xb8207bc00d1351 0x3415e40fb801a 0x42600682d881fb 0xb72087c00d02ad)))) (q (q (q (w 0x341744115801a 0x46e00683568233 0xe0a090c00d06b5 0x341144123801a) (w 0x4a6006839c824f 0xefa095c00d0751 0x341e8412d801a 0x4e6006843e826b)) (q (w 0x33a08bc00d022d 0x344a340cf801a 0x39600680e4827b 0x7ba09fc00d07fd) (w 0x3422a4143801a 0x37e00680de82ab 0x16120a2c00d0289 0x340494157801a))) (q (q (w 0x56e00682788127 0x12520aec00d0741 0x342254161801a 0x5e6006849082ef) (w 0x125a0c4c00d04cd 0x34023418b801a 0x63e0068332808f 0xf0a039c00d00e5)) (q (w 0x340da4195801a 0x1060068040832f 0xdba0a7c00d029d 0x340714199801a) (w 0x66e006832e81c7 0x1a0d0c00d0771 0x340634007801a 0x460068010818f))))) (q (q (q (q (w 0x6b2033c00d00cd 0x11c5e3400d801a 0xee0e3803a8347 0x2852091c1230675) (w 0x324a0d3c46b02c6 0x11a445541a99182 0x44608882388357 0x7046b685af1355)) (q (w 0x6b646d88c105ee 0x1f9c3a586bd0f69 0x72602f81a0836b 0x19440941cf8f8e) (w 0x170405541d186aa 0x3d443241d38bb2 0x76e042888283b3 0x78e43a800910f1))) (q (q (w 0x38e02f810301c5 0xc5a081c16d1475 0xdb20b6c2f502c6 0x10b408e41e78a66) (w 0x7be45a886483d7 0x35e1aa80d703a1 0x3cc07681290029 0x4a609480ca83e3)) (q (w 0x1d2c35584ab052d 0x7ce2ed873f11b6 0x7c44328ac504be 0x7448b887683ff) (w 0x48c10680eb08a2 0x1eec0bd80df10da 0x1df43a088c503e6 0x176c3a586bd1b3a)))) (q (q (q (w 0x21d417b886d0a8a 0x7608e81ff10b2 0x7e46ce40eb8056 0x5ee17b817f0f0e) (w 0x7ce02f814f0195 0xbbc079860d0009 0x247c13a8899037e 0x24c0f9810f0066)) (q (w 0x5ec3d38187034e 0x33402f807102ba 0x6f444787c70956 0x802002c0f11106) (w 0x5ec0cb80f10136 0xd3c01a8b8106ee 0x17c038889902ba 0x1429b8af10a72))) (q (q (w 0x74441888f0802 0x7420087e901d6 0x2640cb8090800b 0x1200ec155002a) (w 0x8d415940338336 0xd60e3842b067e 0x2662bf81c7026d 0x14dc04c824d1111)) (q (w 0x14019802101f6 0x142ec8031023a 0xce0ba8122800b 0x6e204dc43110c9) (w 0x10742e4815b0212 0x44c33140cd99d2 0x1f1c0a6814b010e 0x2ba41c28787031e)))))) (q (q (q (q (q (w 0x19dc38e87310532 0x72c3b587650ece 0x15fc6668be3039a 0xbdc00584a30a72) (w 0x342043c171113e 0x1e46708da3066a 0x1540cb8d7d030e 0x42c043889905de)) (q (w 0xbfc1b6811900e2 0x187432081b701be 0x54402f81770f4e 0x85202ac0050126) (w 0x4d42a387a702e2 0x24c17f805502a2 0x187432080050946 0x156002836d0136))) (q (q (w 0x1e644782a91121 0x15ac25182f70719 0x15602a800505fe 0x21e211842d03dd) (w 0x2224023819104b1 0x47c02a409b8042 0x376402d821481d7 0x39404d80eb0a8e)) (q (w 0x8400284a30126 0x49c02a405b80aa 0x187402d86030c7e 0x65c6e48ae080b7) (w 0x6fc3b281fd0e3a 0xbdc3768be300e2 0xb9415d885d0946 0x1542ec80650156)))) (q (q (q (w 0x64402d80050846 0x128c21180650156 0x16c02a85d9000a 0x18fc10f80548137) (w 0x3ae30e809b0c06 0x154002842d03a5 0x3ac04d85ed00b6 0x5f40254005823a)) (q (w 0x9dc3d080570f7e 0x37c00280b300be 0x15e0c0806280ab 0x219450a84510255) (w 0x1f1c3d381a702c6 0x16e00280f101c6 0x9da031c89702d1 0x664002409b8166))) (q (q (w 0x5f406f804a81d7 0x1a411881b88097 0x5140c680b5018e 0x2a402f80730302) (w 0x24c0028487018a 0x33c02b800480d3 0x2b202bc09300d2 0x1af404b80698f6a)) (q (w 0x15142ed874b004a 0x15c3d0879d0f4e 0x15e17e800509be 0x25e0cf856f0a31) (w 0xcb404b81110535 0x32bc6dd846d06e2 0xc444c8b0901da 0x25c401b85db111e))))) (q (w 0x25ec46d81ad0e22 0x26435986b50d6e 0xde578826f02da 0x1426f861d00be) (w 0xb580ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1769950938648330244),(1,8560325195777566638213),(2,1835135),(3,1148522919011524741),(4,17114497145),(5,67),(6,14430150861),(7,119860929085644),(8,3911160138226731360260),(9,4686036001307274960975),(10,9798992004),(14,959370087072055336),(16,2040039),(17,828753051884093586),(18,25301082215),(19,15033376855),(20,139649050722388),(21,15033376853),(22,7896165816038547464220),(23,25300377631),(24,14362280022),(25,12349333661),(26,549710364953614070324035829801),(27,5152346125593773095009411074875421),(29,15237479035874883125289),(30,14906365422556672409641),(31,1098995419416133779),(32,11611185192),(33,127557309071495),(35,2039993),(36,1004420928162111621),(37,1013427026496053288),(38,139104932864040),(41,139654890201312),(42,7858885001279133376552),(43,9150157085888106192924),(44,1148557008301629588),(45,9150553404307200213032),(46,38387896264764402701041726),(47,1515560),(48,56631358726175),(49,139103322153094),(50,136903559970901),(51,1157564206885281976),(52,1441278889452822590),(53,9731907624),(55,21475074065),(56,1122344),(57,1286293),(58,1044958823239434373),(59,711638018477965342),(60,136353804157028),(62,8053940326),(63,138555177050236),(66,1008875593884500054),(67,1117015867118067799),(68,16710942820),(69,1044962122310672424),(71,71939277558301698171461791),(72,103366442385556),(73,2064508),(74,1220741),(75,13134550210372348256297),(76,69825968529449),(77,123709353820317),(78,486445939729760288),(79,1121520016568852520),(80,140204712927447),(82,4103481413535262409531734433143495782356582417),(83,1315075283132653572),(84,2072821),(85,116556286443604),(86,127008694263848),(87,17114521721),(89,2007253),(90,9150418296318311710751),(91,563003283896262685),(92,127008023158824),(93,1532083),(94,483360),(95,69277353541718),(96,66527433596959),(97,16846069893),(98,16980091037),(100,16980091053),(101,136353871331448),(102,9003002016998620299305),(104,14631420108),(105,14765695186),(106,968343197238165588),(107,963886876946563157),(108,16442687608),(109,1148557008301686957),(110,702630819223224348),(111,1745045),(112,2576175538225186111841110736715820),(113,9150598488684133023784),(114,16980287645),(115,136349442048084),(116,1657384043480211504),(117,10537132072),(122,116556689252436),(123,136903426252884),(124,4706091021030543407710392684781704),(125,2040040),(126,14295908548),(127,123709890871453),(128,8560302679977849061511),(129,175926021431313),(130,9408956488505013092392),(131,572004987136368669),(134,1013431975707672733),(135,16980091054),(138,124806919127188),(139,1148513574035120285),(141,14295908485),(142,1835104),(144,139104261480615),(145,12349341855),(146,828750302299594792),(147,2097401),(148,136353871995000),(150,16712007893),(151,828750301494296708),(152,572025879065829446),(153,12483674284),(156,9445881522747390451870),(157,1135023664799686749),(158,139647976980564),(159,117110606332082),(160,1148544912465322129),(161,14765695123),(164,8523350610944776216669),(167,103366442131496),(168,139102516093015),(169,93695662184775037441318916),(171,604170356326675338804650090588),(172,162734633459748),(173,116010826104980),(174,14429913248),(176,15101239501),(178,1148544913673740498),(182,175925081923613),(183,12986944728738600034321),(187,139102516609181),(188,15101288661),(193,175930383523857),(196,120960574341252),(197,17114800353),(199,12349333649),(201,125737435473566318394671201),(202,123707407343749),(203,11074052136),(204,15100780584),(205,2039848),(206,11437458741348236861444),(208,15101001887),(209,16980582625),(212,27717001266),(213,138546787582048),(215,136353871233054),(216,4686022494354065981472),(217,16711860310),(218,8120680489),(221,139102516404381),(222,1117010913141727265),(225,76473782561670215352418461),(228,15100796968),(231,1117016410699399198),(232,963886876812312661),(234,85771571437601),(235,589329282357246507198218027049),(236,136353669955668),(237,1117015861346697302),(238,68726254985245),(241,1117010369560166486),(242,1098998719897116820),(243,47834460315677),(244,139103053717710),(245,15033098325),(246,8302034749398522790045),(248,1761493),(250,2150175606465101724096830399414301),(251,6789194543930004275240),(253,136355080093737),(258,66527433056273),(261,10920940921525658525704),(262,120960574546068),(263,130305886830728),(267,140200551743647),(270,68010268689594547740868765),(274,15975366782983526973452),(279,3984960646211441074212),(285,6287809451552621441090624690470916),(286,14161166473),(288,1044962121103302792),(292,123709353992340),(297,1441291533097287728),(301,1117010369560313872),(302,1148541615004664012),(314,97318524297256),(315,1099002018432221341),(319,139652406165534),(325,15436030057),(330,15385971783265373978725),(334,227057674674207),(341,1148555357825917087),(349,16711622696),(352,959335448227676261),(353,123153423302743),(356,140203236450511),(357,38085258954455229361668140),(358,77078319285472674971369662),(362,15385543905566645878885),(363,123709689569425),(375,15638257704),(376,140204712927445),(388,500916415485813317082488235242960711942185),(394,68726725001248),(397,12986944727638216015903),(398,76776087668378950167232598),(399,9408956492909435781240),(413,1302660),(422,4612172460519632216093),(432,117112150016204),(435,572025880273813596),(438,8322211925),(441,6912548895),(448,15101255893),(450,1657385142991986705),(452,1153045206041075745),(457,56627600556063),(458,572025880273846376),(469,4612172457767900258321),(473,567611759361752436411184634296069907660844),(500,1878069770869022805),(525,120960574849172),(556,1603350193733673028),(566,15101280465),(581,121510330744989),(600,3023169),(614,117655865204822),(616,1139497575264215070),(621,210015244730478),(645,1884387),(655,56629009915936),(678,1441288229865062429),(679,563005484932866080),(709,13503584176538181550126),(712,126044536783330444751708245),(716,563009333223563296),(719,21475172383),(732,1117010369560412188),(734,1878069771070382116),(762,1657393389731881001),(804,1751958533056086060),(807,1823994134176776196),(814,9335169515514951745656),(820,614087777406189935886229307409),(823,3547421),(827,3547423),(834,3547433),(837,1783483730447679532),(841,14942340130748496445506),(848,4686036001307274756144),(853,3547447),(862,3547457),(874,208915598639149),(879,515044718053547153251739172996),(885,3383639),(899,3514721),(904,3416421),(905,3449189),(913,20804255763),(915,13577290084191100542993),(919,222122824515616),(920,3481969),(921,66527433195552),(938,20804157471),(983,8859074590),(986,21475344425),(987,85838345315523856779345932),(1008,725148266731896873),(1011,25233924137),(1052,572025878931496991),(1060,66527433310240),(1061,572023680109117471),(1081,202318260559913),(1088,123705862897680),(1120,3383607),(1122,3416445),(1126,544759509646406076895413289100),(1129,1139547610023633044),(1133,3383679),(1147,1841981044291584004),(1163,1711437685778587740),(1209,544992733677486097),(1213,3383655),(1222,1612345848116297775),(1228,117111746961556),(1232,21475172384),(1239,2150128559605231334346751075393563),(1243,140204713124024),(1244,13208413748962578186278),(1246,66527433056285),(1270,208915598884909),(1273,1860055372158091323),(1274,3547445),(1286,1148548761561579679),(1298,8301958157414907936913),(1315,34088081997856),(1323,77380661366798129219485894),(1324,69827377799209),(1327,33249445004553216239992870),(1356,14362591365),(1364,8781650092015765151889),(1368,4612140932571448344608),(1369,4686035992507624718367),(1370,1720444885033402430),(1399,37783433336941040001228877),(1400,16643858473),(1406,13208337187768912887849),(1411,68725651120160),(1418,1148557009039925461),(1424,126035128849273411945013284),(1445,107598235323386771133505541),(1476,38388007008278688777617437),(1477,1044957722989609096),(1481,463904849701183520),(1482,463897152649953311),(1487,112713230590085),(1490,7822356348138817650820),(1494,117111747141780),(1501,140202431144134),(1506,69827377799216),(1523,7637744759774295195784),(1536,1603340847884836900),(1544,140752589545631),(1578,544992733677477917),(1588,20804059155),(1597,15906414764),(1598,175928370397215),(1623,127008694296791),(1625,3763487110841554223108),(1648,1044962121035686024),(1656,1139547610023633080),(1659,1720444885033345086),(1661,9408956494009484279928),(1663,10921017483819036778504),(1690,208915598770235),(1692,4686036011203080994878),(1695,14647034586384019038212),(1725,1013422629388877957),(1726,136350113235064),(1734,4612140932571448213521),(1742,175928370511889),(1751,1657384043480358929),(1757,136349240860792),(1777,9445872513900345000145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752835 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x14fc063c0250bb5 0x14e406340cf911e 0x1acc2d781a8818f 0x1e1c139816d0362) (w 0x31c018815d030a 0x15fc0b182fd000a 0x2b444440c7819e 0x25cc3c140cf90da)) (q (w 0x57405681851132 0x212c0184109800a 0x2262084c2fd0212 0x4242a28031015a) (w 0x58c0638005019e 0x187402b80b5006e 0x1201bc00509be 0x1d2c35e82f700d2))) (q (q (w 0x943e085450bb6 0x1eec3e385450bb6 0x832012c0370f7e 0x94a01bc47f01be) (w 0xc42ed874b0d7a 0x17c578826f01e2 0x9430e817d0246 0xe244244025800a)) (q (w 0x15e0028d3906ce 0x15c2a580ad0515 0x296402d4057800a 0x180c31e8057111e) (w 0xc7202bc2f70c3a 0x21b4018856b0a8a 0x1874012860300ae 0x15e04c8888804b)))) (q (q (q (w 0x24c010819b14b2 0x3ec29b80050346 0x2540924025804a 0xbdc5c4405b8196) (w 0x17b43d0888910ba 0x245c69a80e080d3 0x236c4628ab513da 0x15ac2f686b30d6a)) (q (w 0x26604c80aa812b 0x29e3248679014d 0x1404981c909a1 0x176c39f829d004a) (w 0x9421180790a8a 0x1d2c35e87b50bb2 0x1e42a282f70bb6 0x1e62ec80250846))) (q (q (w 0x94217805510b9 0x15141ca405580f2 0x6d402a80790ad6 0x150402b405585ee) (w 0x15444780211112 0xb5c03580a280af 0x9843c08083030a 0x58c5598183029a)) (q (w 0x12c3d087bf0966 0x1af4012809f02f2 0x1fc67b876b0cee 0x222400282bb19e2) (w 0xbdc02a888f0042 0x19a43c3407980ae 0x8c080818505de 0x8f403184b302c6))))) (q (q (q (q (w 0x9240a187c702b6 0x39c0bc804b01a6 0x33c40bb87a705ee 0x100402a802500be) (w 0x2011c00508fe 0x116428a86dd003e 0x1aac38883d90e46 0x1dac3b1827315de)) (q (w 0xbdc26d86a100ba 0x15ac2f6800509be 0xd0c283857f0026 0x2c000c0250262) (w 0x137c01181ab00f2 0x1f02009c055000a 0x94010804b1072 0x17c00284df0356))) (q (q (w 0x20e43e3401f80aa 0x6ac03c80250096 0x17c00284df0046 0x14e4009405d80aa) (w 0x8c03c805d003e 0x629c80008027 0x1f1c14e86b302d9 0x9407280370f4e)) (q (w 0x4c137800500aa 0x7c5e281aa803f 0x1403c805509be 0x6aa00fc01304de) (w 0x7c0238cf114b2 0x4c002805509be 0x134432401380f2 0x1426f836d0356)))) (q (q (q (w 0x73a00fc055004a 0x219407585b9020e 0x1540128423000a 0x3bc09740238026) (w 0x1e0c440806b032a 0x25408381030f82 0x403e885f0f46 0x17c012800505ee)) (q (w 0x1a4010801f00aa 0x7c011802101d6 0xdb2000c0130016 0x15c2a38099178a) (w 0x94009800104de 0x4345d2400180aa 0x21ec13b87a0800b 0x2cc17a843118aa))) (q (q (w 0x405f88930012 0x1efc0d082c28027 0x146c02f828b0026 0x4e000888f017e) (w 0x14e403b89bd01b9 0x402f81770026 0x172c0338138803f 0xfd400685f7063e)) (q (w 0x17c00f8031115a 0x4054851b0a16 0x7a413a8be6801b 0x10406981330102) (w 0x1142e480bb175a 0x5dc00e813f0122 0xd8200ec07100be 0x1974069841b066a)))))) (q (q (q (q (q (w 0x1b7a00fc40101ce 0x7c1bf83dd011a 0x7408780c904ea 0x1c408581871532) (w 0x54420080e70846 0x16402f8177001a 0x340a880e7115a 0x3600084010126)) (q (w 0x760cb815b0235 0x51c011c0df0f5e 0x746be402580be 0x7620080e700be) (w 0x24c006802502a2 0x5740c2802a801b 0x17c06b82050f16 0x4c29d81d90012))) (q (q (w 0x2413f8001001a 0x400681d901ae 0x18cc024831e804b 0x9d40fb812104ae) (w 0x65c08780c5030e 0x17dc02f80cb029e 0x2840008071115a 0x4456805f02ba)) (q (w 0x76406b802501e2 0x360008093001a 0x9602f80c10045 0x14ec012843303b1) (w 0x1da012c0010026 0x66406e89bd0342 0x94042800100be 0x9600080130a76)))) (q (q (q (w 0x15ac0bf83e90325 0x1edc11080a6806f 0xcc4201840d13e6 0x1c4c4c684591802) (w 0x1d443ab866f12f6 0xdc3d3860b0eba 0x15ac22e889f0a0e 0x76429c8013001a)) (q (w 0x4c0de805b0252 0x4012887500be 0x7642358d8c806f 0x1f1c0b182f50702) (w 0x407187a701e2 0x76c02d81850f0e 0x17c0128875006e 0x960008013001a))) (q (q (w 0xb0201bc5770629 0x10bc0ec800d0a76 0x1060008013004a 0x15ac6d784b11b39) (w 0x4c0bf87870a72 0x743e382f5001a 0x2dc3d340458082 0x1f1c08582f5008a)) (q (w 0x21c06f801d00e2 0x17c012800d09be 0x7743e340458082 0x6643d3805f0096) (w 0x1040098045023a 0x79c0e7400d801a 0x6643d3800d03b2 0x1040128045023a))))) (q (q (q (q (w 0xf544d7400d8002 0x1c0c0a5831b09d2 0x2b401540138ce6 0x227405c800103b2) (w 0x960008879001a 0xbbc08d808b0029 0x2cc01f815b022a 0x22740ec8029027a)) (q (w 0x10bc000805f001a 0x8143be4025804a 0x3152015c17f099a 0x42c01580dd0a8a) (w 0x2fc011807105ea 0x2402f800101be 0xb02011c025015e 0x54404988890516))) (q (q (w 0xac17782408057 0x5840bc80d108da 0x24006802700e2 0x3442368240804f) (w 0x9401380228057 0x21d400681048047 0x960008023115a 0x16341a58b8b14ad)) (q (w 0x26640f2864301a2 0x4a013c0b302ee 0x2ac4462826b04ca 0x22ac2b584650c16) (w 0x1e9c0c38ce1003e 0xbd4252816b004e 0xbbc03887c70216 0x223c44f800b003a)))) (q (q (q (w 0x137c0068899115a 0x8c06f805f004a 0x9426f80870002 0x1c4124802a8027) (w 0x22640bc80df05de 0x8c0098883001a 0x6141f380f8803b 0x11ac0b18d8d0f0e)) (q (w 0x6640d082f50f4e 0x223c1778071039e 0x35c00988831132 0x108c006801d0156) (w 0x4011805f004a 0x144327400d8336 0xbac01e82168027 0x2e54006401d801a))) (q (q (w 0x11b412e81ec8047 0x960c0817902c2 0x762013c23b0559 0x21e2015c0010316) (w 0x43e580f10862 0x176c3a586bd18fa 0x4449854704de 0x183c029403d801a)) (q (w 0x11c0668091024e 0x401480b3027a 0x221c01e88ad001a 0x5c439940298002) (w 0x9bc04981bb005a 0xa5400680af0a96 0x1af44fa8c7d00ee 0x2fc2ed874b0e82))))))) (q (q (q (q (q (q (w 0x4006854b04de 0xf6001833a805b 0x135406180070599 0xb201fc48b0676) (w 0xb6014811d0862 0x4a011c16b0045 0x31a40ac81e10032 0x1af435586850e5e)) (q (w 0x4e00681c704de 0x5bc5c982ed03e9 0x263439384250ade 0x1c2c390873515fa) (w 0x5c4283826f0026 0x1b401e4041801a 0xf40208786807b 0x8c3e381bb0f4e))) (q (q (w 0x2bc4137889903f6 0x7c1d6888f113e 0xcb45a54041801a 0x171421380fd1966) (w 0x1c8c29a85b10b66 0x1c440df81c50eaa 0x1ad452388c10dd6 0x129463e82f50d66)) (q (w 0x116006851b02d6 0x5bc24e86930039 0x15a42b6861908a2 0x230439887070e4e) (w 0x367435986b90d76 0x18cc3d3810f05d6 0x13540dd82ab0f0e 0x163402287c70282)))) (q (q (q (w 0x7c1d680410696 0x2bc4059826f0bee 0x76006888f113e 0x1e1c1eb81730139) (w 0x7ec01187c7007a 0x15ac578826f1132 0xb2a00fc00d111e 0x1cc40e085f501d2)) (q (w 0x2f435c8037148e 0x9bc0b58c7d05ea 0x10600680010ad6 0x1f1c06f803f0419) (w 0x1e9c232834c807f 0x7c28d8041007e 0x223c00e80930ad6 0x34018811d15e2))) (q (q (w 0x6946348026803b 0x8bc13d86a3033e 0x1efc2b5815705aa 0x9bc0e380230f86) (w 0x222200fc00d0166 0x7e00f87c10082 0x127425080bd0149 0x15cc385873502de)) (q (w 0x1e042cc80130ae2 0x340ea888b0f42 0x4e00681d50a9e 0x1e0c3d1856b0755) (w 0x63c01980131112 0x3340498451003e 0x4b402386350a6e 0x37c00e8021024e))))) (q (q (q (q (w 0x47401880b304de 0xb40f8800b001a 0x150404440138052 0x760068af10a8e) (w 0xcc091813b0fc1 0x219c2b580230f72 0x217442d80f7136e 0x76407a88690156)) (q (w 0x4006826f0026 0x18f460887ca8027 0x5840a8802f01a2 0x7443c85db02f2) (w 0x4c26f80d50bb2 0x10a00fc00d0002 0x17dc06d8de318f6 0x18dc23f8b1500c6))) (q (q (w 0x1b5400840238166 0x6244dc803b08a2 0xc1bb8101067e 0x33fc0ac804f0032) (w 0x7ec137801d038e 0x1d2c34285d90a36 0x1cfc4bd8741118a 0x1f9c3a3873110e6)) (q (w 0x340bc846d02c2 0x146c0fd80230126 0x35400f800d0bb2 0xe000801309be) (w 0x1bc3df8aa90f01 0x1e84017834b0b1a 0x343a586bd1112 0x9406884c3052a)))) (q (q (q (w 0x27d400e817902c2 0x24c3f387410e96 0xc009800d05e2 0x1ad40b64003803e) (w 0x68416a87ab0f96 0x234c02380930136 0x74449813d115a 0x46006800104de)) (q (w 0x153200cc2f10125 0xb543e386b5007a 0x223c3d381fb06e6 0x7406f818b004a) (w 0x64006851b0702 0x7e00980030022 0x58c3c381410f8d 0xb5435a89a100de))) (q (q (w 0x223c3d3889901a2 0x5e40c58161004a 0x7c006801d01be 0x4c00180110032) (w 0xc01588688007 0x1004001c0010026 0x3c42cf87ca8023 0x1d2c35e842f03c6)) (q (w 0x224c45685490bb6 0x44001800d0002 0x17dc06281c28027 0x44004809301b2) (w 0x2c1c0d2819c8033 0x230417a845d1642 0x9bc63e86b50d66 0x32a00fc003001a)))))) (q (q (q (q (q (w 0x2eec0688009173e 0x8e00882c9069e 0x126c31980f303ad 0x1e1c1c2816f0afa) (w 0x17dc3d381490046 0x83c00f80930032 0x1c1c5dd8dbb01a2 0xd3c07682c90e62)) (q (w 0x31f444c86b90d76 0x6f4447889f00c2 0x34004826f10ea 0x2443a81af0022) (w 0x220c00e80110026 0x10b400880130012 0xc00980091106 0x35ec00740198022))) (q (q (w 0x5941a78caf0592 0x1e9c10e8074801f 0xd40af816307f6 0x7425f82f50a3e) (w 0x34004888f0a0e 0x22640fd81af0022 0x3cc6dd8015001e 0x44006800901da)) (q (w 0x32007c0130032 0x1cc4074401586e6 0x1ad435c81c10766 0x2f401b8317148e) (w 0xc2b5826f003a 0xd2c07f401f801a 0x1600884fd000a 0x121451280b11199)))) (q (q (q (w 0x1467d84b900f6 0x96c1f3806d1532 0x5444c801f02ce 0x223c44f814705ea) (w 0x60400481d1109a 0x16001801100e6 0x31a40f08d3f15f9 0x1a2c351867f0e36)) (q (w 0x8bc0cf81a50766 0x71c52f85830b02 0x3400e856b0a0e 0x27cc3a840158006) (w 0xfb428380151a6a 0xc006856b04de 0x79c00285b8802b 0x4001801103c6))) (q (q (w 0x23040a985bc800b 0x743da86b30d6a 0x23142c8401f801a 0x8e001856b003a) (w 0x74011872d0611 0xbb400a856b04de 0x23a00fc00d003e 0x283423680d10696)) (q (w 0x7c10c81170b1e 0x4346be8017000e 0x223c42680151132 0x1f1c0be84c7113e) (w 0x23da003c0110012 0x1ca40ef801b0072 0x67c112820b012e 0xbb417982cb0b16))))) (q (q (q (q (w 0x1cc43da85f501d2 0x1d6435e86850e26 0xeac305875d0eae 0x1400385b908d6) (w 0x542b5826f003a 0x223c42681e303a2 0x40068009113e 0x1662002c0110006)) (q (w 0x3c002400788d6 0x9fa002c0190026 0x221c010889d00c2 0x260028001001a) (w 0x57c0c080070f55 0x11c03f856b02ba 0xc00688930346 0x1e00280090002))) (q (q (w 0x21ec3df80611111 0x57c2a74009801a 0x26dc049845d02ba 0x340038005008e) (w 0xe4c3de400f8006 0x5740af800f10fa 0x14023802101e2 0x840788009001a)) (q (w 0x14003818b000a 0x17640f58030800f 0x260018007000a 0x3600280070365) (w 0x24002818b1125 0x229c00a400f8002 0x1c006800500ca 0xc000800f0016)))) (q (w 0xe00480050316 0xc004818b1139 0x80050042 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h30 h32 h44 h56 h58 h59 h64 h75 h76 h100 h114 h120 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752835 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,Z2117,Z3155⟩,⟨⟨(R Z298 u69 69),Z4136,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),Z2368,Z3510⟩,⟨(R u76 (R u75 Z596 75) 76),Z1569,(R Z2486 u108 108),Z3758⟩,⟨(R u76 Z816 76),(R u101 Z1890 101),(R u56 Z2812 56),(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1082 21),(R Z2169 u108 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z402,Z4157,Z402,Z402⟩,Z1336,Z2387,Z3572⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1677 1) 37),(R Z2616 u59 59),Z3792⟩,⟨Z897,(R u101 Z1936 101),(R (R u56 Z2880 56) u64 64),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4088 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),(R u101 Z2307 101),(R (R Z3315 u96 96) u120 120)⟩,⟨Z476,(R u21 Z1462 21),Z2415,Z3632⟩,⟨Z720,Z1782,(R u56 Z2654 56),Z3859⟩,⟨(R u27 Z941 27),(R u101 Z1987 101),(R u121 Z2940 121),Z3974⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4118,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1182,Z2343,Z3359⟩,⟨Z502,(R Z1547 u96 96),(R u44 Z2440 44),Z3707⟩,⟨Z779,(R u100 Z1848 100),(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨(R Z1014 u28 28),(R u100 Z2048 100),(R (R Z3099 u108 108) u123 123),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4024,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u44 Z2128 44),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z331,(R Z4141 u114 114),Z331,Z331⟩,(R u121 Z1271 121),Z2372,Z3519⟩,⟨(R u76 Z608 76),Z1599,Z2511,Z3763⟩,⟨Z830,(R u101 Z1896 101),Z2824,Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u75 Z2214 75),Z3245⟩,⟨⟨(R u1 Z415 1),Z4161,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1340,Z2391,Z3578⟩,⟨Z678,(R u101 (R u65 Z1703 65) 101),Z2630,Z3825⟩,⟨Z903,(R u101 Z1940 101),(R (R u56 Z2885 56) u64 64),Z3959⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4093,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1143 21),(R u101 Z2317 101),Z3319⟩,⟨(R u76 Z486 76),(R u85 Z1482 85),Z2420,Z3645⟩,⟨Z740,(R u100 Z1796 100),Z2662,Z3863⟩,⟨Z946,(R u101 Z1998 101),(R u121 Z2944 121),Z3979⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4123,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u32 Z1193 32),Z2347,Z3452⟩,⟨Z510,(R Z1552 u96 96),(R Z2459 u64 64),Z3715⟩,⟨Z786,(R u100 Z1857 100),Z2753,Z3885⟩,⟨Z1021,(R Z2061 u120 120),(R Z3104 u108 108),(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R Z2142 u58 58),Z3205⟩,⟨⟨(R Z349 u69 69),(R Z4146 u114 114),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2376,Z3534⟩,⟨Z621,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2560,Z3776⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),Z2851,Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u44 Z2229 44),(R Z3262 u123 123)⟩,⟨(R u75 (R u65 Z443 65) 75),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2400,Z3613⟩,⟨(R Z697 u30 30),Z1732,(R Z2644 u123 123),Z3829⟩,⟨Z920,(R u37 Z1960 37),(R u57 Z2927 57),Z3963⟩⟩,⟨⟨⟨Z147,Z4099,Z147,Z147⟩,(R u85 Z1157 85),Z2329,Z3327⟩,⟨Z492,Z1496,Z2426,Z3663⟩,⟨Z753,(R u100 Z1800 100),(R u100 Z2683 100),Z3873⟩,⟨Z969,Z2011,(R u121 Z2976 121),Z3983⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4127,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u56 Z1201 56),Z2356,Z3460⟩,⟨(R u76 (R u75 Z545 75) 76),(R u32 Z1557 32),Z2471,Z3722⟩,⟨(R u32 Z793 32),(R (R u100 Z1866 100) u108 108),(R u56 Z2767 56),Z3899⟩,⟨Z1030,(R u57 Z2080 57),(R u57 Z3112 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4033,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R Z2164 u108 108),Z3209⟩,⟨⟨Z379,Z4151,Z379,Z379⟩,Z1319,Z2381,Z3566⟩,⟨Z648,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2567 u58 58),Z3784⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),(R Z2856 u120 120),Z3948⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u44 (R (R Z2249 u12 12) u36 36) 44),Z3296⟩,⟨Z459,(R u76 Z1436 76),Z2411,Z3617⟩,⟨Z709,(R u100 Z1753 100),(R u56 Z2648 56),Z3835⟩,⟨(R Z932 u114 114),(R u37 Z1971 37),(R u121 Z2932 121),Z3970⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4114,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1167 85),Z2335,Z3337⟩,⟨(R u76 Z498 76),Z1543,Z2432,Z3670⟩,⟨(R u75 Z763 75),Z1811,(R u37 (R u21 Z2710 21) 37),Z3877⟩,⟨(R Z988 u91 91),(R Z2033 u36 36),Z3052,Z3992⟩⟩,⟨⟨⟨Z284,Z4132,Z284,Z284⟩,(R (R Z1232 u96 96) u120 120),Z2362,Z3488⟩,⟨(R (R u75 Z564 75) u91 91),(R u32 Z1561 32),Z2481,Z3730⟩,⟨Z807,(R (R u100 Z1870 100) u108 108),Z2778,Z3905⟩,⟨Z1037,(R u121 Z2100 121),(R u121 Z3137 121),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u44 Z2119 44),Z3158⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,(R u57 (R u27 Z1248 27) 57),Z2369,Z3512⟩,⟨(R u76 (R u75 Z597 75) 76),(R u27 Z1571 27),(R Z2487 u108 108),Z3759⟩,⟨Z818,(R u101 Z1891 101),(R u56 Z2813 56),Z3911⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),Z2170,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z404,Z4158,Z404,Z404⟩,Z1337,Z2388,Z3574⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1678 1) 37),(R Z2618 u59 59),Z3816⟩,⟨Z898,(R u101 Z1937 101),(R (R u56 Z2881 56) u64 64),Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4089,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R u101 Z2310 101),(R (R Z3316 u96 96) u120 120)⟩,⟨Z477,(R Z1470 u30 30),Z2416,Z3633⟩,⟨Z721,Z1785,Z2656,Z3860⟩,⟨Z943,(R u101 Z1995 101),(R u121 Z2941 121),Z3975⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4119,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u32 Z1187 32),Z2344,Z3384⟩,⟨Z503,(R Z1548 u96 96),(R u44 Z2442 44),Z3708⟩,⟨(R u32 Z780 32),(R u100 Z1850 100),(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨(R Z1015 u28 28),(R u100 Z2050 100),(R (R Z3101 u108 108) u123 123),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u44 Z2130 44),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z335,(R Z4142 u114 114),Z335,Z335⟩,(R Z1282 u91 91),Z2373,Z3521⟩,⟨(R (R u76 Z617 76) u108 108),(R (R Z1600 u91 91) u96 96),(R Z2537 u114 114),Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2832,Z3917⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1105 85),(R (R Z2217 u108 108) u123 123),(R Z3258 u123 123)⟩,⟨⟨(R Z429 u11 11),Z4165,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u27 Z1352 27),Z2392,Z3579⟩,⟨Z684,(R u101 (R u65 Z1704 65) 101),Z2639,Z3826⟩,⟨Z904,(R u101 Z1941 101),(R u57 Z2923 57),Z3960⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4094,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1144 21),(R u101 Z2320 101),Z3321⟩,⟨(R u76 Z488 76),(R u85 Z1487 85),Z2421,Z3649⟩,⟨(R Z747 u11 11),(R u100 Z1797 100),(R u56 Z2665 56),Z3864⟩,⟨(R u27 Z954 27),(R u101 Z1999 101),(R (R u121 Z2945 121) u123 123),Z3980⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4124,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u56 (R u32 Z1197 32) 56),Z2348,Z3454⟩,⟨(R u76 (R u75 Z539 75) 76),Z1553,Z2465,Z3716⟩,⟨(R u32 Z787 32),(R u100 Z1860 100),(R u56 Z2764 56),Z3886⟩,⟨Z1023,Z2064,Z3105,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),Z2148,Z3206⟩,⟨⟨(R Z352 u69 69),(R Z4147 u114 114),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2377,Z3540⟩,⟨Z622,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2562 u58 58),Z3778⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),Z2852,Z3943⟩⟩,⟨⟨⟨Z87,Z4081,Z87,Z87⟩,(R u85 Z1109 85),(R u44 Z2235 44),(R Z3263 u123 123)⟩,⟨(R u75 (R u65 Z446 65) 75),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2401,Z3614⟩,⟨Z698,(R Z1734 u36 36),(R Z2645 u123 123),Z3830⟩,⟨Z921,(R u37 Z1961 37),(R u57 Z2928 57),Z3964⟩⟩,⟨⟨⟨Z153,Z4100,Z153,Z153⟩,(R u85 Z1158 85),Z2330,Z3328⟩,⟨Z495,Z1532,Z2427,Z3665⟩,⟨(R u75 Z756 75),(R u100 Z1801 100),(R u100 Z2693 100),Z3874⟩,⟨Z972,(R u56 Z2019 56),(R u121 Z2978 121),Z3984⟩⟩,⟨⟨⟨Z247,Z4128,Z247,Z247⟩,(R u56 (R u32 Z1202 32) 56),Z2358,Z3462⟩,⟨(R u76 (R u75 Z547 75) 76),(R u32 (R u27 Z1558 27) 32),Z2475,Z3724⟩,⟨(R u32 Z797 32),(R u100 Z1867 100),(R u56 Z2768 56),Z3900⟩,⟨Z1033,Z2086,(R u57 Z3117 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4036,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1077 21),(R Z2165 u108 108),Z3210⟩,⟨⟨Z399,Z4152,Z399,Z399⟩,Z1325,Z2382,Z3568⟩,⟨Z651,Z1659,Z2594,Z3786⟩,⟨Z883,(R u101 Z1932 101),(R u56 Z2863 56),Z3950⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4085,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u37 Z2278 37),Z3302⟩,⟨Z465,(R u76 Z1440 76),Z2412,Z3618⟩,⟨Z713,Z1756,Z2649,Z3841⟩,⟨(R Z933 u114 114),(R u37 Z1972 37),(R u121 Z2933 121),Z3971⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4115,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1168 85),Z2340,Z3339⟩,⟨(R u76 Z499 76),Z1544,Z2433,Z3689⟩,⟨(R u75 Z768 75),Z1817,(R u37 (R u21 Z2716 21) 37),Z3878⟩,⟨Z989,(R u100 Z2042 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨Z288,(R Z4133 u114 114),Z288,Z288⟩,Z1235,Z2365,Z3491⟩,⟨(R u76 (R u75 Z592 75) 76),(R u32 Z1562 32),(R Z2482 u108 108),Z3742⟩,⟨(R u76 Z808 76),(R u37 Z1873 37),(R (R Z2802 u114 114) u120 120),Z3907⟩,⟨Z1038,(R u121 Z2102 121),(R u121 Z3138 121),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u44 Z2121 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z309,Z4139,Z309,Z309⟩,(R u57 (R u27 Z1251 27) 57),Z2370,Z3515⟩,⟨(R u76 (R u75 Z599 75) 76),(R u27 Z1572 27),Z2488,Z3761⟩,⟨(R u76 Z821 76),(R u101 Z1894 101),(R u56 Z2814 56),Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4042 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1102 u30 30),(R u44 Z2175 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z405,Z4159,Z405,Z405⟩,Z1338,Z2389,Z3575⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1692 65) 101),(R Z2619 u59 59),Z3820⟩,⟨Z899,(R u101 Z1938 101),(R (R u56 Z2883 56) u64 64),Z3956⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4090,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u21 Z1141 21),(R u101 Z2311 101),Z3317⟩,⟨Z478,(R u85 Z1475 85),Z2417,Z3639⟩,⟨Z723,(R Z1787 u36 36),(R u56 Z2658 56),Z3861⟩,⟨(R u27 Z944 27),(R u101 Z1996 101),(R u121 Z2942 121),Z3976⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4121,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u56 (R u32 Z1191 32) 56),Z2345,Z3395⟩,⟨Z504,(R Z1549 u96 96),(R u44 Z2448 44),Z3710⟩,⟨Z781,(R u100 Z1851 100),(R u101 (R u85 Z2745 85) 101),Z3883⟩,⟨Z1017,Z2052,(R (R Z3102 u108 108) u123 123),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R u44 Z2132 44),Z3188⟩,⟨⟨Z336,(R Z4143 u114 114),Z336,Z336⟩,Z1288,Z2374,Z3524⟩,⟨Z618,(R u32 Z1614 32),Z2548,Z3774⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),Z2849,Z3940⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4047,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R u44 Z2224 44),(R Z3259 u123 123)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4166,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2394,Z3589⟩,⟨Z689,Z1712,(R Z2641 u123 123),Z3827⟩,⟨Z906,Z1958,(R u57 Z2924 57),Z3961⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1154,(R u101 Z2322 101),Z3322⟩,⟨(R u76 Z489 76),(R u85 Z1490 85),Z2424,Z3651⟩,⟨(R Z749 u11 11),(R u100 Z1798 100),(R u100 Z2681 100),Z3866⟩,⟨(R u27 Z956 27),(R u101 Z2000 101),(R u121 Z2973 121),Z3981⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4125 u114 114),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u32 Z1199 32),Z2349,Z3456⟩,⟨(R u76 (R u75 Z542 75) 76),(R u32 (R u27 Z1554 27) 32),Z2469,Z3718⟩,⟨(R u32 Z791 32),(R u100 Z1863 100),(R u56 Z2765 56),Z3896⟩,⟨Z1026,(R u57 Z2067 57),(R u57 Z3106 57),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4031,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),Z2150,Z3207⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,(R (R Z1313 u30 30) u58 58),Z2378,Z3563⟩,⟨Z645,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2563 u58 58),Z3780⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),(R Z2854 u120 120),Z3944⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,(R u85 Z1110 85),(R u44 (R (R Z2245 u12 12) u36 36) 44),Z3291⟩,⟨(R u65 Z449 65),(R u76 Z1434 76),Z2406,Z3615⟩,⟨Z700,(R u100 Z1749 100),(R Z2646 u123 123),Z3832⟩,⟨Z923,(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3967⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4101,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1159 85),Z2332,Z3331⟩,⟨(R u76 Z496 76),Z1533,Z2428,Z3666⟩,⟨(R u75 Z761 75),Z1808,(R (R Z2695 u114 114) u120 120),Z3875⟩,⟨Z981,(R u56 Z2025 56),(R u121 Z2979 121),Z3990⟩⟩,⟨⟨⟨Z261,Z4130,Z261,Z261⟩,Z1214,Z2359,Z3465⟩,⟨(R u75 Z551 75),(R u32 (R u27 Z1559 27) 32),Z2476,Z3725⟩,⟨(R u76 Z804 76),(R (R u100 Z1868 100) u108 108),Z2770,Z3901⟩,⟨Z1034,(R u121 Z2093 121),(R u57 Z3118 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4037,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1079 21),(R Z2166 u108 108),Z3211⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,Z1331,Z2383,Z3569⟩,⟨Z657,(R u37 (R u1 Z1666 1) 37),Z2601,Z3787⟩,⟨Z894,(R u101 Z1933 101),(R u56 Z2866 56),Z3951⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4086,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u37 Z2287 37),(R (R Z3312 u96 96) u120 120)⟩,⟨Z466,(R (R Z1442 u91 91) u96 96),Z2413,Z3619⟩,⟨Z718,(R Z1763 u114 114),Z2651,Z3854⟩,⟨(R Z934 u114 114),(R u101 Z1985 101),(R u121 Z2934 121),Z3972⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4116 u114 114),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1170 85),Z2341,Z3341⟩,⟨(R u76 Z500 76),Z1545,Z2434,Z3690⟩,⟨Z774,(R u100 Z1845 100),(R u37 (R u21 Z2719 21) 37),Z3879⟩,⟨Z990,(R u100 Z2044 100),Z3091,Z3996⟩⟩,⟨⟨⟨Z290,Z4134,Z290,Z290⟩,(R u57 (R u27 Z1239 27) 57),Z2366,Z3508⟩,⟨(R u76 (R u75 Z593 75) 76),(R u32 Z1563 32),(R Z2483 u108 108),Z3755⟩,⟨(R u76 Z810 76),(R u37 (R Z1888 u5 5) 37),Z2806,Z3908⟩,⟨Z1039,(R u121 Z2106 121),(R u121 Z3143 121),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4023,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),Z2124,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4140,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1268 121),Z2371,Z3517⟩,⟨(R u76 Z603 76),Z1595,(R u57 Z2490 57),Z3762⟩,⟨(R Z827 u96 96),(R u101 Z1895 101),(R u56 Z2815 56),Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4043,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R (R Z2196 u11 11) u59 59),Z3240⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,Z1339,Z2390,Z3577⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),(R Z2620 u59 59),Z3823⟩,⟨Z901,(R u101 Z1939 101),(R (R u56 Z2884 56) u64 64),Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4092,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),(R u101 Z2313 101),Z3318⟩,⟨Z479,(R u85 Z1481 85),Z2418,Z3644⟩,⟨Z724,(R Z1788 u36 36),(R u56 Z2660 56),Z3862⟩,⟨(R u27 Z945 27),(R u101 Z1997 101),(R u121 Z2943 121),Z3978⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4122,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u56 Z1192 56),Z2346,Z3408⟩,⟨Z505,(R Z1550 u96 96),(R u44 Z2453 44),Z3713⟩,⟨(R u32 Z785 32),(R u100 Z1856 100),(R u101 (R u85 Z2746 85) 101),Z3884⟩,⟨Z1020,(R u100 Z2055 100),(R (R Z3103 u108 108) u123 123),(R Z4001 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),Z2135,Z3200⟩,⟨⟨Z346,(R Z4145 u114 114),Z346,Z346⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2375,Z3525⟩,⟨Z619,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2554,Z3775⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,Z2850,Z3941⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u44 Z2226 44),(R Z3260 u123 123)⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2399,Z3591⟩,⟨(R Z694 u30 30),Z1729,(R Z2642 u123 123),Z3828⟩,⟨Z908,(R u37 Z1959 37),(R u57 Z2925 57),Z3962⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,(R u85 Z1156 85),Z2325,Z3325⟩,⟨Z491,(R u85 Z1493 85),Z2425,Z3661⟩,⟨(R u75 Z751 75),(R u100 Z1799 100),Z2682,Z3868⟩,⟨Z968,Z2009,(R u121 Z2975 121),Z3982⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4126,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u56 (R u32 Z1200 32) 56),Z2351,Z3458⟩,⟨(R u76 (R u75 Z543 75) 76),(R u32 Z1556 32),Z2470,Z3719⟩,⟨Z792,(R (R u100 Z1865 100) u108 108),(R u56 Z2766 56),Z3897⟩,⟨Z1029,(R u57 Z2076 57),(R u57 Z3111 57),Z4006⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),Z2161,Z3208⟩,⟨⟨Z377,Z4149,Z377,Z377⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2379,Z3564⟩,⟨Z647,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2565 u58 58),Z3783⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1910 37),(R Z2855 u120 120),Z3947⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1111 85),(R u44 (R (R Z2248 u12 12) u36 36) 44),Z3293⟩,⟨(R u65 Z450 65),Z1435,Z2409,Z3616⟩,⟨Z701,(R u100 Z1751 100),Z2647,Z3833⟩,⟨(R Z931 u114 114),(R u37 Z1970 37),(R u121 Z2931 121),Z3968⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4102,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u85 Z1166 85),Z2333,Z3333⟩,⟨(R u76 Z497 76),Z1536,Z2431,Z3668⟩,⟨(R u75 Z762 75),Z1810,Z2700,Z3876⟩,⟨(R Z983 u91 91),(R u56 Z2031 56),(R u121 Z2982 121),Z3991⟩⟩,⟨⟨⟨Z262,Z4131,Z262,Z262⟩,(R (R Z1230 u96 96) u120 120),Z2361,Z3467⟩,⟨(R u75 Z556 75),(R u32 (R u27 Z1560 27) 32),Z2477,Z3727⟩,⟨Z805,(R (R u100 Z1869 100) u108 108),Z2771,Z3904⟩,⟨Z1036,(R u121 Z2096 121),(R u121 Z3132 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R Z2167 u108 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z401,Z4156,Z401,Z401⟩,Z1335,Z2385,Z3570⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1672 1) 37),(R Z2615 u59 59),Z3789⟩,⟨Z896,(R u101 Z1934 101),(R u56 Z2875 56),Z3952⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R Z4087 u114 114),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u21 Z1131 21),(R u101 Z2304 101),(R (R Z3314 u96 96) u120 120)⟩,⟨Z469,Z1447,Z2414,Z3620⟩,⟨Z719,Z1765,(R u56 Z2652 56),Z3858⟩,⟨Z936,(R u101 Z1986 101),(R u121 Z2939 121),(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4117,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1171 85),Z2342,Z3351⟩,⟨(R u76 Z501 76),Z1546,Z2435,Z3703⟩,⟨Z777,(R u100 Z1847 100),(R u37 (R u21 Z2720 21) 37),Z3880⟩,⟨(R Z1011 u28 28),Z2046,Z3096,Z3997⟩⟩,⟨⟨⟨Z291,Z4135,Z291,Z291⟩,(R u57 Z1242 57),Z2367,Z3509⟩,⟨(R u76 (R u75 Z594 75) 76),(R u27 Z1566 27),(R Z2484 u108 108),Z3756⟩,⟨(R u76 Z814 76),(R u101 Z1889 101),(R u56 Z2811 56),Z3909⟩,⟨Z1040,(R u121 Z2109 121),(R u121 Z3144 121),Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
