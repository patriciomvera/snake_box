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
private def s2595842 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 139103053717709) (lf 3391797)) (node (lf 7674638247921714299016) (lf 103916399665309) (lf 15637979301) (lf 3473785)) (node (lf 10478164982626875818004) (lf 14027382981) (lf 1144045712696983758) (lf 12080930868)) (node (lf 11342749829) (lf 14295916691) (lf 141304224653533) (lf 15772319828))) (node (node (lf 11074084997) (lf 3288670225) (lf 69825364451359) (lf 3506497)) (node (lf 46732801187861) (lf 1040447) (lf 127008828350631) (lf 3539327)) (node (lf 1302559) (lf 1794255) (lf 2056437) (lf 16644333688)) (node (lf 783718705347707014) (lf 1098999269653250196) (lf 141304358985951) (lf 139653010145376))) (node (node (lf 1630343) (lf 1482805) (lf 140202699579599) (lf 3490135)) (node (lf 1761427) (lf 680003) (lf 136904835915945) (lf 10469269532)) (node (lf 53328528777233) (lf 1695823) (lf 16980549845) (lf 139649252048936)) (node (lf 8560118009301034123400) (lf 14832853203) (lf 3252619) (lf 8560118009301034123400))) (node (node (lf 24740957921293) (lf 20804255782) (lf 123710025113761) (lf 3539303)) (node (lf 50029859676187) (lf 13758931077) (lf 8389501005) (lf 10940039198)) (node (lf 319523) (lf 6510223439) (lf 8389615707) (lf 15033172035)) (node (lf 11068532859376786243596) (lf 68725987057693) (lf 3211553) (lf 11068532859376786243596)))) (node (node (node (lf 1597573) (lf 12819226791) (lf 9298167940976811344076) (lf 3522869)) (node (lf 10109185075051814354963) (lf 139100905971885) (lf 1062977070576468132) (lf 3219847)) (node (lf 103914654638235) (lf 127557309087940) (lf 7449944113) (lf 14227767331)) (node (lf 6641602578041397330052) (lf 8043744303020015894674) (lf 9445872513900345131228) (lf 123159664394326))) (node (node (lf 13221601413) (lf 97318457409704) (lf 123710025195735) (lf 3211591)) (node (lf 14295408787) (lf 140200551866527) (lf 1044962122311188646) (lf 98965710602256)) (node (lf 12819112095) (lf 5167947789) (lf 2056419) (lf 17046986878)) (node (lf 22542605918217) (lf 14967038151) (lf 1153061709118423230) (lf 138553901154406))) (node (node (lf 9731907719) (lf 1387137825643986964) (lf 9371954918371161129118) (lf 3293535)) (node (lf 14429708435) (lf 1728707) (lf 1908905) (lf 10469531676)) (node (lf 10805829789) (lf 7449731143) (lf 16443416757) (lf 117659824472116)) (node (lf 1417379) (lf 14967070875) (lf 3416479) (lf 1417379))) (node (node (lf 86321394720901) (lf 16711622825) (lf 141302345375905) (lf 3441009)) (node (lf 102814874558611) (lf 56630687883271) (lf 16980484269) (lf 13087522846)) (node (lf 1368227) (lf 14027448465) (lf 16980599003) (lf 1925187)) (node (lf 15906250925) (lf 123709890978005) (lf 3375401) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 16040452239) (lf 1826911) (lf 3473719)) (node (lf 1466515) (lf 1135011022429913260) (lf 1892455) (lf 3441021)) (node (lf 103914654638229) (lf 127557309087880) (lf 1657385142991847472) (lf 15033172003)) (node (lf 2751782919) (lf 6241820693) (lf 9335178535360133824700) (lf 136353804124246))) (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 140202833862871) (lf 3244363)) (node (lf 14295474325) (lf 21475344432) (lf 8121032807) (lf 117657408552976)) (node (lf 8191210140627843104910) (lf 14027432077) (lf 1859763) (lf 116559507521576)) (node (lf 101716168335497) (lf 8120967255) (lf 141304359002337) (lf 16912449643))) (node (node (lf 9731907717) (lf 9002857885867424759972) (lf 53332690051153) (lf 3490145)) (node (lf 1319049) (lf 14295867589) (lf 909419) (lf 123155772080156)) (node (lf 15100813471) (lf 16040730831) (lf 141303956185273) (lf 15772057652)) (node (lf 1532079) (lf 1810525) (lf 3383707) (lf 1532079))) (node (node (lf 918828891648401540) (lf 11585104751532957909018) (lf 1153045214564843680) (lf 3359091)) (node (lf 981871590655615122) (lf 15503843527) (lf 1957999) (lf 126454441230366)) (node (lf 29140078370853) (lf 123709085556881) (lf 9372081034554964132026) (lf 16912449603)) (node (lf 12684992653) (lf 121510733455517) (lf 3522857) (lf 12684992653)))) (node (node (node (lf 872488965) (lf 3288703017) (lf 53332690001951) (lf 3375425)) (node (lf 1220629) (lf 4228341791) (lf 13208337187768711561254) (lf 3383707)) (node (lf 8117288054694580748428) (lf 1695949) (lf 1007667) (lf 1925155)) (node (lf 6912532487) (lf 1098999269653364932) (lf 1720444884832075838) (lf 15033262176))) (node (node (lf 11208302727) (lf 12550840499) (lf 140202833862815) (lf 3391829)) (node (lf 99516339626117) (lf 21475229728) (lf 16712016103) (lf 136349106503696)) (node (lf 2214846481) (lf 15906611405) (lf 2040053) (lf 11275165736)) (node (lf 6789194545579406164104) (lf 6376104027) (lf 141304291885280) (lf 138555109113976))) (node (node (lf 11342585993) (lf 9002857885867424645268) (lf 12986944728738600452128) (lf 3359079)) (node (lf 12416458889) (lf 14295801989) (lf 1958123) (lf 136349911810076)) (node (lf 123705863938193) (lf 16040845519) (lf 140754200363192) (lf 14227767363)) (node (lf 1053944579064430754) (lf 68725987057749) (lf 3391773) (lf 1053944579064430754))) (node (node (lf 113810124972175) (lf 12819325083) (lf 15906709731) (lf 3375481)) (node (lf 51129505521691) (lf 15503777927) (lf 8523735087) (lf 139648580960286)) (node (lf 99517413531813) (lf 6107619411) (lf 208915598884956) (lf 117661971955796)) (node (lf 4228259887) (lf 123709890928797) (lf 3309867) (lf 4228259887))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 121510330736797) (lf 3424565)) (node (lf 7674638256168252850312) (lf 139100906021045) (lf 15906414757) (lf 3506553)) (node (lf 10478164980977407000588) (lf 13356277897) (lf 1076488969238724782) (lf 1597475)) (node (lf 12148121765) (lf 14698602707) (lf 141304224653501) (lf 136353669906516))) (node (node (lf 13221568645) (lf 401425) (lf 69825364418591) (lf 3522881)) (node (lf 46732801122309) (lf 8523341871) (lf 131407143297191) (lf 86871082516496)) (node (lf 10551960982613844549658) (lf 1794243) (lf 2007267) (lf 16912449571)) (node (lf 1035923583015338118) (lf 1761367) (lf 141304358887647) (lf 15435915366))) (node (node (lf 13356032135) (lf 29140480991253) (lf 122609976598687) (lf 3539287)) (node (lf 1302663) (lf 811075) (lf 15638257833) (lf 10940022812)) (node (lf 6509830173) (lf 5436465223) (lf 16980549813) (lf 12080144436)) (node (lf 8560118009301034107016) (lf 16846135515) (lf 3293443) (lf 8560118009301034107016))) (node (node (lf 42333143965709) (lf 12416622761) (lf 141302345490593) (lf 3309933)) (node (lf 10404369013426501148690) (lf 14295801989) (lf 8389500973) (lf 92369580261406)) (node (lf 417827) (lf 6510223437) (lf 8389615675) (lf 15033983072)) (node (lf 11879686309) (lf 68725718556749) (lf 3178789) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 11745419407) (lf 9298167940976811344028) (lf 3359031)) (node (lf 1220755) (lf 139100905971869) (lf 1099005867595432100) (lf 3375485)) (node (lf 121506840682651) (lf 114362498449544) (lf 7315529777) (lf 14228414548)) (node (lf 1368103) (lf 1744981) (lf 9445872513900345131196) (lf 126458199326806))) (node (node (lf 11074183301) (lf 97318457409680) (lf 140202833862875) (lf 3293511)) (node (lf 117110136283283) (lf 140200551768223) (lf 1071984270166769830) (lf 9664225296)) (node (lf 10671579279) (lf 14027432133) (lf 2056403) (lf 98967321215016)) (node (lf 10920688686960707141640) (lf 122060220809414) (lf 1153061708313116862) (lf 139653412798566))) (node (node (lf 11342520455) (lf 169328347742228) (lf 9371954918370892693662) (lf 3318163)) (node (lf 14429708423) (lf 1859779) (lf 16712016041) (lf 13087506460)) (node (lf 88521357631633) (lf 7449862223) (lf 2039929) (lf 123157382692916)) (node (lf 1532077) (lf 14698569883) (lf 3449251) (lf 1532077))) (node (node (lf 112710479126669) (lf 136351858458792) (lf 1153045214564942032) (lf 3457393)) (node (lf 120407060603027) (lf 12027664488512300269574) (lf 15906480301) (lf 116558836432926)) (node (lf 1466531) (lf 123709085573265) (lf 16980598971) (lf 1925315)) (node (lf 12684992677) (lf 139103322218715) (lf 3408169) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 1450033) (lf 53332690034719) (lf 3506487)) (node (lf 1728659) (lf 1135011022429847708) (lf 61029942616103) (lf 3506557)) (node (lf 103914654638221) (lf 127557309071496) (lf 1657384043480219696) (lf 15033720928)) (node (lf 6912548903) (lf 12544200348022960848916) (lf 9445872510601273245884) (lf 138552827412566))) (node (node (lf 1105927) (lf 3557187603) (lf 123710025162911) (lf 3293515)) (node (lf 12147925125) (lf 21475344416) (lf 7047274537) (lf 123154966773776)) (node (lf 1318945) (lf 14832738501) (lf 1728691) (lf 117659019165736)) (node (lf 101716168319113) (lf 8120967253) (lf 141304358969569) (lf 16913358972))) (node (node (lf 11342520453) (lf 9002857885867424759956) (lf 6510338081) (lf 3514795)) (node (lf 1515681) (lf 1679557) (lf 876643) (lf 126454307012636)) (node (lf 123705863954577) (lf 14966972615) (lf 140754200461544) (lf 136351522422836)) (node (lf 1925295) (lf 68725987057755) (lf 3293453) (lf 1925295))) (node (node (lf 918828892453732493) (lf 12819341499) (lf 1153045214430625952) (lf 3391859)) (node (lf 981886983818403986) (lf 13893165191) (lf 8523735143) (lf 15771877406)) (node (lf 29139809902597) (lf 15101206673) (lf 2072701) (lf 16913031292)) (node (lf 15906349229) (lf 139103053766813) (lf 3162411) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 401453) (lf 69825498701903) (lf 3408193)) (node (lf 29139004465171) (lf 8523341883) (lf 13208364209916567142438) (lf 3408255)) (node (lf 8117414157133615939732) (lf 1679555) (lf 811059) (lf 1335403)) (node (lf 96218610196615) (lf 990909030104334484) (lf 1720444884831944766) (lf 15772418144))) (node (node (lf 13355786375) (lf 12148170899) (lf 140202699612375) (lf 3490133)) (node (lf 117108525670533) (lf 1597507) (lf 1908967) (lf 138548129792016)) (node (lf 53328528793617) (lf 14832738445) (lf 16712114389) (lf 15771959336)) (node (lf 8560118009301034123428) (lf 8255168603) (lf 141304291852512) (lf 139654620758136))) (node (node (lf 1187977) (lf 170428463464486) (lf 141302345490653) (lf 3408231)) (node (lf 101165808386184) (lf 1613957) (lf 1925347) (lf 138548935098396)) (node (lf 15100813457) (lf 14966972559) (lf 1153058410180968632) (lf 14228676692)) (node (lf 3288703013) (lf 53332555767837) (lf 3490077) (lf 3288703013))) (node (node (lf 927837191354310790) (lf 12550824091) (lf 15906660549) (lf 3408249)) (node (lf 51129237069845) (lf 127008023109831) (lf 140203773452495) (lf 11274616867)) (node (lf 11611218085) (lf 5839151123) (lf 208915598770268) (lf 123159530176596)) (node (lf 7449485359) (lf 139103322218701) (lf 3326251) (lf 7449485359))))) (node (node (node (node (lf 1204357) (lf 11879702671) (lf 139103053717661) (lf 3473717)) (node (lf 7674638256168252833928) (lf 139100906021021) (lf 1099008067021586628) (lf 3539321)) (node (lf 10478164982626875768844) (lf 15638077637) (lf 1144045712696787118) (lf 1335363)) (node (lf 11611185285) (lf 14430134419) (lf 141304224522429) (lf 138552693194836))) (node (node (lf 10000375941) (lf 97318524493969) (lf 69825364353055) (lf 3547567)) (node (lf 10537312403) (lf 8523341855) (lf 1071984270166999238) (lf 10939924496)) (node (lf 10805829787) (lf 1053962173398220994) (lf 2007251) (lf 16912769148)) (node (lf 1384489) (lf 6376054855) (lf 1153061709118554334) (lf 15772467302))) (node (node (lf 22541129293831) (lf 169328347856932) (lf 140202699579551) (lf 3178841)) (node (lf 1761439) (lf 1614019) (lf 2040041) (lf 92369446043676)) (node (lf 6509830161) (lf 6376005711) (lf 2007253) (lf 13087703092)) (node (lf 10994736881380318609442) (lf 14832853147) (lf 3326211) (lf 10994736881380318609442))) (node (node (lf 24740957888517) (lf 136901614280873) (lf 141302345474257) (lf 3375473)) (node (lf 102815008792731) (lf 1630279) (lf 13429788191944845393964) (lf 98966650126366)) (node (lf 811043) (lf 12396644407632502292496) (lf 8523833403) (lf 15435874371)) (node (lf 12685025453) (lf 68725718556701) (lf 3227941) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 16040452263) (lf 9298167940976811278492) (lf 3408183)) (node (lf 10403094675) (lf 139100905906333) (lf 1099008066618687652) (lf 3391869)) (node (lf 121506572230805) (lf 1044949476048404616) (lf 1657385143260479568) (lf 14362001443)) (node (lf 3154452519) (lf 5704933397) (lf 9445872513900345000124) (lf 14362173526))) (node (node (lf 13221666949) (lf 1466419) (lf 123710025195679) (lf 3342663)) (node (lf 10537312389) (lf 105015844126878) (lf 1071983720075411622) (lf 13087408144)) (node (lf 12819095707) (lf 14832771277) (lf 2056371) (lf 11274838056)) (node (lf 10920940892388331929636) (lf 6510272597) (lf 1148555359906676926) (lf 16643981419))) (node (node (lf 1122439) (lf 101716973740197) (lf 9371950412022486253726) (lf 3375457)) (node (lf 117658348568710) (lf 1613893) (lf 1925227) (lf 116558702215196)) (node (lf 123705863954589) (lf 14027448519) (lf 25233924200) (lf 126455917625396)) (node (lf 1925293) (lf 16846119067) (lf 3514795) (lf 1925293))) (node (node (lf 95118293049477) (lf 4228341787) (lf 1013431976714698912) (lf 3482023)) (node (lf 120407194820755) (lf 12027736546106338197510) (lf 139104127393965) (lf 117658348077086)) (node (lf 1859747) (lf 15101206733) (lf 17114816731) (lf 16643981379)) (node (lf 11611185293) (lf 123709890977949) (lf 3424553) (lf 11611185293)))) (node (node (node (lf 873787397950718084) (lf 3288719401) (lf 53332690001999) (lf 3522871)) (node (lf 12013756563) (lf 1564735) (lf 13208364209916567371846) (lf 3539325)) (node (lf 121506572181645) (lf 647245) (lf 1007715) (lf 15435874339)) (node (lf 56627600613383) (lf 121510330785941) (lf 2089087) (lf 139652339056726))) (node (node (lf 4765048839) (lf 483379) (lf 140202833862863) (lf 3342667)) (node (lf 14295408773) (lf 175926021586976) (lf 66527500754985) (lf 126453501706256)) (node (lf 18144022470673) (lf 15906480325) (lf 1126034062429536434) (lf 123156577386536)) (node (lf 128105521160357) (lf 189122443133012) (lf 141304224751841) (lf 17046683755))) (node (node (lf 1122437) (lf 9002839869819446395028) (lf 6510321697) (lf 3539297)) (node (lf 1515657) (lf 13758931077) (lf 1007723) (lf 10469859356)) (node (lf 10805813393) (lf 16040714439) (lf 140754200461496) (lf 138550545711156)) (node (lf 1532067) (lf 53332555816989) (lf 3490067) (lf 1532067))) (node (node (lf 918828892453707908) (lf 12685107355) (lf 13060772241828601151522) (lf 3539315)) (node (lf 981886983952621714) (lf 15503909063) (lf 7449927759) (lf 136350046027806)) (node (lf 10773096719422698307588) (lf 1008921229322190992) (lf 1711436586065690716) (lf 17046683715)) (node (lf 15906218125) (lf 123709890928845) (lf 3195179) (lf 15906218125)))) (node (node (node (lf 4630618117) (lf 3288670225) (lf 53332689936415) (lf 3440961)) (node (lf 46732801122323) (lf 516143) (lf 13208364209366475784230) (lf 3441023)) (node (lf 8117414155484147122316) (lf 1794253) (lf 679987) (lf 1925283)) (node (lf 127005338443943) (lf 1098999269653364884) (lf 1720444884026638398) (lf 136354475212896))) (node (node (lf 11208351879) (lf 12550824083) (lf 122610245099679) (lf 3359063)) (node (lf 117110136283269) (lf 565315) (lf 15638257833) (lf 139647641436176)) (node (lf 6509830175) (lf 15906480269) (lf 16712114357) (lf 136350717116456)) (node (lf 8560081976655523119240) (lf 8255135771) (lf 141304157634784) (lf 139654889193596))) (node (node (lf 11342585993) (lf 20804255794) (lf 123710025212065) (lf 3424615)) (node (lf 1269787) (lf 14295867589) (lf 2056427) (lf 139648446742556)) (node (lf 1335331) (lf 16040714383) (lf 2056315) (lf 14362001475)) (node (lf 7315267629) (lf 68725987057741) (lf 3522845) (lf 7315267629))) (node (node (lf 6493974569610265067656) (lf 16845856923) (lf 15906660517) (lf 3424633)) (node (lf 51129505521685) (lf 127008023044231) (lf 140203773452463) (lf 11275624488)) (node (lf 99517145063557) (lf 14430150867) (lf 139105067180253) (lf 126458065109076)) (node (lf 4228243495) (lf 123709890863261) (lf 3457325) (lf 4228243495))))) (node (node (node (node (lf 1335429) (lf 16040468655) (lf 139103053652125) (lf 3506485)) (node (lf 1204243) (lf 103915996946589) (lf 1099008067021586596) (lf 3187075)) (node (lf 88521223397525) (lf 14027366537) (lf 7449976881) (lf 1597603)) (node (lf 12148056197) (lf 14698569875) (lf 139104127525053) (lf 139652204838996))) (node (node (lf 11074117765) (lf 97318390276241) (lf 105785658228184424664121374) (lf 3227973)) (node (lf 12147925139) (lf 8523341855) (lf 1071984270166999206) (lf 92368640737296)) (node (lf 105014166282395) (lf 7315529805) (lf 2007219) (lf 17046683683)) (node (lf 26940786663461) (lf 1540282755446358086) (lf 1153061709118554302) (lf 136354877866086))) (node (node (lf 22541129293829) (lf 169328347856916) (lf 140202699514015) (lf 3178845)) (node (lf 1761415) (lf 1630403) (lf 16712016041) (lf 98966515908636)) (node (lf 10625756950164884652048) (lf 6375989319) (lf 2007221) (lf 116560312827956)) (node (lf 1433773) (lf 14967070931) (lf 3350935) (lf 1433773))) (node (node (lf 9887797121270329483268) (lf 16711622837) (lf 141302345474209) (lf 3408241)) (node (lf 120407194837147) (lf 56630687948871) (lf 16980484301) (lf 10603749406)) (node (lf 1351843) (lf 15101206735) (lf 17114833147) (lf 15436636262)) (node (lf 11879686285) (lf 105180088500219139439820828) (lf 3309861) (lf 11879686285)))) (node (node (node (lf 1597575) (lf 16040583343) (lf 9298167940976408625308) (lf 3424567)) (node (lf 1269907) (lf 851282596235411612) (lf 1099008067021340836) (lf 3416479)) (node (lf 103914386186381) (lf 127556637982856) (lf 1657385143260479536) (lf 14362632278)) (node (lf 56628003282983) (lf 51132995624981) (lf 9445872513899808129212) (lf 15772336214))) (node (node (lf 13221798021) (lf 434227) (lf 123710025162959) (lf 3162443)) (node (lf 12147990677) (lf 175926021586976) (lf 1908841) (lf 116557896908816)) (node (lf 14966579355) (lf 15906513101) (lf 1859795) (lf 13087604776)) (node (lf 10920940892388331929608) (lf 8120885333) (lf 141304359002361) (lf 16644923512))) (node (node (lf 9731907717) (lf 6936804533563976614036) (lf 1843297) (lf 3473761)) (node (lf 1515669) (lf 1459208065340948484) (lf 893035) (lf 117658213859356)) (node (lf 10805829777) (lf 14966989007) (lf 141303956283577) (lf 12080472116)) (node (lf 1433763) (lf 9224371956933029675162) (lf 3547567) (lf 1433763))) (node (node (lf 112710479093893) (lf 8254873627) (lf 1153045214564941984) (lf 3539313)) (node (lf 837756402579759250) (lf 14430101703) (lf 1135037413930401964) (lf 123155906297886)) (node (lf 1351717) (lf 14027432081) (lf 17114816699) (lf 16644595832)) (node (lf 15906218149) (lf 139103053766869) (lf 3457321) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 401455) (lf 69825498701911) (lf 3359035)) (node (lf 14161240211) (lf 516155) (lf 13208364209916567371814) (lf 3359103)) (node (lf 6936696433977169445004) (lf 12175328519692063703106) (lf 1007699) (lf 15436374118)) (node (lf 6912598055) (lf 121510330671253) (lf 1720444884832075870) (lf 126458870415456))) (node (node (lf 1122439) (lf 417811) (lf 123710025097375) (lf 3178833)) (node (lf 14295670933) (lf 175926021586976) (lf 8121032745) (lf 15771762704)) (node (lf 2214846493) (lf 13758931085) (lf 16980582645) (lf 126455112319016)) (node (lf 128105521225897) (lf 1794139) (lf 141304291885304) (lf 17047576702))) (node (node (lf 11342520453) (lf 9002857884217955877012) (lf 6510223393) (lf 3342691)) (node (lf 12416458901) (lf 1745093) (lf 1941739) (lf 15771861020)) (node (lf 15100813469) (lf 13893165199) (lf 136905574121656) (lf 139650057355316)) (node (lf 1925307) (lf 68725718605909) (lf 3293467) (lf 1925307))) (node (node (lf 87420906365063) (lf 16845873339) (lf 1892579) (lf 3252619)) (node (lf 1286173) (lf 14430036103) (lf 7449927727) (lf 138549069316126)) (node (lf 10773132750418740527108) (lf 5839167571) (lf 208915598884972) (lf 17047249022)) (node (lf 3288719399) (lf 139103322218709) (lf 3244331) (lf 3288719399)))) (node (node (node (lf 2483200005) (lf 401449) (lf 69825498701855) (lf 3473729)) (node (lf 29139004465157) (lf 516127) (lf 128108608413863) (lf 3506559)) (node (lf 8117414157133615890572) (lf 1695939) (lf 1666398938913718322) (lf 16643981347)) (node (lf 127004935774343) (lf 1098995421161226388) (lf 141304358985967) (lf 138553498501216))) (node (node (lf 1368199) (lf 837768498751226002) (lf 140202699612319) (lf 3424599)) (node (lf 1302675) (lf 581699) (lf 16712016103) (lf 86871887822876)) (node (lf 2214830097) (lf 8707854109071898083468) (lf 2072821) (lf 138549740404776)) (node (lf 8560118005452542083208) (lf 14967087323) (lf 3227907) (lf 8560118005452542083208))) (node (node (lf 1384585) (lf 20804157478) (lf 141302345490641) (lf 3457383)) (node (lf 32437673631771) (lf 117111747289221) (lf 1941613) (lf 10603487262)) (node (lf 303139) (lf 1712209) (lf 8523849851) (lf 14362894422)) (node (lf 7315234853) (lf 53332555702301) (lf 3522847) (lf 7315234853))) (node (node (lf 7674566190327676371080) (lf 9224227824150620029082) (lf 15906709701) (lf 3449251)) (node (lf 51129505521677) (lf 8486466157489704943750) (lf 140203773255855) (lf 12080021539)) (node (lf 12148088997) (lf 14698586323) (lf 141304224719037) (lf 14227955796)) (node (lf 7449468967) (lf 139103322218653) (lf 3375413) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc3dfc29f0565 0x1de41d8877a8f83 0xecc1d787888f87 0x149c12c47c38f86) (w 0x157c2cd424f849e 0x45a293c2a704b3 0x166a3e2c1eb03da 0x15400a47c78a2e)) (q (w 0xcdc03847c9809a 0x164c290858e8f97 0x164e22083aa8b1f 0x97a31ec6990c79) (w 0x182a3e6c4990a36 0x107c29347cf8d32 0x1f4e347868c8fa3 0x12262448523091d))) (q (q (w 0x1662247c18d04b5 0x14ac2d247d589e6 0x41c04680ee8faf 0x47c13a80f4820f) (w 0x146412e47d98232 0x1a7430987db8b36 0x18fc32085cb0b9a 0xe84292839a8c7f)) (q (w 0x1624295839c8737 0x8bc12e43a18a82 0x1f7e2b385888fbb 0x1a6434b47e18a82) (w 0x15e42cd868b0fc7 0x523f2c55f0846 0x1a43f3c0bf0186 0xb641cf47e980fe)))) (q (q (q (w 0x199a3f6c0bd0fd7 0x199e28685750fa6 0x1f7e29b85af0fbd 0x1fbe29e85430f71) (w 0x19e22ecc68f0bb1 0xe723f8c6970d32 0x14dc2ad47f3816e 0x1d542da82690996)) (q (w 0x156e3a9874b0e56 0x16323fac68f0c35 0x19c428f47f78ace 0x14ec2a946718ba2) (w 0x132c2d785588ff3 0x98c133873c8ff7 0x1ffe2d785528ffb 0x1442301c67f0c05))) (q (q (w 0x1fec3ce48018962 0x1fee3d087350f3e 0x1562401c7cf0bfd 0x1a3c31c48058996) (w 0x20262648484900f 0x1942405c2f50951 0x1fd430046518ca6 0xef413780e2901b)) (q (w 0x9be29b855481c7 0x1d4a1dec2d10731 0x1ff63fe872b04d2 0x1fca407c5670b15) (w 0xa842cd48118a92 0x205634c86189027 0x186240bc5b10fed 0x206e12d88198f9e))))) (q (q (q (q (w 0x180c125481d856e 0x1b1240fc2af0c3a 0x762410c6d904d2 0x2dc366482382f2) (w 0xb441cd48258d8e 0x9261178248904f 0x20a632c86990cc9 0x20ae29e85370ea9)) (q (w 0x176a416c4cb0aad 0x15043c145db8b9a 0x2dc3c3482f8a6e 0x192c31948318eae) (w 0x20ce0e283170bf2 0x17ee0e285c70bf5 0x20d6300868f0cf5 0x1d1a41bc37d0739))) (q (q (w 0x209641280af0162 0x20e6187832b0621 0x5241dc68f0c01 0x181a3b7c7210ede) (w 0x1a5a41ec63b0ca6 0x205615b8697902a 0x163231dc6530c75 0x524377446388c6)) (q (w 0x5a40df483f82ae 0x19fc33e484182ce 0x1534422c61d1087 0x11ba424c2b7108f) (w 0x1962425c15107ee 0x9a43a046598d32 0x213e2b483ce909b 0x11c22fcc5f90389)))) (q (q (q (w 0x1e72428c1510872 0xf3a429c73504d2 0x5242ac38701d6 0x304370c6e10dd2) (w 0x1bb2374c0c5018e 0x1ba4387875f0fce 0x1c2c3f386ea90af 0x206415947e78eb6)) (q (w 0x180e301869090b3 0x15e2348c67f0d21 0x100c41346038c06 0xc4c196839a90b7) (w 0xe0419287c905a2 0x16b42dc485d86fe 0xc941df83ef0786 0x21741cf839d05a2))) (q (q (w 0x2a400a485d858e 0x2176163885d016a 0x20415c821d0d61 0xc0c18080750c36) (w 0x180424582d30b92 0x1b3c0a180a1048e 0x217e17a84a1093e 0x1ac4376814b0fd1)) (q (w 0xae4159821d053e 0x51404186b08297 0xc0c180814b0266 0x4f442b414b858e) (w 0x186c0a5848a8fd3 0x8bc12386010b92 0x218610f82b88297 0x46c225814f0f95)))))) (q (q (q (q (q (w 0x15a42c18855023a 0x3ac3c985af0b02 0xb4c26f83250af6 0x1724346848b090e) (w 0x52c1c888610c36 0x1fa43c7844f058e 0x87c40e40eb800a 0x52e2d787950542)) (q (w 0x140c480eb10bd 0x33c105822f0e66 0x824101885d0ef2 0x1e3c13481a1038e) (w 0x113c0b484a305e2 0x155c2a982670e92 0x10c24f84a105ea 0x5bc26f848681d7))) (q (q (w 0x180434682450af6 0xf64430861b0b92 0x52e117814b0f26 0x1ac4367806900f9) (w 0x52c09981450286 0x1de407587c9002a 0x82c104820310ba 0x99c39981a10e92)) (q (w 0xb1c2ab855304d2 0x10c0c58169089e 0xbc425084a3093e 0x3ae29c82f50f1e) (w 0x52e14f881b0f81 0x1a2c15984550af1 0x96c30586990c32 0x1d1a105c55f0542)))) (q (q (q (w 0xa8412d444b84ce 0xa8442c825a8f93 0x20763fa868c9037 0x82c3c3485f8566) (w 0x1e1410485a7045e 0x9a429085370342 0x5a42ac85530896 0x1a3c2f548638316)) (q (w 0x206412f48658c02 0x21a6306825e90cf 0x1872435c0ad01b5 0x97a436c5ed0cfe) (w 0x17fc2e8c5d10c16 0x13ba437c22f048a 0x5bc243848b066a 0x9a40d081c710de))) (q (q (w 0x5a429c85570896 0xeb43c084a10316 0x21be021849f01d6 0x1a7432087c7074d) (w 0x183c30985cb0b9a 0xa8420b822f04b6 0x16bc2ab87870896 0xb94431886f0a6e)) (q (w 0x128c24f80430316 0x190a075c0eb075a 0x112e30a83a70b9e 0x10c0b482f110b9) (w 0x74c10484a3093e 0x5a422782690342 0x14ec2a985570086 0x122a075c49f01d6))))) (q (q (q (q (w 0x100c1cd44a385ae 0x17362b385a48b97 0x183e34e867f0c1d 0x16fa3e3c59b04b6) (w 0x217600085f70cee 0x121424581ef09dd 0xa2614481d890c7 0xa222f6c67f0bd9)) (q (w 0x1a342bc42898506 0x208c12a486f8b92 0x21c617188629047 0x18c2439c22f0489) (w 0xfcc1e746318cee 0x8e40ec487581ce 0x21e6273848490ef 0x8f611e856b0a69))) (q (q (w 0x96a43dc51b04b5 0xa340ec487d845e 0x171c2e2428d850a 0x171e32986408b8b) (w 0x1f1a320c2a110f9 0x15a429a47c78542 0x2206345857890ff 0xaca441c85f0af1)) (q (w 0x221e1238885901a 0x762444c21f056d 0x20742bb456f8ade 0x15da446c2b91117) (w 0x141c2bb488f89c6 0x224e117881a9123 0x16fe2e085bf0001 0x12122e0c5390909)))) (q (q (q (w 0xbc0c448958672 0x17c62e785f0912f 0x96c30ac5cf0c29 0x226e0ce81d89133) (w 0x712304c5cf0c11 0x17dc0e2485d90ba 0x227614a85ac8bef 0xa06143828103b1)) (q (w 0x208a44fc81d0af5 0x9de26e852d04ee 0x193c335c66d0cd5 0x89e11381d89047) (w 0x19ba11ec3850479 0x173e31185130b9e 0x121a04ac095047d 0x14642cd48a189d2))) (q (q (w 0x17ba452c7c91147 0x13742b745ef8cda 0x229e14f82608adf 0x18e2454c5670b4d) (w 0x8bc12f46398fea 0x22ae171848a8feb 0x22b62af82a11105 0x21f2446c21f1119)) (q (w 0x14642bc485990b2 0x180434688af848e 0x181c45745c98b92 0x13c03f46018d26) (w 0x1a4e29d85568d1b 0x182e30586990bd1 0x1cfa458c4050739 0x9a42ac48b384d2))))))) (q (q (q (q (q (q (w 0x22de14f887c916b 0x166a442c8850489 0x9ec29a48b9854a 0x1a434648bb84fa) (w 0x22f613a82908d1b 0x9a445fc05f01b5 0x230e11182b49183 0x155a462c21d0571)) (q (w 0x204a463c2670a7a 0x232620b88138abe 0x91a465c5390aa5 0x206413048039006) (w 0x127c46548cd856e 0x2346219846c919f 0x122c01084eb0311 0xdb416983130b82))) (q (q (w 0x155c13482410a72 0x218c44b848691a7 0x71c469889789de 0x5a42ab82690342) (w 0x9042da87b70086 0x1e84250849f0a72 0x1d5a469c8cf01d6 0x234e24f88d3118e)) (q (w 0xc4a46ac5390aad 0x17040c4832f00aa 0x225c29c82d30916 0x6943cd81690a72) (w 0x5a40d081c7118e 0x16bc250849f0086 0x234c2d980eb034a 0x214c2ab44a1919e)))) (q (q (q (w 0x16cc075849f0a96 0x127e25088cf11a6 0x127a250c1491181 0x108c45c449f8a72) (w 0x165e2798596912f 0x37e06f80e11065 0x155245cc67f0d39 0x11dc25448cf8a76)) (q (w 0x10bc1d548d38972 0xe0c21483aa91af 0x236e21c85a891b3 0x47a46ec3550a09) (w 0x12fc2ab48df83da 0x19a633f866891c3 0x2cc06d802104a9 0x2396211852691c7))) (q (q (w 0xfec473c36d08e5 0x22e645c865c91d3 0x11ba32fc66d0cbd 0x21aa475c42907da) (w 0x108c37b486b80aa 0xe4a476c7930f7a 0x12e446a483d907a 0x1a46348867c91df)) (q (w 0x682072c0e504fd 0x1df2104c209007e 0xec254427f89e6 0x23c605b839e8077) (w 0x23ce291853104a1 0x148e291853104a9 0x23d62a4837d11e1 0x247bc33d00e9))))) (q (q (q (q (w 0x18406f45c58b8a 0x18609a8101020a 0xa4a06fc2a50fc9 0x61c12a47e583a2) (w 0x1a5c2ce48f98a8e 0xc4215ac2b511f7 0x19a433e48fd85f2 0x1400180cc8cd3)) (q (w 0x1a7c2e383a68cfb 0x2406279850e91ff 0x240e14a84f10b59 0x188a06fc3e501bd) (w 0x157c2bc46238c4a 0x241e16b839e920b 0xf601c803d00f9 0xe7a32ec67f0cb9))) (q (q (w 0x205444b467f8046 0x177a40ac2a50abe 0x231435145df8c4a 0xc5c3188626912f) (w 0x120c12a42cf859e 0x1fcc1cd83a10a66 0x1232241c0b707ee 0xaa42d446278a52)) (q (w 0x1f2a318c56f03b2 0x5a410440298052 0x8fe0b5823e8413 0x14022b8c4dd0ae1) (w 0xb1c17f450189b2 0x140e26c850285ff 0x6821c4c2c90711 0x5a40d141a182d2)))) (q (q (q (w 0x141626c85048347 0x622277c4d709dd 0x9ec04a418982ce 0x1f2e26c88dc812b) (w 0xbaa272c4cf09c9 0xafc17642eb857e 0x11d6269847485db 0x5da0bac15f02e9)) (q (w 0x1514251417782be 0x1fce29f88a08947 0x22aa346c1550d19 0x152447848a18a8a) (w 0x9de29082769157 0x2438c54510e1 0x175404440018b86 0x170e2f981c48113))) (q (q (w 0x7820e2c5f50389 0x185c13841e18bfa 0x1756317831684e3 0xc5a2f9c633062d) (w 0x195c23a43178c6a 0x17d6339851e88eb 0x9c228fc6750a3d 0x1a3c2fa42718d32)) (q (w 0x78633681e08beb 0x1772044c6530111 0x1a1c2e145dd8c4a 0x175634385d48b87) (w 0x17920e2c6890389 0x192c2e945e58cee 0x175e32585d68ba7 0x19222fec64b0c55)))))) (q (q (q (q (q (w 0x192c00046178c96 0x17ce32585f28003 0x52312c76b0029 0xb2400a431f863e) (w 0xb1616280148593 0x52315c7030029 0xb1c00a42bb8576 0xb2e1658014858f)) (q (w 0x5218dc31b0029 0x1cbc00a43238646 0x18ce3ad80148c5f 0x5231ac7730029) (w 0x1d7c00a46498eee 0x194e3b380148c97 0x5232bc7630029 0x1ab400a466d8e8a))) (q (q (w 0x5636580148ce7 0xc92009c0130649 0x2419246758e0e 0x3e00783248013) (w 0x1892192c71d0ce9 0x5ac04a46258e3a 0x18ae0ae862a812b 0xb2a15dc7050575)) (q (w 0x59423a42cb82da 0x11d637e862e82cb 0x18d2317c70b0c65 0x1ca432446338e4a) (w 0x1926387864a8c6b 0x195a325c7170ca5 0x1c0433646538e26 0x19b635286728caf)))) (q (q (q (w 0x123200ac6c30029 0xf44297857b09be 0x19ce2a2839b073e 0xaba33ac8470571) (w 0x19de14f87dd1032 0xb22343c2a51091 0xe741cd838105b2 0x2172344c54107ee)) (q (w 0x91c0b982330462 0x4c3b742338496 0x1a3e3d78009001e 0xae434cc5c90c35) (w 0x972352c0a107ca 0x185412e46ad853e 0xa9c47286a10d87 0x10d400746cb845e))) (q (q (w 0x7cc2c647038856 0x1c7615387dc8e0f 0x8bc2a68835048d 0x1d1642282b28e5f) (w 0x1d6e05480b508e9 0x17342d4820f0559 0x13cc3a6475f8ace 0x1d9e11786ac8ec7)) (q (w 0x1f023b5c2231091 0x5f412a4773908e 0x20d61c082c48eef 0xa7c11788030fb9) (w 0x21763348512908b 0x16a246ec02b04a1 0xd8c18b48f18ace 0x8e4072436386c2))))) (q (q (q (q (w 0x133c268850e81cb 0x5840af81ac9213 0x10f41c188749217 0x198c27248758ad2) (w 0x10ec34744e58be6 0x24360c984988cc7 0x243e153841f0b39 0x1632488c2f30615)) (q (w 0xbbc2c943398672 0x245620083bc9227 0x18d248bc19104bd 0x24663db8009001e) (w 0x246e03480510109 0x14400483690109 0x177c091491d80d2 0x1f6e3f187da923f))) (q (q (w 0x133c26a85770f61 0x248e04c839c9243 0x15e2492c4d50ae9 0x15243f649278ac6) (w 0x324065876e8fdb 0x7e40fd85989253 0x7ee17a83aa83f3 0x5a426c820d0511)) (q (w 0x249626789249257 0x1292496c29504b5 0x137c2c4492f85ea 0x24ce01782c49263) (w 0x24ca14cc2990565 0x15942cc493382ce 0xe7c199840c8acb 0x24de00982c6926b)))) (q (q (q (w 0x4c004800f0c91 0x21b40d749398f1e 0x14a42d6486d856e 0x24f630a82609277) (w 0x2ae2a480ab120d 0x167249fc6230565 0x1f3c3ed49419172 0x166e3f1859a8fb7)) (q (w 0xc420fdc37d03f5 0x217c482494385ea 0x251630a866090bf 0xaca441c3e11105) (w 0x4c48c488b9116 0x1f8c45249198f6e 0x203a4a3c7cf114b 0x14b412a49498b5e))) (q (q (w 0xbbc17b89368a5b 0x18643e7825c926f 0x11624a6c5191297 0xdf43f648239046) (w 0xdbc16a8312929f 0x138c44f82b892a3 0xbbc22183aa913f 0x126024831092a7)) (q (w 0x6823edc2a10fb5 0x255625484a5041a 0xdd2028c05112a1 0xc224a8c3111072) (w 0xada4abc3110046 0x256615087db0c32 0x94a4adc1931199 0x83c28148dd91ba)))))))) (q (q (q (q (q (q (q (w 0x257e47885cd12bb 0xc2a19cc3391291 0xa7c4664949806e 0x107c15282b492c3) (w 0x258e1cb8256856b 0xbaa4b2c3510a09 0x65c12d4035806a 0x66412f4967853a)) (q (w 0x25ae21d83aa92d3 0x127e252849f094d 0x23c07a496d8b2a 0x103c18e840a92df) (w 0x103e1b384708817 0x157c3334971886e 0x17d434d466789e6 0x25d628185a692e7))) (q (q (w 0x36a137c5b504dd 0x16cc2aa497780b6 0xcec08a807492f3 0x1fc04181e7004a) (w 0x45629d839e804b 0x79e02a80b301b5 0x79c05f80c308e9 0x1174231497b8e56)) (q (w 0x118e1fb839a88bb 0xea4bec63b0725 0x14e44bc403b8072 0x157c437869a92ff) (w 0x260602780da90df 0x23524c1c04d0591 0x13cc2ce4985898a 0x79c05f8474930f)))) (q (q (q (w 0x262e01b80da9313 0x3ae25280eb094d 0x17024c6c477090d 0xe6a4c7c4b908ee) (w 0x11dc075499185ae 0xdf41cc49938972 0x265e16b8398932b 0x96a4ccc3f70b1d)) (q (w 0x19e24cdc16102c6 0x11dc29a499d8f9e 0x12cc24c499f8a72 0x1844396865f0326) (w 0xafc14f825d04d2 0xb641cc49a18586 0x268406286e69347 0xf2c1d582f50eca))) (q (q (w 0x1dd24d0c22f0792 0x14ec4d149a58542 0x26841338742934f 0x217e42f87749343) (w 0x16a442f49a98b66 0x9e409b829f1352 0xf3407b83e501de 0x21aa42fc6e70792)) (q (w 0x1dc442f86c902ae 0xf144d3875904de 0xbd43b249a98796 0x18643e782610326) (w 0x554355821d056e 0x107c4ac49ab90d6 0x16bc10f877512b3 0x26b609e85370aaa))))) (q (q (q (q (w 0x1b24441894d0f81 0x4f44d687711356 0xa9c091494d853e 0x1f4420f86a10bbe) (w 0x26a44a687608fa3 0x23c15d80c50dce 0x26841e483cb0756 0x268426588d4929b)) (q (w 0x24ca4a6c94d0e5a 0x268612782530476 0x26a636480e70dcd 0x269623785b31349) (w 0x108c4d5c63f074d 0x26be04682ba935b 0xf2c29d89a7073a 0x13142a949b1878a))) (q (q (w 0x26d61d687589367 0x26c44da49b78a76 0xf944be8600936b 0x26d43b085b50ee2) (w 0x1d0c36482bd0582 0x16624bec9b10eb2 0x26d615888919122 0x19c430d869b0d16)) (q (w 0xb0c160822f0bea 0x1b22345c2a10abe 0x55c4dcc6e701be 0x1d0c13381e702a2) (w 0x16d43ba87710d16 0xeb43b049bb8b66 0x1d643ae89b31376 0x1d724dec94d1362)))) (q (q (q (w 0x25344d88759075a 0x1dd44dc8770937f 0x16cc2da885501da 0xf344de89b30576) (w 0x1d844d887590eba 0xf241e2894d137e 0x26f605088449373 0x215407686c90dce)) (q (w 0x3b61e283c9079a 0x2840a8897d08dd 0x26c43ac86c910be 0x217e1e483c50e86) (w 0x217c0ab89bb08dd 0x1d0c3b880ed0576 0x1d844dc853d0a6e 0xf244d88759137e))) (q (q (w 0x3b64a6875d078a 0xafc472842311fd 0x544237485f8582 0x26ba4a6c5b511ff) (w 0xb641cd497d816a 0x1d624d8c0bb135f 0x25f41ce49b98766 0x26fe1b9846c9377)) (q (w 0xf2c4dd49c182b2 0x4fc4d449bb878a 0xf244df49a98272 0x1ab437349c3878a) (w 0x27161d7875d018a 0x1d944e3c4b10a99 0xeac3e782f50cf2 0x1d641d7875d138a)))))) (q (q (q (q (q (w 0xf2c2a2822f0eda 0x1d0a4e2c0ed0792 0x1dca4e2c9c50a8e 0x1b9c36489c98962) (w 0x12c43b549cb8eca 0x55c4e186ab1352 0xeac17a87651396 0x26ec3ac83af0eba)) (q (w 0x1b9c14f83c90796 0x270e4e280ed0eda 0x26ec4e5c3af0eb1 0x1db44e180c50eba) (w 0xaea4ddc9c501da 0x271604789c385b2 0x25f41e289cd8736 0x27461d8875c939f))) (q (q (w 0x1d841d989cf0eb1 0x3b6076876d1376 0x26ee27d82f10949 0x273e131817f049d) (w 0x2248fc91f0c85 0xaec07882d90b96 0x314489808f0ed2 0x22022e5c97d06fa)) (q (w 0xb0c160822f0ce2 0x1d0c16b88aa9103 0x1dd41be855f1102 0xe7a2e5c3d10b96) (w 0x172c3b88541138a 0x25f44e6897d06fa 0xec43ae83b30eb2 0x1f622e5c0ed0ec2)))) (q (q (q (w 0x3c400487d980de 0x3c24e2c7690576 0x11b24e9c15702a2 0x27124eac42f06ce) (w 0xaec06280f1015a 0x11dc49749c593aa 0x271604789c493af 0x27164e2808f13a5)) (q (w 0x26b616082bf1359 0xb0415f891f074d 0xebc4138758923f 0x272c4be89cc93b3) (w 0x172c07689c50eba 0x4c00482ba938b 0x28441e8246939b 0xaf4160822f107b))) (q (q (w 0x27761d7875c93b7 0xbbc4efc2db0615 0x3c41fe800906ce 0xebc3ae8055018a) (w 0x278604782bb0ed2 0x61c4f1c26b01b5 0x14bc24680210302 0xb8c0e5839f09de)) (q (w 0x3b415d89d301e6 0x25c48349d38a8a 0xfd41fc854513a6 0x152c4f0875907ee) (w 0x172e07685cb138a 0x1d6405989db0e85 0x4344be82bb0d92 0x27141e885cb011a))))) (q (q (q (q (w 0x172e0508246821b 0x271617a847712a9 0x19ca4e9c1ef0311 0xafc48649e185ae) (w 0x8ec15d49e58586 0x279e1278253030e 0x2ee04680bb0575 0x18c419c84470011)) (q (w 0x3c40e581d104ea 0x14dc3b4870501e6 0x1a220e5c5670b5e 0x163413a80f30176) (w 0x16d41fb89a70a56 0x18c615d85370e0a 0x26ba344c419123d 0x26aa4f4c0b5080a))) (q (q (w 0x1d7420b82c1057e 0x270c08a837d1357 0x27a40e587750542 0xaec3188761016a) (w 0xe4c31c82b28c63 0x18e615e82c10142 0x1d0c46ec26711b9 0x9d43ba82a10c72)) (q (w 0x3cc0e583db0286 0x23720e5c5370d92 0x20b231cc5370516 0x186444448dd84d2) (w 0xa844e1c25d0f9e 0x8bc29b88dd0e5a 0x1b9c06289aa93d3 0x18e43a189e9027a)))) (q (q (q (w 0x1d920e5c1cb0542 0x14dc4d94639897e 0x1dd44f4c5af1357 0x18c43ac82bb0396) (w 0x72e076810d0eda 0x11cc21b832f0011 0x10dc47480088c63 0x3cc0a683ff129a)) (q (w 0x16d43b4827501ea 0x534318846e929b 0x163c2c6856b01ea 0x16d429b876907fe) (w 0x5444b8456b929a 0x16341fd80090c63 0x15ac07980f104fa 0x72c3b085b5129a))) (q (q (w 0x1db429b80ed0ed2 0x279a0e5c2bb021a 0x3cc14580b904ce 0x3b40e5809504f6) (w 0xaec086876d0a6e 0x9ee1b584708397 0x23c22b5c26704a5 0x12fc2a9494d8b5e)) (q (w 0xaf4160883c93cf 0x72e04781ca907b 0xcce1ce8333073d 0x36a49ac9350739) (w 0xe6a4f5c055024a 0x154443882e3112a 0x16a2438c53b0ed2 0x157c3ba8871025e))))))) (q (q (q (q (q (q (w 0x15ac3a189eb1102 0x3cc078827504f2 0x14cc29780970592 0xf844be89350a56) (w 0x1d843b887050d92 0x4b42d448958a76 0x1a22097c0cd025e 0x4cc0a486e7053e)) (q (w 0x1dd4438812e8d13 0x99c3a188810abe 0x37402a868901b6 0xaec05d81cb0ee2) (w 0x14bc295810d0eda 0x26ba097c37d0eba 0xaec05d812f07a2 0x4343b6853b0fd6))) (q (q (w 0x1faa05dc2bb0176 0x2ec44a412f8a76 0x3b4086876d0396 0xa7c48f40bb8ec2) (w 0x2ee04780ba8d13 0x1f44346813b0d55 0x3c43ba835b069e 0x254c48983ab0dce)) (q (w 0x1dc407680dd05de 0x1d8404782bb0396 0x1fae4a582b286b7 0x8bc438c29f027a) (w 0x9d42b587431103 0x1b9c07880f5015a 0x1db43b080ed018a 0xb242998525021a)))) (q (q (q (w 0x1d74382835b070a 0x15ae062875c86b7 0x20e244ac21d056d 0x1dd249ac2f5097e) (w 0x4ec28187d10b5a 0x14441c86ab0752 0x2402a8935098a 0xaec0e8827d04f2)) (q (w 0x3743b4808f12de 0x1d741ad856b0dce 0x1d84086876d01da 0x1cb2028c1cb0ee2) (w 0xeb402840ed84d2 0x1463b080bb0eb2 0x2ee13e82790b51 0xd6e133868b0e85))) (q (q (w 0x1dc434588c70e85 0x16cc465456b895e 0x15ae257856b0eea 0x1d7414f844b0fb9) (w 0xafc21c84310dce 0x26ca3e8c4110582 0x25be2d989358a72 0x25fc1adc35b0eea)) (q (w 0x1db40e580510ee2 0x22e424a497d821a 0xb0c15f84f30faa 0x27ae31182b0935f) (w 0xa844d788ef0ec9 0x15ac4be87750abe 0x72c3b8805106b6 0x247a028c10d0eda))))) (q (q (q (q (w 0x11b2086c2a70846 0x122a0e5c35f07a2 0x15ae0c3835b85b6 0xeaa48fc5b30aa5) (w 0x4f415b497d8082 0xa844c349ed853e 0x27c61be897c93df 0x12524f9c4b3135d)) (q (w 0x1dd427982a11282 0x27d616182bf0b5e 0x12a24fbc0c700a1 0x14844f349f9807e) (w 0xff400784fb0b4a 0x1da4079814d08de 0x3ce2d980bb0016 0xf142d4812708dd))) (q (q (w 0x3ce2d980f3079a 0x16942d484fd0559 0x2ec07980f5079a 0x2ee2d980510016) (w 0x48a079c1330d11 0xdc4355829f0272 0x190c2ef80f308e6 0x1b9c07883fd074e)) (q (w 0x10441e484390e06 0x3741608769057e 0x14405d85b30016 0x62205dc9f70eba) (w 0xb74242848b09d6 0x14d41e58389001e 0x167c13488c7012a 0x155c23b899309f6)))) (q (q (q (w 0x144001800b0ed2 0x12fc05d876113ee 0x1d844fb875d136e 0x12fc4db85530176) (w 0x27dc3ae80bb0ec2 0x167427889928177 0x105c2e3869f0542 0xafc20b8123874e)) (q (w 0x12fc46344eb8582 0x1dc434587430bbf 0x1dd427587610b6a 0x1a2625f88ca89d7) (w 0x27dc3ae80bb09d6 0x13ae150825c8177 0x1044235469f845e 0x11fc2a949fb86be))) (q (q (w 0x25d21d0c3a108c6 0x11340e8827d04f2 0x11cc1e4834f01ea 0x3ca07ac00b08de) (w 0x3ce37380dd0822 0x9e62d2895d0b51 0xf3413c810d0ee9 0x11ac1b68367001e)) (q (w 0x1da407a813301e6 0x1d74373876101ba 0x1c0c42f877481bb 0x1dc4007836708e2) (w 0x3c41ff83fd0216 0x2c3b480dd078a 0x3763ae86e70ec2 0x16d43ba885f0ee1)))))) (q (q (q (q (q (w 0x1d7437380dd0b66 0x9942ab40dd8ec2 0x14f4079c72d095e 0xa843a189f3135e) (w 0x1dd43b8855f0d16 0x1f2207ac5b30b6a 0x1464085c6610c2a 0xafc27989f3093a)) (q (w 0x43615081930586 0x1d8407a855901da 0x1cb213ec0bb0eca 0x9f426583cd821a) (w 0x9e213ec0bb0eca 0x148446d812712e2 0x1dd421c84c50aa6 0x1d8406e80f504fa))) (q (q (w 0x2ec3b289f700a2 0x3d616b848481bb 0x142093c5370aa5 0x64c453427d8186) (w 0xe9c3218615089b 0x127615f82c10832 0x201413287670e85 0x190c30a849d0e5a)) (q (w 0x9f43738419074e 0x27dc3ae82c1057e 0x99606e80bb0eca 0x91a13ec41713dd) (w 0x14ec416449d845e 0x1d644aec26910bf 0x22e44f24975875a 0x19ca13ec4b304fa)))) (q (q (q (w 0x914123816f0132 0xb5c11786090fa6 0x27943a186610cb6 0x1dc426284b3118e) (w 0x1d6413e87750b5e 0x9f64ba872d075a 0x19cc45cc099048d 0x231c3a182d7045e)) (q (w 0x992339c771098a 0x2ec3b280dd04fa 0x94a05dc9f70eba 0x22ac1cd85330b0a) (w 0x9962a2890681bb 0xdf413ec5411229 0x150405888b0920f 0x274248ac37d1163))) (q (q (w 0x25d605d876d13ee 0x12a24f7c2f9061d 0x27de17c8477033e 0x1aac4d482230571) (w 0xf141e4846d06e6 0x1f0440c86ac8793 0x55c37386c90d57 0x26413249a982a2)) (q (w 0xf2430d883b048e 0x20443a1822f1352 0xf2c3b683af0eb2 0xf16063875d078a) (w 0x1d6405880c301e1 0x2c063875d075e 0x27f61fc89908793 0x30c07883af0eb2))))) (q (q (q (q (w 0x1db4063875d0792 0x25d43b083c50016 0x11b2028c0510176 0x2dc4c840bb86da) (w 0xf161be899681e3 0x15321e4c37d1021 0x279432c89758cf2 0xe724ffc7650e5a)) (q (w 0x3c4e64a018702 0x31c4ee49cd8ed2 0x27341b389109407 0x3c41f483f505ae) (w 0x280e0268a030eb2 0x1234502c1f509dd 0xe0416481870062 0x2dc1fb88ab0a5e))) (q (q (w 0x151c07883f505ae 0x12ec26489fe940f 0x281424489ff895e 0xc2c17789dc9413) (w 0xfac1e74a0b86ce 0xc42458a090a52 0x10a415d80b3030e 0x151c02880c10706)) (q (w 0x281c3ac8a0b139a 0x27744ff87051406 0x1c145018a070eb2 0xdb44ff83129413) (w 0x3044ee49ff9412 0x1d644ff82db0576 0x27765018705140e 0x272c4ffc38104c9)))) (q (q (q (w 0xaec05380c10eba 0x272e50189dd00aa 0x213a4eec4770915 0x10bc4e64a038852) (w 0xa841584a078852 0x10ac2b683ce9413 0xd3c1a885aa9417 0x9140b789e08b57)) (q (w 0x19ec30487d3141b 0x1cbc2a680990d0a 0x283e1fb8771045e 0x1d9416b82f10611) (w 0x273450784af0962 0x1b22507c3f507d2 0x1b224edc15713b6 0xf441fe8a11907a))) (q (q (w 0x285602a89de9427 0xbbc06380c10576 0x20f436483ed139a 0x284c1e883af0eba) (w 0x283e1178a0f0eb2 0x2732509c3671399 0x20f4364836707da 0x284a364c32d07a2)) (q (w 0xcb4364875907d2 0x26a2364c22f141e 0xd9c2368743045e 0x1c7241ec7430d92) (w 0x1dd43ae844b8896 0x10dc21a842f0dce 0xb0415f883d0822 0xafc225483d8e86))))))))) (q (q (q (q (q (q (q (q (w 0x12bc397444b8582 0x283e02683131353 0x26405a80a90576 0x27344ec836d05a2) (w 0x20f43a186c9085a 0x1f443ba49d99396 0x1d0c4ec86e70896 0x149a225c4111396)) (q (w 0xb0c160855f12e6 0x149c48387708a4f 0x10a43738775139a 0x112c3ae84330862) (w 0x20f43a1822f0822 0x14ac2c4444b9396 0x1504195832f0732 0x2642ff82468a4f))) (q (q (w 0x14842ae839d0ce2 0xb0c160837f079e 0xb241b68a0e8fa3 0xe6c1c08099016a) (w 0x27342a282dd077a 0x20f422587050fa2 0x272c3a1822f0d92 0xa9c12e43bd80a2)) (q (w 0x3142fa86e70c1a 0x282c1e787750aba 0x14416182c10706 0x272c3a186c9045e) (w 0xef43ac83af0eba 0xe444d483108897 0xbbc4ea89db01a2 0x1b2422589cd06ce)))) (q (q (q (w 0xebc3ae89cb0e86 0x1d7450383bd0eb2 0x112e1de8759075e 0xb542fac0550615) (w 0x31c06083a90576 0x112c1b683af0eba 0x221a1d4c3bd0eb2 0x5441c886e7053e)) (q (w 0xea4236813313b6 0xef43ac844b06da 0x272c3a1822f0d92 0xef626288c68753) (w 0x112e133853d0aa9 0x16d43ba868b0ee1 0x26bc3b2468b8b66 0x11b2364c4af097e))) (q (q (w 0x20f61fe87d1829a 0x25ce1e883ed1421 0x232e1d488cb0ed9 0x1d0c45b88510dcd) (w 0x64c4f286610c2a 0x12bc29c897904ce 0x3b41d4876d1196 0x1db429c877512f2)) (q (w 0x9a43b640ed8752 0xf3607683cd0752 0xf3408688050e59 0x18e41d4876d01da) (w 0x3b61d4876d1196 0x3ca1e6c1f309dd 0x1dc42af89af13e6 0x177c3b240f38a7a))))) (q (q (q (q (w 0x1dd43a182a101e6 0x3b42d985b50d16 0x25f2076c3a90eda 0x1b2446340f38706) (w 0x1dd44d287430abe 0x11942d984690d16 0xea43b684c50aa6 0x8bc4b9446581da)) (q (w 0x14ec1e787430eb2 0x119429085250a7a 0xea43b680511426 0x16d44d5405181da) (w 0x1db4028877108cb 0xa9c4d640518752 0x10ac21687750dce 0x281c1a7875d139a))) (q (q (w 0x155a028c0ed00a2 0xdb402842a78982 0x99c2aa405181da 0xea610f851081db) (w 0x1cb408681230ec9 0xb0415f855704d2 0x1443b08417136e 0x12fc4fa8764821b)) (q (w 0x105c2dc810d095e 0x24d402887610b2a 0x5bc4398742821b 0xeb43ac84a3118e) (w 0x1824028876108ee 0xafc25f83a70c86 0x5bc33941238582 0x17c430487d3035a)))) (q (q (q (w 0x12cc24c86610cb6 0x9a4396821f0326 0xb0c15f83ad0eb2 0x1dd42d780510ec2) (w 0x1d94086c935021a 0x26dc26285570246 0x155a091c0510ec2 0x1d844db84c5021a)) (q (w 0x20ec122410d80a2 0xae4251861b02de 0x87c1d684530eb2 0x9a43a1872d045e) (w 0x4343b28477118e 0x1d844db84c50aae 0x2552086c12300a2 0x12fc17a812393f2))) (q (q (w 0x97a229c4770583 0x279433084698c2a 0x114c3b281930966 0x4343ae82690e5a) (w 0x43626288d5045e 0x43608683bd0e85 0xef629d80b1106d 0xaca24cc2f10621)) (q (w 0x30415d44c18286 0x190e16c8639818e 0x1d74339c37d04c9 0x1db402887610762) (w 0x12bc187468b821a 0xaec02682f70e5e 0x2d405483970e86 0xec43ae8099016e)))))) (q (q (q (q (q (w 0x4343b680510ec2 0x1443b089b90d16 0xe6a15dc10d0eda 0x18e215dc2bb0c86) (w 0xecc3ac82bb016a 0x4343b680510ec2 0x1db4028876113a2 0x2dc41b4051821a)) (q (w 0x122c4e98484821b 0x27fa15dc5250a5e 0x87c15843978152 0x190e09b86748c73) (w 0x1a2e29b85af0aa9 0xe62364c05f0625 0x952373c3f70a82 0x163a3b2c0b70a92))) (q (q (w 0x87433a458f84e6 0x5fc05382548ee3 0x7b40c447758a8e 0x24009862e9197) (w 0x39246ac781001e 0x2cc31740e58552 0x8e41284973814e 0x14dc2ab49a582fe)) (q (w 0x26ae01781889353 0x26b60a2813d0d45 0x26be04e80a30b89 0x26de1f583831405) (w 0x26e61b3836d001d 0x16240f9827303b1 0x15141e249cb8b1a 0x25ae1c1896a878b)))) (q (q (q (w 0x42f2891702e9 0x15ea4e6c5f90bee 0xd7428149d183be 0x274412249d38422) (w 0xa424e8c7d31076 0xbb2148c1c703a2 0x182c48543438686 0x58c12249d58f92)) (q (w 0x87c4ea415f82be 0x276630c82b093ab 0x1b020afc83b02bd 0x87c485414b8296) (w 0x152405e87768d83 0x17bc340854c817b 0x2796257854c93b7 0x2dc4f9c3af0e11))) (q (q (w 0x2cc31549f58e3e 0x182c3e449f9814e 0x1c7c2da85548c17 0x11c41a880089407) (w 0xfac06080d30c56 0x23c410789cb07f6 0x16c421885670b9a 0x1b02503c71902ba)) (q (w 0x271438a46c1896e 0x19e42a684af096a 0x281c39387c90f9e 0x99c131871f0df6) (w 0x31c2a1816302c2 0x281e3e78974938b 0x93c12981ef10ed 0x23c41078289101e))))) (q (q (q (q (w 0x5742d884310b9a 0x1292407c5430e32 0x11dc4e784a91256 0x12bc258871505ea) (w 0x19e4360854d0df6 0x1f2430887cf0bde 0x58c0b0880f0e4e 0x280c4e280c713f2)) (q (w 0x27ca407c543138a 0x203c38685430906 0x97a241c26f0e3e 0x160c4d24877933a) (w 0x1fcc243819d03b2 0x17c23b817f037e 0x57425784b10e2a 0x1bec2a685430e32))) (q (q (w 0x1f3c2f786790d82 0x16c439387c90c22 0x584137871f0906 0x182c360415d82c6) (w 0x58c0b085b10e4e 0x1c2421c884a8907 0x229c1d787270dbe 0x5842f487cf0f92)) (q (w 0x1bec24186c102c6 0x57413382630e3e 0x15520aec80f0e1a 0x18aa241c2670a86) (w 0x1c244a780c70182 0x15561d883b30e1a 0x1c44241860b8e3e 0x12bc2ab448382ba)))) (q (q (q (w 0x155438f82670e33 0x203e0ae87110a86 0x5842d789d50e4d 0x574388860b02c6) (w 0x2682305c80f0906 0x43405b8585018e 0xecc386870911ea 0x98c24185430762)) (q (w 0x574388860b0df6 0x5764a08496821b 0x1bec241c54311b9 0x436086871f0c16) (w 0xa84305c60f0b31 0x203e26f898c8e13 0x1c66133853d0e31 0x17a2425c4cb118d))) (q (q (w 0x1bec10f890b0ba2 0x1c640b181611096 0x1c6632c84968ba3 0x242e2e883b10e3d) (w 0x1b7a495c5d113e9 0x22fc0a881570296 0x24ac0b1816104c6 0x15320a5c90b0e22)) (q (w 0x174438f890b896e 0x1b02495c14b0df6 0x1bec49586850be2 0x52e2e8871f0296) (w 0x10c4393855f0f8d 0x1c8c0b181610822 0x4360a5870d021a 0x1c542e884b10e3d))))))) (q (q (q (q (q (q (w 0x1bee43b854c8d83 0x1c7c0b181610d82 0x155438846c18ba2 0x1c322aac5d10e3e) (w 0x1dda388c14b018a 0x27e44aa862b04c6 0x30429285330a5e 0x1c3436083ab018e)) (q (w 0x12bc2aa810d0296 0x266c3e786790a9a 0x1c7c38886df053e 0x1c3436082f50ba2) (w 0xe04055410d8296 0x4340af86fe8157 0x4360b1816110d2 0x11ca0a5c32f0909))) (q (q (w 0xa94159415f869e 0x157c34a857882c3 0x1556134855682c7 0x36a2e8c43108dd) (w 0x10c41d5462b80a6 0x39c2b885348d83 0x5922b8c8bb012a 0xcf450241658586)) (q (w 0x1b7e29d88368587 0x265a37fc0b712e5 0xcb4293470d8a8a 0x1c4625f89a88a4f) (w 0x1dd238ac5471349 0x4dc33b471f84c6 0xce62b383388cef 0x220a272c4cf09c9)))) (q (q (q (w 0x4f415a47238286 0x1c9e10d889e856b 0xce238fc23b0e3d 0x8bc23443398b5e) (w 0x16c42e647758326 0x20de0c9825e8f8f 0x89a434c37308e5 0x1c540df81c30406)) (q (w 0x21ec24b422782fe 0x21de11b825e8e2b 0x82a43dc0b31301 0x57c237420b845e) (w 0x220e1ff859082bf 0x227e0fb81ff0a21 0x8bc45dc94b0561 0x1fc42a6492b8542))) (q (q (w 0x236617a88d88fe3 0x223c10d89eb0d29 0xdc41b580089283 0x25ce27485889297) (w 0x8ca030c10d00c1 0x4342e24233821a 0x16fe08685be8b8b 0x17e2000c10d0001)) (q (w 0x4342fd45f9821a 0x17de08685f68bf7 0x7122e1c10d0b85 0x43441941c5821a) (w 0x260608689ae9067 0x1b4a086c10d1399 0x107c3ed498d922a 0x4f415282b30c32))))) (q (q (q (q (w 0x267625d89d69337 0x1a824d2c0010bf1 0x42f3493f927e 0x105c2ce45e782ea) (w 0x2400786529353 0xc5a4d7c79b0026 0x146c24b43178b8a 0x2736196830a938b)) (q (w 0x273e0fa81f3023d 0x12ac44dc1691135 0x91c00f85e693ab 0x61424445e7848a) (w 0x71c0e8828e93af 0x67c17e84a893e7 0xf9405088ae85fb 0x1f02457c7d31076))) (q (q (w 0x2d41cd49f59032 0x12ec07a49f985b2 0x3d626d84d70a8a 0x21f2501c08b01b5) (w 0x157c3ea4a058326 0xb5c2a28484941f 0x1892508c4db09ae 0x20ca509ca03018e)) (q (w 0x64c0d74a1789c6 0x286e2648a109433 0x121250ec16f090d 0x7344d5c4871356) (w 0x18920e6c4db09ae 0x1a1a50fc0a70166 0x2341634a21826e 0x1854452402d805a)))) (q (q (q (w 0x1b9a046c6850cf2 0x10417f48a586fa 0x289602e83129447 0x289e3db84450b59) (w 0x136426e84310b59 0xa8451386f29453 0x136426e8295053e 0x187442189c6944f)) (q (w 0x1ffe29b87fe9457 0xa4a406c80d0561 0x28b61288255015e 0x18b2517c05b0621) (w 0x1e02175c2eb0b8a 0xb9451745c5875e 0x8a60d282288c5b 0x16b22f2c5e50bed))) (q (q (w 0x28be14a86f30872 0x1712046c08d0a99 0xebc3d74a31816e 0x24f649e86849467) (w 0x28a251ac1930542 0x3140eb81d3055a 0x75e27b883283a7 0x1f3c156c21f13b1)) (q (w 0x28de30a87dc9453 0x28e61508a0f0d42 0x73251dc18b0c81 0x73646385390aaa) (w 0xe6408a80b10819 0x73626281cc8aab 0x1a5e50786970561 0x62251ec16f0919)))))) (q (q (q (q (q (w 0x8c41224a3f8056 0xa6e14d85648463 0x13742a1828b1105 0x6442df428b89ae) (w 0x87c28944d78bee 0x29062af85969107 0x1692521c21b0561 0x8b43bb4a458b7a)) (q (w 0x30c12e8a1f0c4a 0x87c39d8263017e 0x150c31186150562 0x1a142a647778f66) (w 0x29260e687af148f 0x108c525c7db12e9 0x1ebc52487770de6 0x284a3bbc2a1039a))) (q (q (w 0x56c02c826310f6 0x1dac10f86b70e76 0x4dc15b81cd0f5e 0x1a1431180c50de6) (w 0xa843bb878f0a9a 0xa2c36b81cd0f5e 0x27ac342428b8f66 0x1ebc3bbc54d0d6f)) (q (w 0xf4423747b3839a 0x16dc3d985070aea 0x19ec3e985730b2a 0x19e43f1855f0b32) (w 0x10440e687af0a9a 0x204c47286f302a2 0x1ebc2a686790fc6 0x141e14582a1039a)))) (q (q (q (w 0x15d628380c50f1d 0x6442df89410bed 0x8d42af8769099a 0x9840ff825d046e) (w 0x30431280170542 0x98c31541ff818e 0x287c31281ff0e76 0x1a1430a80c70182)) (q (w 0x1f8c2af82a10b32 0x1ebc145854d0cf2 0x7fe283878f039a 0x1bcc0ff813302c1) (w 0x153434286230aea 0x1eba0ffc1cd0f5e 0x28ca145c1cd1462 0x185434f44cd839a))) (q (q (w 0x15d62a686850a0f 0x1ebc3cd81ff0ea2 0x1f0436b41ff839a 0x18960a881570de6) (w 0x64c4538a2f04c1 0x136426e80f50f4a 0x185439d84cd0f02 0x7343d7854d0d0a)) (q (w 0x3d63cd81ff0f6e 0x189407a8263117d 0x153414586850c46 0x3d60e687af0f36) (w 0x1534145c6c30d09 0x22740e687af045e 0x1bcc21c84d909ba 0x153434286150d5a))))) (q (q (q (q (w 0x1e6c11781cd0f5e 0x3d43a881ff0f6e 0x3d40e9878e81eb 0x3d63cd81ff0f6e) (w 0x3d40e684b70f5d 0x73425887ae83a7 0x286c2e241ff81ea 0x74c39d81cd0f5e)) (q (w 0x74c497878e83a7 0x7fc3d284db09b2 0x125a07ac0f5095e 0x13cc2cb81d38a2a) (w 0xf4e1e9883283ff 0x69e15881a710f9 0x7343d783b101e9 0x7f41008496899b))) (q (q (w 0x4f406286f289b3 0x153434286230566 0x3d40e687af144e 0x2252266c4cd0f1e) (w 0xecc3d744db828a 0x121a07ac0f5039a 0x28c2df41cd8a7e 0x3d4508878089bb)) (q (w 0x144207ac4cd095e 0x23c21a5c34b068a 0x87c48444cd8b62 0x135426986708b8b) (w 0x18960b8824a89a7 0x1afa315c4f90b39 0x9c465467182a2 0x126a379c48d0daf)))) (q (q (q (w 0x4fc33a473b8326 0x14a629484848ea3 0x7623b4c4e90311 0x3d414641d981ea) (w 0xa0607a8280851b 0xa223c0c0f510c5 0x3d4004428981ea 0x3e07a800e8013)) (q (w 0x1c0a009c0f50025 0x3d448e470381ea 0x1e6e07a89368f1f 0x26e23d2c0f51395) (w 0x3d411347af81ea 0x1ece07a894a844f 0x226a3dbc0f513a9 0x77c0bb40f581ea))) (q (q (w 0x218e05f863283bf 0x17e244dc0090cad 0x4c319489d853a 0xdb41b389189197) (w 0x4c007864a9213 0x174185491d8012 0x24de2618308925f 0x2506009800f1135)) (q (w 0x252e004801308e9 0x1d7a4dcc2ab03b1 0x1a401849cb8472 0x27ae28c824493ab) (w 0x232a4eec4bd13b9 0xac2465c009001e 0x179e12285e703b6 0x15e2508c157117d)))))))) (q (q (q (q (q (q (q (w 0x59c12a49eb93d6 0x19c43684a1382d6 0x16406d4671907e 0xa34112807c9437) (w 0x1a408c811f0256 0x8962d8846e8257 0x29605280ad0ca5 0x169250fc5e302e9)) (q (w 0x3c00a4a2786aa 0x252a517c0090026 0xf6c36e494b801e 0x28ce27b85109463) (w 0x16624c4c98b1311 0x13e42874a4989f2 0x293e0578a10949b 0xc2528c7cb094d))) (q (q (w 0x29562448a538586 0x295e1b682d50615 0x45a52cc9d30261 0x16bc3fb4a5b80da) (w 0x29760bd87f28fef 0x297e05f80c30edd 0x1a3a530c3ed0d1d 0x392531c36b06e2)) (q (w 0x1a3a072c1d90ade 0x1fcc115456f886e 0x80c14488f3044e 0x17c26481bf0386) (w 0xcd4277422782fe 0x23ce24584870fe7 0x29960578281049d 0x299e12e85190b31)))) (q (q (q (w 0x93c11c817903b1 0x285a0bcc28104a6 0x16d4402423989c2 0x29a605f8656942f) (w 0x29ae1f683fd0025 0x16b2036c06d0061 0x13ec3e344ff89fe 0x29861fe8a608f8f)) (q (w 0x29b621584350d1d 0x29be1f583fb1281 0x218a526c2171499 0xd3417f48638186) (w 0x1a3a538c30f0626 0x59428f4a7386da 0x2fc31a41659302 0x80c0d1451f8186))) (q (q (w 0x80e0e181bf0347 0x172a4c0c42b0d1d 0x9a44024a759076 0xba41738316900b) (w 0xc5e0cc89a485d3 0x28ea53aca750c19 0x1ae20e0c1c10f9e 0x246e10982231236)) (q (w 0xdbc09583f30f1d 0x84c111891b0d72 0x514461412b8e42 0x246e26489f68f1f) (w 0x24aa4fbc0790105 0x28436c8a5f0256 0x4ae0a8805f0132 0x1a3a0bac5e502e9))))) (q (q (q (q (w 0x1a3a51dc3eb07f6 0x23a4237897107d6 0xa5c14e89a494ef 0x29ee474879c94f3) (w 0x25c64b8842d0d1d 0x29da44ec2971139 0x261a53bc79d02a2 0x29ec4b84a7d854a)) (q (w 0x25c63ce815114ee 0x139c16985290b11 0x28436e45298a7e 0x169c1ac88f094ef) (w 0x189411943598ace 0x29fe0f581888b4f 0x14fc24287690915 0x2a06026876e8ed3))) (q (q (w 0x2102541c4b70e81 0x13f4253484180be 0x2a1e25b872a950b 0x2772544c4b70e6d) (w 0x7fa545c2db0302 0x1820ffc6590fc6 0x12a2030c10500c6 0xb4c43c406394a2)) (q (w 0x294602a8a8090f3 0x2a064d581eb090d 0x2a364d581e3090d 0x45a154c2a91371) (w 0x140c45449b983ea 0x139c2038588951f 0x2a4e19384e49523 0x2a3a54ac15708e5)))) (q (q (q (w 0x9cc1474a8f86b2 0x2a6611785ca952f 0xa844064a9b8da6 0x20a41d44a9b9536) (w 0x13d40eb48298e76 0xdbc035833e83af 0x2a7627382d3080e 0x21a254fc98108dd)) (q (w 0x4e436c86b907fe 0x2a863ce8133026e 0x1d4a551c1710489 0xd644c04aa59256) (w 0x27cc27387a50b52 0x14fc39088170b12 0xe224c0c5b10ace 0x220a04bc0970796))) (q (q (w 0x203412343898cd6 0xce2406c22f0542 0x12dc2e243398a6e 0x293e1318a4e8b8b) (w 0x15aa553c15b137d 0x14fc548456b8a8e 0x240625889009523 0x2862076c53b01d9)) (q (w 0x8dc0444a19896a 0x39614080e48113 0x5e2113c263044d 0xaf416741799426) (w 0x8e62678238857b 0x75a15fc2bf05d1 0xdec04441d789a2 0x14dc2da89e68113)))))) (q (q (q (q (q (w 0xba61338710859f 0x22621bdc5ed0359 0x261c0ae86a10a36 0x27a43d0415d89e6) (w 0x49e2da81268bdb 0x17b61d684650bd9 0x17fc388c7cf0d3d 0x261e2118a7c9133)) (q (w 0x1d2c39a821f1019 0x49e2f68127075a 0x261a2f6c21f1535 0x49a4c3c7dd0c1e) (w 0x251439d4127898a 0xa840ae83a504c2 0x1e5c27984b30326 0x99c34587a105d2))) (q (q (w 0xba61d68735075a 0x49e093826704de 0xe9625080c30149 0x702250c2a1130d) (w 0x172c40685ff0426 0x128437783a50da2 0x1e5c265805f045e 0x9a429b82a70ff6)) (q (w 0xeb409381a50ab6 0x49c1348a170ae6 0x15ba093c1270906 0x13418841c1885a) (w 0xdb41b38008874b 0x16b414a84da8adf 0x261e25981ac928b 0x2762509c721044d)))) (q (q (q (w 0x297c37a4a178fb6 0x1eec406875294fb 0x2a6e093873d043e 0x49c3dd82a1142d) (w 0x285e1528a169553 0x11dc25d856b14bd 0x1f3c13081930f4e 0x2aae15082b10c32)) (q (w 0x2a6c55484230dea 0x49c3dd873d043e 0x2a7e0af8a9e9537 0x28ec554c435081d) (w 0x1e742d88a7b153e 0xca407082bc94f7 0x201c08281010726 0xabc0b9861b0bb2))) (q (q (w 0xd041ac8295103e 0x1d4c4c083d11476 0x25c437a87ad06ee 0x55c36c81330b62) (w 0x29ec0ad86b9043a 0x1cf41d6879d1536 0x35c12b40e1824e 0x17bc0d6816f04a2)) (q (w 0x64c25988a70c22 0x272c51d87c70f4e 0x1bd42b3845d102e 0x150c0ad86b9043a) (w 0x12ec54240d78b62 0x62c0c987a708ee 0xabc30c87cf114e 0xa7c06b828904a3))))) (q (q (q (q (w 0x56c35c821d01c2 0x25c437a8a7b0266 0x1c8439e8a9b0b62 0x38609383ad0f3a) (w 0x8bc3dd8899048d 0x38215ec1270ea6 0xaf615e81271426 0x25c437a88450ea5)) (q (w 0xeb43ce82bd0b62 0x49c0708a13024e 0x49e10f892a81c3 0xba43d0874b0e6a) (w 0xeb43ce42bd875a 0xaac27f42bd857a 0x13ec4b642ab888e 0x1e72174c4770972))) (q (q (w 0xaf615e83ad13d2 0xaf2223ca770ead 0x21ac52f445d88ca 0xaf4227897089ff) (w 0x87c55245d988ba 0x1b640ab8a7b0f76 0x113c07087530142 0x201e22e873d057a)) (q (w 0xa2410e829f04a1 0x4cc0ad80d70d72 0x1bd4390844f14f6 0x1f8c45186ac81af) (w 0x87c15b86190f9e 0x108c2278aa1054a 0x1bd440380d70f76 0x117439e82bd0bb2)))) (q (q (q (w 0x1cf410f8aaa81af 0x1bd42118a1684a3 0x1eec10f880704a2 0x117439e80d70b62) (w 0x4c44d40d7857a 0x94621a842b0e06 0x1e5c46084a10ce1 0x28440285b50ff6)) (q (w 0x9a41d682a70ab6 0x69407080990ae6 0x35c241853701ae 0x128409586f48513) (w 0x1e740698a7b0f76 0xa243fe80e1075a 0x47a095c0d7034a 0x1edc1b982850052))) (q (q (w 0xb94278830f0622 0x1bd421183a70b3a 0x2a2c23b8a5f14ba 0x4ac3d384c30a7e) (w 0x184c30a85c70d42 0x29ec3dd869f0542 0x28436c80d307fe 0x38404c83770ffa)) (q (w 0x17c1d6879d034a 0x1d4a014c0d70512 0x55c36c80a1044e 0xeb43ce8029117e) (w 0x26406b82890e42 0x12dc39a402981c2 0xa61d7802881af 0x5e2070c2f9058d))))))) (q (q (q (q (q (q (w 0x12c43a6412b815e 0xa160618a6882f3 0x2642144c5b50ff1 0x1da42c082bd8056) (w 0xb5c25185530b82 0x1da4015846288bb 0x11dc25d82d70946 0x12862e985f88907)) (q (w 0x15042b387070fc1 0x11dc25d84a28ab7 0x139c16e848c8b83 0xdb418945c78a82) (w 0x11dc0c088a08ba7 0xfdc1ff86cc8bb3 0x184e1b983128bf3 0x12fc349470385ae))) (q (q (w 0x1ede1c083988e0f 0xb123fdc21f0dc5 0xb74192800f0026 0x5c4086480585c6) (w 0x4a403c051045e 0x10044a0481f90aa 0xd7c441489b87de 0x220e2c4847309be)) (q (w 0x228610f82230d4d 0x228e099815b0cea 0x25b605480b50ca5 0x3a4b8c6770de9) (w 0xa9a4c0c32b06a2 0xdfc1cc42a784d2 0x12324e5c54107de 0x14ac1cc496392c6)))) (q (q (q (w 0xfbc20089ae9427 0x1f5c4088a96942f 0x11ac0ab83510b56 0x11aa51dc43502be) (w 0xdb42354a6986ce 0x2a1629586e694ef 0xe861fb85410741 0x2a1254dc21f0ced)) (q (w 0x15044cc858d08fe 0xc94164447f87ee 0xa2623f82889333 0x44454b89f3151d) (w 0xfdc2a088170ab6 0x156e21a87c688ff 0xe6c06180bf0589 0x157449847c793f2))) (q (q (w 0x1504509858c902f 0x143c27888a89263 0x143e10f87e109be 0xa542878359142d) (w 0x1a04311866b0562 0x1cd410f854d0d0a 0xec43d083b101ae 0x165c40b89008a1f)) (q (w 0x1a0433586790fc6 0x1a143118a088fc3 0x143c39a821f0a9a 0xae206bc3b101ae) (w 0x27e43b442198432 0xc4a287c2d701e2 0x2c41cd48178976 0xdbc1b4894a9153))))) (q (q (q (q (w 0xdbc1b489189427 0x2a16297848c86df 0xb5c02f84c90625 0x133c268850c953f) (w 0x12661b484988a1b 0x27da550c52f10f1 0x132425149f786d2 0xb5c070830e954b)) (q (w 0x3862ec805f072e 0x2aae197832b0909 0x3862e0816701c1 0x9f2556c0bf058d) (w 0xd3417f800f1542 0x17c54f89cb061e 0xb2213ec2d70a82 0x1f043714aa18012))) (q (q (w 0x2d415d4aaf8d8a 0x134020830a9563 0x272c559c2c90f5e 0x27e416b870d072e) (w 0xec439a83f70dfa 0x136628d84d8956b 0x87c12382b10b4e 0x19e431186090cb2)) (q (w 0xcc55bc54d0d0a 0x2644329874b0132 0x1e643b089f901e2 0x278a55cc3970762) (w 0x1e402d8369004a 0x4dc09f86ef0d66 0x962a586750266 0x258c0b789db0359)))) (q (q (q (w 0x22ac0c985330a5e 0x1614368821f004a 0x2ae42028a170b02 0x2ad4258854105ae) (w 0x1532012c3b101ae 0x27ec2884585946a 0x13cc340866b0fc2 0x19a444147e18a9a)) (q (w 0x1504120847f0a9a 0x28ec4a0447f87ee 0x272c4c8847f01e2 0x139c16b893103e6) (w 0x1c3429585410b12 0x228c239447f87ee 0x87c3f0847f1212 0x2ad416b89cb0962))) (q (q (w 0x11fe01283f70a82 0xac412384d90465 0x1444fc86350066 0x7ac51f44d98c4a) (w 0x240426f848d0b22 0x196433585c509b2 0x19e434086230c12 0x1504120854d0d0a)) (q (w 0x87c04c82d70962 0x171c53f859089b3 0xc2c179800f09ce 0x3c432b804d0f5e) (w 0xb5c4e5854113f2 0x1c341c0852f0a56 0x264426c85c787ee 0x1c341c0852f0a56)))))) (q (q (q (q (q (w 0x9423f85b107ee 0x27e45594025956a 0xe0416b89cb0e2e 0x943cb83f70e1a) (w 0x86c48040258762 0x94264827c88ff 0x280432940258746 0x160c54044d992da)) (q (w 0x61c171848c8cd3 0x143c2c080d685c7 0xb5c242848301af 0x12ec07084770a82) (w 0x171c06b4483804a 0x11dc2a082d7090a 0x90401284bb01c2 0x50c44240258906))) (q (q (w 0x120e150874081af 0x143e17a84c30951 0x133c2d7888d0f61 0x1a442a645c789aa) (w 0x1f861be83aa8f63 0xad2441c5250755 0x2a6c37b488d843e 0x1efa451c73f0db6)) (q (w 0x8e42bb47bf827a 0x129c0c5825b046a 0x10843a684f108ee 0x1f542cc8a49084a) (w 0x16cc3ab855f1026 0x107422c4931853e 0x17ec11c8363083b 0x14642b0825b031a)))) (q (q (q (w 0x1c8c2bd89270e4e 0x18643e7829f026e 0x1884328861b0fa6 0x1d2c4b1c3e10f82) (w 0x1f3c3f187d31262 0x1d3c3e086190c36 0x25b616b898e9263 0x10544edc0c50e91)) (q (w 0x17ec11c836308b2 0x123a1b1c74f00a2 0x14642b08363053a 0x19442bc857b124e) (w 0x186c31087cf0fa6 0x87c39382b90c32 0x24c4372814307c2 0x1442a882690e56))) (q (q (w 0x62c130436384ce 0x16642788477094e 0x1d3430c87cf0fc6 0xa8410f86970562) (w 0x1d2c2d987570abe 0x1b1c3aa872b06c6 0x1056133855104d2 0x96c0c6c18d09ad)) (q (w 0x1442bc80fb04e2 0x5c43e986190f9e 0x91c04d824502e6 0xac430d883b045e) (w 0x63443e40fb843e 0x26c07d82718ac6 0x91c30c87cf00a2 0x8bc122817302e2))))) (q (q (q (q (w 0x87c158861b1076 0x157c26f857681f7 0x16cc23b86dd090e 0x5bc07d86d10da6) (w 0x15442a782451242 0x186c3e9883b045e 0xac430c87cf140a 0x1a7c3de40fb843e)) (q (w 0x1f3c07d879f0b66 0x105410f82b10c32 0x1b442d986dc81f7 0x1f8c34a889082e3) (w 0x91c40685ff0c12 0x2872247c55f045e 0x3f426f888508ee 0x135e2af89050aee))) (q (q (w 0x135c283c5070d29 0x1d0451c8737091e 0x1cfc36287350b66 0x15442a7826901f6) (w 0x1cd207dc415045e 0x91226bc483123e 0x8bc30a8609100e 0x86407e857a8bf7)) (q (w 0x20ec44e861b09c6 0x201c48b82450002 0x27c2fd8695045e 0x86614e82970136) (w 0x864306883b1419 0x27c3bd85fb0d2a 0x14404c80a10136 0x1e6414b829d045e)))) (q (q (q (w 0x18863cc88068bf7 0x138c0f080ff0af5 0x1443108001113a 0x18143cc8297053a) (w 0x182434a85ff0f9e 0x91c41d861b0572 0x610f822f0bf6 0x196271806503c1)) (q (w 0xf943bd80c309b1 0x25b43cb40ff87a2 0x6ac1c981930ef6 0x137c0818019003a) (w 0x15e42bd851701c6 0x19444e85d701fe 0x1e64000801702e6 0x18142f7829f0dde))) (w 0x1a54303863b0bb6 0x8bc2fd82470c12 0xc91f043e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2843683974596267405237421277520425668562796550),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(18,139102516093015),(20,16979255381),(22,7342691439533838475398),(26,1468220762757849127),(29,1044962122310688903),(30,6494006103054195196039),(36,1044949476047986823),(40,67),(48,386578382959305066760764996040463898279953),(49,9371990951566763212966),(54,59243748473242993550229637),(68,1932092070642745363),(70,4686017987458051325990),(74,12081062043),(75,117661972979867),(82,1008892638194090080),(85,14295670931),(93,1013431976714674336),(94,7859141737249454235781),(107,3578947602616963858461),(110,636377653753746569048830156948),(111,4686035992510107738141),(112,127558852714665),(114,77075699505508196780597405),(117,9187550532977523703905),(118,140754200207541),(120,14765695157),(121,122060489285767),(122,1040433780048076967),(125,77682782190751096599478334),(131,837758051981418645),(133,197370860421158),(134,51509734935509093607023667549770498052),(138,1121513419298078868),(145,1044962122311188648),(147,8523259945),(149,9002839869819178000541),(151,1121513419297685637),(165,9003056067342652514500),(174,4685941425714630213670),(175,1153045214430617760),(176,175930383532063),(177,237503035449436),(178,71780786478922563354044984573366018054),(184,9482747935964288253980),(186,32038674249289998237212676),(187,1315079681447600132),(188,1035926878462746676),(196,810742502202318980),(198,262463237744544753136515039236),(208,95668787273862),(209,126455716831366),(211,11807312357147015454757),(224,9150598493085333971064),(226,1769972931565568044),(229,1013431972687224913),(230,1139540463667921060),(233,13208422760010325221414),(235,33551491928950896100589612),(236,102266259734690),(239,1315111018065862660),(243,101167217770629),(252,1720444884831576111),(253,127008492937429),(255,15237582619218283315238),(257,70126183868677649702387846),(260,12819169447),(261,572025878662783014),(268,6287856494180808650253691804426261),(274,9408979012007554154656),(275,139100369002658),(276,97318457409577),(280,169328750534692),(281,6247244621162274576897001472032774),(284,37782953658532082238308398),(286,9335151503865355395219),(287,102266662445202),(292,169328347742228),(295,846777897163456660),(296,9408852910117267865652),(300,1720444885033271358),(306,14295908500),(311,139104932864184),(312,421970906664396678492146256585993610215428),(315,621503028255454755554388623508),(316,9445881521098660233422),(317,9445746397715132317841),(318,9335097462868783308969),(319,1035944471051493460),(320,851279847053607069),(322,98966717890612),(324,9445872513349314060476),(325,25300549682),(326,1139514621251829917),(328,138551150149807),(332,175925820129311),(333,210015244632123),(339,136905574113449),(340,1148522919883980959),(341,1148555357825917087),(342,27649359913),(346,572017632325533727),(349,8560239617486827618436),(350,120960574595205),(351,262474421489161483201370275844),(352,1121523315976626344),(353,16913375373),(354,887298196832829572),(355,896305396087570564),(356,950348591616016516),(357,124804368744580),(359,139104932913377),(369,9003074081741430235269),(372,140204444541135),(373,25994783133581884581265412),(374,1468229558850871302),(382,8560329705974398263431),(383,1035945575865442438),(395,2150190453584585906418744278794244),(397,923326993851793540),(399,932334193106534532),(401,986377388634980484),(402,119860593524899),(409,1098995421161300116),(412,1148557009912176828),(417,1468229559052197894),(421,1657381843852976176),(428,1153061709319626942),(429,1099005867595169925),(433,77682671222023288881840157),(439,1144034166146474110),(445,15532626910815719833636),(452,1914089222240337961),(459,1745043),(461,120960574849172),(464,9445872513349314060436),(466,127557309087879),(468,1657385142991847465),(478,1121517267924459677),(482,14765711573),(484,120960709206197),(486,138554371571901),(489,20771337609745775615891122542405337132),(517,1135030266232471708),(519,1153045214564835488),(522,9482761497894420971572),(526,106389051208812818512216095),(547,9371756723147742289941),(549,17181909173),(550,170431214854175),(553,136904701567144),(558,626472924513729497108003061928),(561,1139534415078654100),(562,16980582625),(564,29058547750),(570,756685010740740136),(575,13577375661930608123949),(577,139649251532840),(580,129757942939812),(583,572025876313972756),(588,1044962121035686024),(590,20669964308),(591,9187550532977523703934),(592,1211526577771626540),(593,127558517170340),(608,175928370511901),(614,1148557008301703358),(617,227056332455986),(619,75264635327046115356303400),(621,1441205211233591313),(622,119989023840511190087385094),(626,37480722203628425615786028),(629,20804788274),(631,138554371571884),(639,9150413810862975590520),(640,139654017630414),(641,131407076245678),(642,139654017433774),(643,25569517621),(646,202317321011280),(647,1040455773166313638),(655,139648648118398),(657,1022418282630906004),(659,1153060607123661005),(660,1153060608398819533),(662,9261364504478491115668),(682,5111783788012525185950839473799364),(685,1148557008704381135),(690,1720444884026376251),(693,127558516908165),(695,123709689569413),(696,5152356034860137990009735825563803),(698,69827109388341),(706,572023680109699113),(711,9445872506202152755387),(713,1148536116574019782),(715,1720444884832018526),(717,1860056473280430142),(723,762603103169222970812420751366),(725,1153061706366836926),(735,1787965337157812228),(736,15503892644),(737,1751958533056086060),(738,202318260559913),(739,9482775008688067649568),(740,1878069770264682516),(741,1387155418031472669),(742,1153061709319880926),(743,1445714860993806384),(744,9445881507354093740192),(745,1044958822367002760),(746,14352044320389790793794),(748,1044962121438535813),(749,3514653),(750,3547421),(751,16711999669),(754,1319612968828518444),(755,6491133664182297988537250364932102),(758,69518990584005408399466537),(759,3481897),(760,3547433),(761,14942340130748496445506),(762,114362498449541),(763,1783483730447679532),(764,1139534415614607388),(765,554634920073771938385085308949),(766,3318087),(768,1927609366165757972),(769,169882936098908),(772,3547445),(773,1400689311288770622),(775,3137847),(777,1044958821762605192),(778,3547447),(779,3318111),(785,3547457),(786,1387137825308483604),(787,1130537662727880868),(789,1720444882952634415),(790,127557308653639),(791,954843394345042004),(792,140752589545631),(793,1134987379439861884),(794,1143994578694602878),(796,21475344425),(797,3514709),(798,3383639),(799,188574767759422),(800,170432825565222),(801,544992732737953821),(804,963850593599782998),(805,1035908187637710950),(808,3514721),(809,1008886589873487968),(811,810728206269186100),(812,3383655),(814,3449191),(815,3481959),(817,77078171589914098054824056),(819,38388006945228844958449744),(820,636377653753832153934760149160),(821,3481969),(822,657604719426961424),(824,88517128732700),(825,14430150804),(826,66527433195552),(827,29140279615517),(830,14362591365),(831,9002970490149545255045),(835,4686017987454964072479),(836,17181909223),(837,140204713124024),(838,936835043887792261),(839,1117012568181407864),(840,3121529),(841,136904768659640),(843,572025879065509936),(844,1445724206037114900),(847,20804788277),(850,4612068853535994019869),(853,3355697181),(854,20804157471),(859,25300549680),(864,1148541614467727558),(865,29058646066),(868,127557309071529),(869,572025877991694367),(875,98967322140813),(879,1121517267924459668),(880,711649014467035166),(883,1139534415078768836),(884,14429487134),(889,73753182877616450571665549),(893,66527433211942),(895,99515802632276),(897,1044958822903455880),(899,136904701550776),(900,170982581944430),(902,14765695186),(904,27717001269),(906,108210298332288151586324518),(908,15237506058024618049574),(910,170432825565215),(911,12148088979),(913,563017030140674077),(915,68725651120160),(919,66527433236500),(925,13208364209916567142441),(930,25300549664),(936,544992732737937425),(941,959359089606967336),(943,9445881522747390509214),(945,1035926878865449012),(946,959367887847833764),(947,20804182047),(948,76473118397796776538341508),(949,544992733677486097),(951,1116972980930379896),(952,544992732268199953),(953,66527433056285),(954,238051180060713),(955,66527433310256),(960,9298258019017209512132),(967,175928370511889),(973,8043748802220791185540),(978,633901773896676362166604251298),(983,123709689569415),(984,25569468520),(985,1013429776952729733),(987,1098999269653250195),(991,21475631135),(992,21475090461),(993,123159665344633),(994,6383316631413488566420),(995,990909026882805908),(996,170432825540646),(997,139654017376430),(998,13209264929842041241638),(999,3383607),(1000,8302034753246813479069),(1001,3416445),(1002,1720444884832018494),(1003,1153061708313116883),(1004,4462669916623847844076646281920645),(1005,27717001310),(1006,20804255797),(1007,1148557009912430812),(1008,122060220833990),(1009,3383679),(1010,1135011021691650204),(1011,116557091602462),(1012,72574277697569),(1013,4161159200),(1014,117112082702469),(1015,134702322122872),(1016,25703686248),(1017,138554371514540),(1018,20804182054),(1019,9408979025203170083004),(1020,140754200363221),(1021,92369580335134),(1022,101712879058984),(1023,140204713124072),(1024,13577348634285194215472),(1025,170977615298580),(1026,119861063303365),(1027,6287809437951726278513988089298948),(1028,1099008066618687657),(1029,1044962122311327910),(1030,69822545526804),(1031,1099005867930714221),(1032,120960574963893),(1033,210015244755038),(1034,4686035992507624718367),(1035,127007553257608),(1036,2629943),(1037,69822344118304),(1038,3121473),(1039,75566055071188231870718099),(1040,833251701023899676),(1041,13614134027244725207072),(1042,81919253839900),(1043,120960574922900),(1044,4058752127207566000169),(1045,136905640345652),(1046,136905573728425),(1047,139104663568468),(1048,1143996227424780340),(1049,262470492037476332793191841836),(1050,7859263343234412232836),(1051,170431214927913),(1052,127557107761288),(1053,3416373),(1054,8302034746649542385821),(1055,88521222914078),(1056,127555698237603),(1057,3449209),(1058,3557023764),(1059,21542936680),(1060,544992733677617184),(1061,16711590057),(1062,1144051206965936168),(1063,9335052421375286984858),(1064,1153061707440586911),(1065,1008908029410410536),(1066,9224371956933029240979),(1067,8859074590),(1068,34088417542176),(1069,117111746961556),(1070,1697916440126554160),(1071,136903493353641),(1072,21475172384),(1073,138549136490620),(1074,2531625),(1075,21542354982),(1076,1153045214430232721),(1077,101165808459909),(1078,31434358922440823179313160),(1079,210565000568924),(1080,6509969439),(1081,20669964324),(1082,1139531116677685405),(1083,20804059155),(1084,1139544861714432205),(1085,828761847977091205),(1087,9335151503865624019122),(1088,6509994015),(1089,134705074331846),(1090,279252317310844960),(1091,279252317310812180),(1092,175926021529632),(1093,563017030878871584),(1094,572017632325476383),(1095,208915598884909),(1097,69822545444896),(1098,1441185968370745361),(1099,11806627855082826498078),(1100,20737679413),(1101,9335047913926496256052),(1102,222108462866476),(1103,1657381842846081063),(1104,11275468849),(1105,9297915704758900850741),(1106,1139534415213011140),(1107,20804059167),(1108,120960574849181),(1109,117112082825397),(1110,69827377725472),(1111,1878069769794920477),(1112,139102516822173),(1113,1135044007711178792),(1114,140754200363177),(1115,170427859386399),(1116,169334790332466),(1117,4161159216),(1118,1135011022027194523),(1119,101166412464276),(1120,136900540366996),(1121,175926021455889),(1122,175924612169745),(1123,16712007861),(1124,1720444885033295959),(1125,1135026966690889852),(1126,34088081997856),(1127,140754200207544),(1128,8302025743298779676831),(1129,136904701427878),(1130,981901280825409620),(1131,1013428127752904902),(1132,127008694296791),(1133,9445881521098324426911),(1134,16712106153),(1135,66497856833789775383339156),(1136,136905574113464),(1137,9002839869819446362245),(1138,1720444885033213983),(1139,1153045214430601376),(1140,1153060607928934560),(1141,9445746396066401747101),(1142,9372081014208897974367),(1143,16711999672),(1144,1153061709319749822),(1145,9298258019017209249956),(1146,118211795779765),(1147,1067447680156934276),(1148,828761849185075333),(1149,1445725306757038142),(1150,1044962121102721159),(1151,1153045214564941983),(1152,13577375661930608123952),(1153,1148555358832025663),(1154,208915733127260),(1155,139102651064525),(1156,1144038015041675390),(1157,25233924137),(1158,13208337187768711561257),(1159,1720444884026662943),(1160,936862535100989575),(1161,140202162667727),(1162,139102651064477),(1163,170427658084359),(1164,1144034165945630846),(1165,15503532167),(1166,1035947774888738918),(1167,1148554810553598177),(1169,1098999269653364757),(1170,208915598762076),(1171,208915598639163),(1172,1117010915759259768),(1173,8523259952),(1174,170437120507942),(1175,936857587298934929),(1177,108312969494662),(1178,2097401),(1179,1040445876421034153),(1180,981902380337037398),(1181,1148548762098712766),(1182,25300549670),(1183,25703202848),(1184,981897982156111924),(1185,1044962121573073032),(1186,792358703388087824163717586961),(1187,1860056471401119782),(1188,114362498449543),(1189,981897982156013608),(1190,1148557009912316094),(1191,118211795656837),(1192,8560298169780749336712),(1193,118211594543263),(1194,8560329705973257404550),(1195,127557309087877),(1196,572010482211487775),(1197,463904849701183520),(1198,16711852201),(1199,9445881522747927675086),(1200,26390829465631),(1201,37782843009586238624882717),(1202,139654017458350),(1203,170431214927919),(1204,170431214927879),(1205,140202431144134),(1206,136905037242581),(1207,17114800353),(1208,9150296695275316969501),(1209,9445872513900345000109),(1210,27649843304),(1211,101165808386193),(1212,1148554810553540792),(1213,6789158511834114195496),(1214,122060220809351),(1215,140204444491960),(1216,1076480171736342663),(1217,950348591616041092),(1218,2039992),(1219,10920936388788704559140),(1220,55617266180320333894156328),(1221,101165808386183),(1222,9335088447423123341340),(1223,136905037242564),(1224,14765695124),(1225,136905171460193),(1226,1098999269787607236),(1227,134155184283858),(1228,65894242622850078675615876),(1229,8523620383),(1230,15973802199),(1231,1126036811544150194),(1232,73751743860435318383739014),(1233,1098999269653364869),(1234,262463237744553761983627837444),(1235,1121517267790217349),(1236,14093884489946423287870),(1237,73753182904654541010337960),(1238,86871083065377),(1239,1008926177124515936),(1240,120960574529669),(1241,17181909236),(1242,115466436739914813580197950),(1243,1139534415481462938),(1244,71635791567149200395419796),(1245,1148545463832297679),(1246,46732801204253),(1247,1013431976714305681),(1248,1013431976714281105),(1249,34088216240160),(1250,13208364209916566986790),(1251,25233924199),(1252,66527365947421),(1253,139102919499972),(1254,995408230879887496),(1255,8744747577974843482260),(1256,15385147558008279416877),(1257,16040902799),(1258,59243416400319521383055493),(1259,1062977068563013765),(1260,27649359920),(1261,98966717513780),(1262,1099005315826131108),(1263,114362497958021),(1264,1711484967396212861),(1266,25234841721),(1267,140754200461543),(1268,17114833145),(1269,14020912673430140526628),(1270,175928370397215),(1271,1044962120297414791),(1272,122060220833927),(1273,103915929854108),(1274,20871110685),(1275,7637744768021773295752),(1276,14765695109),(1278,123709353599124),(1279,14295400595),(1281,101165808377992),(1282,1396172513494868009),(1283,20871848040),(1284,21475876912),(1285,9408852908469007302810),(1287,1720444885033345086),(1288,1013411082570801300),(1289,981899629007347752),(1290,13960265861),(1292,10921017483819036778504),(1293,828755250907349137),(1295,1747420847360221188),(1296,4686017987454964064285),(1297,126458200178887),(1298,1044949475913965713),(1299,9445881521098123239623),(1300,20871364649),(1301,21542936679),(1302,623995531137845708197954158756),(1303,981897982155915292),(1304,9371648620262064889941),(1305,13577272069241694453807),(1307,29058646069),(1308,69827377815605),(1310,1099008066618687525),(1312,1720444885033345118),(1313,21475344429),(1314,77078319285482021759746270),(1315,28992020584),(1317,69827109388382),(1318,1657394489109315631),(1319,123707206213789),(1320,136349240860792),(1321,76171071275208273185276037),(1322,76170886807767536089759877),(1323,1013422629388877957),(1324,72241804224151581202047130),(1325,56825896815999337094086789),(1326,1139538264241578153),(1327,136350113235064),(1328,9150598491985956544632),(1329,9150598490336890331256),(1330,6789217066326187851933),(1331,1720545490481561662),(1332,1153045214564942031),(1333,1013431426018943123),(1334,9408956494009484279928),(1335,9335065932723052249140),(1336,8560325195776425787526),(1337,9150598490336890830968),(1338,1400666216913584157),(1339,1153045214564942029),(1340,32038969473756369778688004),(1341,9408979024647776305248),(1342,136348301197342),(1343,851279296895164548),(1345,1144006672785547369),(1346,1099008065612054692),(1347,810740300024455220),(1348,1035920281392980070),(1349,134155922120837),(1350,73753182904654541010378920),(1351,9445881522747927412910),(1352,1153060609606656157),(1353,37480722203630075017445420),(1354,1153045214430625949),(1355,860291444757594268),(1356,169330495365149),(1358,139101979517073),(1359,14295892137),(1360,65894242622850079749456006),(1361,1387137825644060713),(1362,124259109511332),(1363,123709958094993),(1364,1153061707440578720),(1365,1099005867595538637),(1366,896305396959985796),(1367,1441244250339770408),(1368,70125556800991177997615253),(1371,2454434036766052258442153946152966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595842,get4 s2595842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263c24380c31265 0x15ec3cb84df08ee 0x22443b80f90326 0x1e2448b8001010e) (w 0x186c34a82b9018a 0x181c41d86090f9e 0x87c2fd82470bfe 0x8bc48f879f0dde)) (q (w 0xa840b8829f082a 0x153c2a880fb09ae 0xb5c3c3400184d2 0xb34300863b0726) (w 0xdfc1f4839c8033 0x2640508787100a 0x17fa00cc5170032 0x64c25981d70e32))) (q (q (w 0x263c0b787ab048a 0xd0400c822f0912 0x15e428a85610472 0x138427184df00a2) (w 0x121429783988033 0xf441f2878705ae 0x864123406589be 0x1a54043c6150c12)) (q (w 0x8bc02880650032 0xa843da8297053a 0x8bc02880868033 0xe62032c2a10f6a) (w 0xb5c043c39b1562 0x15ec1e883e50f0e 0x1ef400c80650d2a 0x5c426b80010f42)))) (q (q (q (w 0x153c13480fb0542 0x620a82670aa2 0x5bc26f82d70911 0x20ec3e982450af6) (w 0x8bc0a182b90c36 0x15ec40786d28033 0x5bc3e787d3140a 0x1efc44286190c36)) (q (w 0x1afc410829f027a 0x66117854b0032 0x8bc1f088710d7d 0x158c00f817480cb) (w 0xa7c39180d7110e 0x1ce436286e30286 0x6410f821b042e 0x228c117826900ca))) (q (q (w 0x9a42a78551082a 0x258c37540198002 0x50c10f85c70d4a 0x1cc4457861a803f) (w 0x15e200fc01f155e 0x28c3e787d304e2 0x1c9c30c861b013a 0x4f43df83d9110e)) (q (w 0x1afc41086cd053e 0x8bc2a5801f0daa 0x16e420a805104d2 0x7e00c8001089e) (w 0x50c14f80a1110d 0x7c36d86f70f0a 0x1054000822f0032 0x129402181a08033))))) (q (q (q (q (w 0x16c44af401f894e 0x9d408480ee8087 0x1632032c125011e 0x1c32032c0650a7e) (w 0x1e0c044c37f07d6 0x3e61f588fe81c7 0x11bc2b48065136d 0x364187406587d6)) (q (w 0x11f423d852305fe 0x14d4147847708f2 0xc842c6858912e6 0x3bc11d800b0ad2) (w 0x25cc13a828f020e 0x14fc1e585690b1a 0x2032005c15707d6 0x23c43a487950142))) (q (q (w 0x36601482730506 0x1ccc15c84b70b9d 0x137c06c828f044e 0x14942c6858912e6) (w 0x1b3c111800b079e 0x15a40ab80650e1e 0x3e41af846f0266 0x2e1f5846b0052)) (q (w 0xdcc00580650d61 0x2e01483eb08d6 0xa449a80650f21 0x29d434f400b8016) (w 0x12dc1c44065845e 0x89c15c87310c3e 0x1b3433b874681b3 0x38c0ab822301b2)))) (q (q (q (w 0x15a42c484df126a 0x1abc1af846f0266 0x22438580f90dd6 0x2c1f5846b06e6) (w 0x1284033400b8a7e 0x5ac0b6853480cf 0x1d1c01487488113 0x94014862e81b3)) (q (w 0x3be17783aa81c7 0x26aa07cc42f14d1 0x3ba07dc48703da 0x10bc20740ef885e) (w 0x24e401488d481ff 0xeac29784ac8207 0x1a043358800820f 0x2292092c2210213))) (q (q (w 0x3c0098325058a 0x5c61b887b311aa 0x2a0bac42f04f5 0x28439741ab8852) (w 0x13ec17d84a483c3 0x86644e88ba83db 0x1032138c4310999 0x15241cd839f0782)) (q (w 0x20141fa839884e7 0xb1c16483aa84f7 0x1874421890a8507 0xa7c09e82b3064b) (w 0x314370438988ea 0x18621c4c6490712 0x12e424543cb8b36 0x8e62b08238881f)))))) (q (q (q (q (q (w 0x11e61f089270af2 0x1dea11cc5630471 0x92a23dc029004a 0x265c04c852f147a) (w 0x15dc1e884df1322 0x11f616b85450af2 0xbd40b4816d0951 0x9406c44a18e1e)) (q (w 0x13cc32544ad8e92 0x1ffc29c88f2899b 0x13140b681670392 0x72429e8a2c89af) (w 0x13660ea816702d6 0x4413482c10999 0x26140b6800d000e 0x2812266c4d70e52))) (q (q (w 0x195c32582a10c16 0x9a413384750582 0x440b6855f130a 0x153e266800d000e) (w 0x1a843ea84b303a5 0x281430886150cbe 0xa8432585638326 0x5b413386570582)) (q (w 0x1c29b88dd08ea 0x1c944c28011001a 0x135c26687290a9e 0x80c02c822a8583) (w 0x59c00681c90376 0x23ca0ddc1cf02d2 0x7242b985390972 0x1bfa101c16d02ce)))) (q (q (q (w 0x99c12a84d90052 0x59c006816b0a7a 0x6ea160c2c10e1e 0x1c8424882690996) (w 0x6ec2b184748377 0xb0432b84f30542 0x1c840088007001a 0x6ec26b86348377)) (q (w 0x3400380110e42 0xb062d78a8e8377 0x279c25f85af00c5 0x14dc0e7816d02d2) (w 0x6ec38b82030e4a 0x1fc42cc40638e42 0x170431741698abe 0x4425d84a1075e))) (q (q (w 0x1c5c0b3800d000e 0x73e14f88568377 0xebc3854203800e 0x91c28c847c8943) (w 0x26405b865708fb 0x278400680070022 0x1a1433d86090fa6 0x12bc1d7854d0c5e)) (q (w 0x44071872502ce 0x128a071c00d000e 0x1284071816d02ce 0x5ac131876481c7) (w 0x38c03144a182ce 0x59c25784a281c7 0x248c24e44a382da 0x15742bb87250afa))))) (q (q (q (q (w 0xdf404484df06fa 0x1f4c34286090a8a 0x1234251854d0cf6 0x5b40b3854505ae) (w 0x1c00886490c5e 0xfe41494089801a 0x95c1c4871307ee 0x1bfc2a483c90942)) (q (w 0x72431780890e02 0x19240ea816702d6 0x22600680070022 0x54003877310ad) (w 0x440068701015e 0x98c4204015800e 0x59e25784b50dfa 0x560dd8701002a))) (q (q (w 0x4e406d805b0cd9 0x1b8414f82b30266 0x340038011018a 0x59c2a686850c46) (w 0x80c130416b8376 0x5ac13184750326 0x542a686850c2a 0x3400380110c92)) (q (w 0x6ec380816701c6 0x139c246400d80c6 0x5621880428023 0x1cba021c3fd0175) (w 0x25a42df40bb8962 0x59e38d87050bee 0x1e00381cf0561 0x76c0b382970fb9)))) (q (q (q (w 0x2ec04e80a310e6 0x182430a822f12ce 0x6ec258854d0d0a 0x18c071800d0112) (w 0x15343428623000e 0x18c0dd80e30962 0x3604e84dc800f 0x36a031c3f511cd)) (q (w 0xd424a40898132 0xfe41cd4035892e 0x129c48f87ca8177 0x38e29c84b911a6) (w 0x26d20b3c3e908dd 0x23420b5c55f0542 0xffc553416d86e6 0x12bc1b983088377))) (q (q (w 0x7263ed86790a9a 0x1a3c2da83731529 0xc7c16383230392 0xffc00382c50636) (w 0x28bc33681bb0822 0x31437081370272 0x1c18d831f0646 0x73e21882828377)) (q (w 0x6ee00381bb0c6a 0x25da0eac0070505 0x2bc0e4868f04ce 0x1a8430a869f0cae) (w 0x4e4517866d1026 0x10cc31a86e1026e 0x18cc0ea84110862 0xb1c16283230376))))))) (q (q (q (q (q (q (w 0x4cc003831b063e 0x6ec3f489ae8377 0x1c18d831f0646 0xf5c2bc41bb8746) (w 0x73e00381ce8393 0x195c0eac22f0fd5 0xb141d9862f11ea 0xc7c0e789af0376)) (q (w 0x73e00383230636 0x8b446e89c308e9 0x14f422585a10a6a 0xb2c1d581d50cae) (w 0x1a3c0dd82c9058e 0xc6c191831f039e 0x111414141cf800e 0x73c003829f0dc2))) (q (q (w 0x11d41b9892e839f 0xadc111821f0cda 0xb1c16287db0c32 0x73c31a81bb000e) (w 0xc7c0e780c50892 0xa0c20880070646 0xa9442b41bb800e 0xe8c0e786350376)) (q (w 0x129410685048377 0x12fc4aa41cf8952 0x99404c847c8407 0x19ec30487d30c5e) (w 0xb2448583af0d0a 0xc6c18f81bb1272 0x1e021c4c0070646 0x1a3c1e4c4c50a72)))) (q (q (q (w 0xc8c165838907af 0x1c18d831f058a 0x1b9c08143898ae6 0xb2416283890c66) (w 0xc8c18d831f0376 0x15cc1e44389800e 0x1c162831b0596 0x18cc2628768888b)) (q (w 0x90416282cb088a 0x1dba222c007034a 0xe244d784450762 0xc7c19181bb1272) (w 0xc3a1c4c0070636 0xb1c162805f0992 0xe26003838908ea 0x195c1d788ab0c5d))) (q (q (w 0xb240dd89390712 0xc8c162831f0636 0xb142b983d7000e 0xc8c18d831f0596) (w 0x22ac08142cb800e 0xb2416282cb0c66 0xc6c18f83230376 0xb161c48657000e)) (q (w 0x273c24681eb11bd 0xe2629d85548597 0x2a1ebc1391029 0x52c3c044458b62) (w 0xc32224c3090297 0x7bc19781890042 0xe7a186c781090a 0x2cc324444b816a))))) (q (q (q (q (w 0x14c324447d814e 0x24162404b8096 0xdb43d78013090b 0x57c239842b0943) (w 0x2182251c5b308de 0x27aa252c57b103a 0xeb43ca44cb8fa6 0x135e0a288c4899b)) (q (w 0x2462265c83b0995 0x37226cc36b06e2 0x14ec07688c70902 0x119c2dc40dd84ce) (w 0x9941c086351316 0x3b406e8267030e 0xe6c240855681bb 0x20c4133853b01ba))) (q (q (w 0x3763dd87570f0e 0x131416b82bb0e19 0x1fd2076c9910056 0xb5c15d44818326) (w 0x14f626284dd84ca 0x14f22a7c4c50d25 0x5bc125c24b0132 0x87c4c3453d8482)) (q (w 0x14f430285ef0aab 0x5bc34487ab0326 0x904125453d8e82 0x12cc0d685eb1076) (w 0x92e3a08193043e 0x7bc125896d0f55 0x92e120816f0312 0xbc41b7832d06e9)))) (q (q (q (w 0x15441878a710626 0xdf41bf8003089e 0xdbe05a853b073e 0xdbc1cfc4c50ff1) (w 0x92c010802f057a 0xaf429e402f8a9e 0xbc3d085b507ee 0x3b612080ec8497)) (q (w 0x36c000890908e1 0x10dc28f80b50042 0xfd41f483f91232 0x1ab437c815101da) (w 0x92c43985ff0f9e 0xbc3d0816f045e 0x8406d402f8f76 0x3b60a8851f016a))) (q (q (w 0x92e14f822f1109 0xbe017895d0f75 0xc4a1b7c37d0229 0xbc06e4437865a) (w 0x2794187402f8f0e 0xe5c31a804d05ee 0x1e1c339802b05ae 0x92441840dd805e)) (q (w 0x1e1c339809902de 0x37606e86850c12 0x92620183f10011 0x100e2a684cb0cf5) (w 0x45a17dc2fb11ad 0x15ea29ec08b011e 0x5fc3ab455189c6 0x92e0b786f90496)))))) (q (q (q (q (q (w 0xae438182230d79 0x1d5c439883b0c36 0x92c07681b504c6 0x5bc1d887a100be) (w 0xbc3c380dd0f2a 0x2a0c10f867481db 0x3b601780ed0e82 0x2c41d889fd0f41)) (q (w 0xbc3c380dd0f2a 0x78c0138074805f 0x136403c808300fe 0x9e1fa83e91232) (w 0x16c01382bd0a3d 0x50c35e86f90f42 0xbc36e813f026e 0x9e07681330f0e))) (q (q (w 0xbe08c88bd023d 0xae203cc1a904bd 0x11dc20740dd827e 0x10f440240ed8a72) (w 0x6d616c844a8353 0x135a0f1c0b10db9 0x2ea125c4cb0c36 0x11dc24f40bb8162)) (q (w 0x15440b82fe857b 0xa840ea440f8006 0x112e3e28188887b 0x127e34589790f3d) (w 0x36c1ce80231069 0x55c1fc80bb1316 0x136647087a88047 0x10322b1c1391129)))) (q (q (q (w 0x222bec3190642 0x1aa22cdc79b05de 0x8f407a45a186d2 0xbf452e850f0cae) (w 0x5e429f84771516 0x250207ac4af150e 0x8f61df834f065a 0x2502287c2a10d2d)) (q (w 0x1f222dfc37106d6 0x13cc0c984b3138a 0x1cac3fe882c8b8f 0x1a7430a865d0b8e) (w 0x152c1508a0f0d42 0x1d542d987570a72 0xba2e7c9350b6a 0xb2e03782e10596))) (q (q (w 0x175e18e83fd0fb1 0x17ae23b82db0f01 0x11dc2f583fd0595 0xb0c1e6853c8597) (w 0x112c0768487066a 0x1041658657011e 0x11dc1538123019e 0x10540ab85390972)) (q (w 0x16d42e7874d11de 0x84403d42cb926a 0x222c28c87ea8423 0xf3610e83d6866b) (w 0xf5e06380c10cad 0x195a225c8a101b9 0x14bc1c081230082 0xfbc1f884148a7b))))) (q (q (q (q (w 0x1954311878e882b 0xd7c1b484590d52 0x10544a082f10622 0x14f4199839d07a2) (w 0x1a4c06a829f027a 0x106429d82a70aa6 0xa1437283d70e92 0xa1625f82cb0e96)) (q (w 0x10dc4fc412f825e 0x3ac1aa894105be 0x4bc297837f0246 0xb2c3a5869301aa) (w 0x12fc142853b054e 0x4be17f89cc81d7 0x1d542d7882b1365 0x223446e872a850b))) (q (q (w 0xa143ab882b0ec6 0x256410f87fc854f 0x20ac2a582a711c2 0xa9e09e82850eae) (w 0xe2c3aa80c501b1 0x1d2a06cc2a70dca 0x36606c82a78596 0xad420b89db0dc9)) (q (w 0x1d8c10f84b302ba 0x64c165874b0542 0x1cac14287570e9a 0xa1406780ea850b) (w 0x57206cc0d90e8e 0x3ae25982a10326 0x237206cc0d91309 0xa0a06cc0d91056)))) (q (q (q (w 0x1c520aec0cb0192 0x11ca141c6150cba 0x10a42df428582b2 0x250215ac46f08e6) (w 0xad41f6817507fa 0x8d40c642b582b2 0x1a84141869c85bf 0x25c2b842838b32)) (q (w 0xcce3a886c685ff 0x9ee2a2827b1281 0x7ec17a823d0611 0x12bc16b83c502f2) (w 0xc264fc83d683f7 0x6d2108c35d0421 0x220c3a383d706fa 0x8f41b3874b0766))) (q (q (w 0x1d2a1aec34d095a 0x29bc21bc7470766 0x1d221aec35d1136 0x250229ec747075e) (w 0x14f42b8c36711b2 0x10de196843702f2 0xcb41f483671281 0x1d2a2dfc4370a7b)) (q (w 0x7ec3a485bf0762 0x11dc3c04437886e 0x16fe25782d70a8a 0xcb420680b10ce5) (w 0x1dcc37245cf889e 0x181e36385fb818a 0xd742e783f1086e 0xec41d987490e8e)))))))) (q (q (q (q (q (q (q (w 0xd7429e874a86bb 0x25041f686068a7b 0x1d1c1d7874906ce 0xcb41ae874b0a7a) (w 0x29642d6435d886e 0x14f63eb8592886f 0xa9e1ae82a70ea5 0x14f61a8834d0a79)) (q (w 0xf0c19082f504f1 0x9e22e7c96b047a 0xeb43a34607897e 0x1d242a9853b0c17) (w 0xc841e186070b9e 0x8f41ae8753054e 0x154e15085988787 0x116432687e304b1))) (q (q (w 0x36212cc41f054a 0x173e32687e31192 0x36406282590dc9 0x105c2e7845884b3) (w 0x276a12cc2590e92 0x1b941f88747075a 0x9640a1813d0d8e 0xf441af83c30eae)) (q (w 0x9661ae8753054e 0x233c14a84db0ff9 0x173c31187570b56 0x96420489410caa) (w 0x15cc19682a7089e 0xf0e1ae875301b2 0x1f5c3fc83050711 0xf0c22c84170eae)))) (q (q (q (w 0x8f41e8835f028a 0x15cc153844f0812 0xd441ae875301b2 0x168419682591282) (w 0xc1619682591282 0x8f418287e10e91 0x15cc153844f0812 0xd341ae875301b2)) (q (w 0x96619682591282 0xcb44a083f10c15 0x10542a74305854e 0xcb44a083050816) (w 0x364153844f0ae6 0x96612c835d0ea6 0x99416b852f0791 0x15f406c85730162))) (q (q (w 0xcb412c83210812 0x3642b982a7089e 0x102212cc35d0ea6 0xcb4190834d0fc2) (w 0xe2606286e4860b 0x9644ed43c3827a 0xa7c44487fc8793 0x1f3c22687fc8813)) (q (w 0x2614204c4090c32 0x1d341e486e50ea6 0xf041e183ab05ea 0x9643a483051282) (w 0x3642b982a7089e 0x8f4196835d0ea6 0x15141bf8997047b 0xec43a442598e8e))))) (q (q (q (q (w 0xebc2fd8748854f 0x142c20e8478860b 0x1944062857b0dca 0x19ec34182170fa6) (w 0xec43a4854d0cea 0xd763a183e10286 0x31410b86430dc9 0x1d3c2a889270b86)) (q (w 0x7ec2a6867b0fa6 0xf041e883088783 0xe2c1ae83b50c8a 0x19ca0fdc1fb0746) (w 0x7ee1c581fb104a 0x3643a980f50959 0x83425440f58ae6 0x141417a84770976))) (q (q (w 0x252416243098a02 0x1f8c1508a6686bb 0x1d4c07a89750f9e 0x292a1dac57301b2) (w 0x15cc06c875301ea 0x9840c581068783 0x1a1430a83c10822 0x13c407a82a10a9a)) (q (w 0x12b41da876305ea 0xed62b980d90ea6 0x1b1c35485b10569 0x4f409b81390e96) (w 0x15cc06c8753095a 0x6f4499830e856b 0x84c10f872b0986 0x9840c582b5056e)))) (q (q (q (w 0x153442386850c2a 0x31c3728055053e 0xbd406280c107ae 0x3643a980f5095a) (w 0x6f61da87570ae6 0x66411a82371349 0x86c10b826104ba 0x211c34282b70c2a)) (q (w 0x5c14f854d056a 0x1d0c06283d70dca 0x1d5c07a84ad0e9e 0x1d4c0de874d076a) (w 0x260a07ac57301b2 0x7c403a41bd80aa 0x86e3b986c680eb 0xdba11ac0b50cfd))) (q (q (w 0xf5c05a875305b2 0x7ee07a875503f6 0xb1a15ac0f50ea9 0x22e3f089f10116) (w 0xf3a1b7c3f51281 0x9e2016c399005a 0x83c2e643b58ada 0x83e2b385a90f4a)) (q (w 0xdf44d3808b0dbd 0xf060ac846c8117 0x11b21b7c3e906dd 0x136a198c3310676) (w 0x2b42eb433b8542 0x3b2002c157000a 0x6c40d984a90606 0x2a8a0d8c477098a)))))) (q (q (q (q (q (w 0x1a14304888f0a32 0xcfa0d9c67b0fa6 0xa7c15b433f8de6 0xf0e39f821f108e) (w 0xfe443443c9804a 0xe0c43f43d782b2 0x2417080108817 0xc2008c547030e)) (q (w 0x10042c842e18172 0x1cc40148732882b 0x1e0c0148790883b 0xcf419b898e889b) (w 0xac4284854c867b 0x1f8c30d867b0b32 0x11e62af85ff1076 0xc7a225c44b0d4d))) (q (q (w 0x37218fc0a9016a 0x103c0c44501843a 0x2a405a82c48313 0x168649e854c8a17) (w 0xb1215ec4b90579 0x151c0c382530476 0xe1432b45ab849e 0xac440e89048b9f)) (q (w 0x12c454445d78542 0x176625e85d88bf7 0x89a222c42b0889 0x14fc43c4227800e) (w 0xa262da82888c0f 0xb8a070c4c901c1 0x54c0b642e38a8e 0x5b62da83a082a7)))) (q (q (q (w 0x10521d0c4410a79 0xdac0b844158a82 0x14f61b6857082e3 0x19a213ec0e104f9) (w 0x11dc07145718afe 0x21e2a2808681c7 0x18222ec53908b9 0x81403d4061826a)) (q (w 0x1e5203dc08500fe 0x12dc39f407f9412 0x15fe25887a8840b 0x1b5c01781eb023d) (w 0xb0c4e7802e8c17 0x18be0e387e48c43 0xee62b083b90af1 0xbc08f81eb0061))) (q (q (w 0xd6a017c32d0656 0x31c329411f8976 0x12ec40541eb8182 0xa84141432b88ee) (w 0x896218822486b7 0x1df231ac3711239 0x5c2322c029004a 0x5641ff847311d6)) (q (w 0x2294168891c82e3 0x192e322878b0efa 0x192c326c429137d 0xffc0ac86450f16) (w 0x1e2c1ff864c8c97 0x18d2326c1590052 0x2a7448e463586d6 0x193431a846d085e))))) (q (q (q (q (w 0xa43c5815907fe 0xdac217846c8c6b 0x5c42da87a70c96 0x5c631a815907fe) (w 0x943d385b507ad 0x18d43be81710f16 0x24741e388b082e3 0x16d41ff815f08de)) (q (w 0xa43be86450f4e 0xd9c48e436b8f16 0xdac230800b078f 0x19143d385b50a4e) (w 0x2e3c580290efa 0x2c23981110511 0x19143d383ff0b6a 0x5b43c580290efa))) (q (q (w 0xa4322877d0f4e 0x3e448e400b8f16 0x16d41ff8a948223 0xa241b681108513) (w 0x2c2da81ab07fe 0xa941e581608513 0x104421986f10272 0x15742b387ab14ee)) (q (w 0x2c0b886b507fe 0xffc0d581111522 0x1f743a641118016 0x17ec30c82270f9e) (w 0xa243d38687056e 0x16c43d582a50446 0x4440b886b50272 0x21d41e3846c844f)))) (q (q (q (w 0xffc11386f1029a 0x10a448e42278016 0x89e0058227085e 0x12bc2fd82d30d91) (w 0x10cc37881390d0e 0xa243d3800b08be 0x44411185b10f56 0x2e11381710d6a)) (q (w 0x2c11381570085 0x236c14a825c8017 0x44435686f68223 0x1ef42d9849f0a42) (w 0x446227822f0d3e 0x11c20b3c42d02cd 0x22cc50841718742 0x20ac04c80a10db6))) (q (q (w 0x89e39f853b0f0a 0x20ac11788030221 0x1cfa088c2271166 0x286a088c111105a) (w 0x8bc443422782b6 0x44645981108513 0x31c47680eb09b1 0x16cc3de81110186)) (q (w 0x23b4075436b926a 0x18cc3d480bf0182 0x1ef408881e711c2 0x99c1b589350b66) (w 0x1362075c0d91056 0x19643e782670b8e 0x1ef415285630c32 0x1aec08889350b66))))))) (q (q (q (q (q (q (w 0x3ac0a8815b0dee 0x1ef449580d91056 0x44449a821f0b66 0x185432c87cc81d7) (w 0xf3a088c6850cf2 0x1c321b5c0e707da 0x8aa1e3c37f07d2 0x93c31781b903ca)) (q (w 0x9820f2c0b302fa 0x1b6c0f2818b13ea 0x8b447c41e5853e 0xabc30c87cf04ba) (w 0x79439f821d053e 0x1bdc0ad86bb0266 0x2cc06d815702a2 0x8ae0a880da83cb))) (q (q (w 0x69e30a8623034d 0xec43c2894f0f25 0xebc3dc42af8766 0xeb43cf43cb81d6) (w 0x39c21b43cb8796 0x10fc2d440e78ada 0x217c3c243d78ada 0x1fb2219c2630796)) (q (w 0x15fa05ec0bd0a66 0x218c37b877301c2 0x98c1e58785017a 0x2f636d84330f72) (w 0x218c11a853311c5 0x79c4c5863281c3 0xecc3c240ab8156 0x10de1d9879e846b)))) (q (q (q (w 0x11dc2e082d70619 0x304319430d8a8a 0xec43cf445f818e 0xa7c10f88cc88c3) (w 0x3dc05e873f026e 0x13661028772893f 0x64c3d487070f72 0x1e1443186f7093e)) (q (w 0x1e4c05e873f0796 0xf2224fc0f708be 0x99c3dc83c9840a 0xf2c05e8785093e) (w 0x1bdc09b845f0f26 0xb8a24fc0f710c6 0x1fb4297818714a6 0x35443180b705b2))) (q (q (w 0xdfc1f488108a4f 0xfd405b88268abb 0x1ee413183c88aff 0x149c37b813701d6) (w 0x1e7c07883f90db6 0x3ac2d087b88793 0xdf417d87a90326 0x1bdc14f83c90f26)) (q (w 0x98c293873f040a 0x15fc46580eb0f72 0x21221e4c79f0aba 0x8141e14527843e) (w 0x4dc07587b90787 0x1e7c07883f90db6 0x544070822a8b43 0xf243cf8549016e))))) (q (q (q (q (w 0x3842d086f681c3 0x2ae05b80aa8457 0x5863d48a2b02c1 0x5843de8a270b25) (w 0x1c94233862f04ee 0x4d417d80eb0f72 0x10bc36d82270d76 0x268445f80bd0f26)) (q (w 0x1e4c47a837d018e 0x38437b822b017a 0x232c07883f90792 0x2dc3cf855d0afe) (w 0x253c22f40bd8a92 0x5861d8879301c3 0x2f405582670f72 0x89e15787b88157))) (q (q (w 0x64c35d821d1199 0x1c1c36d87a902aa 0x1ee4070867d093e 0x1bdc099829f0786) (w 0x8ae39f80ab01a6 0x1e4a0b0c1610179 0x5843dc80e10866 0x4bc13940e18456)) (q (w 0x27e416c88e10afa 0x30c05e844f0a92 0x31443180d101a6 0x2ac0708149016e) (w 0x38405e8863044e 0x19d205ec2350157 0x84408340e18266 0x1a343d4842f05de)))) (q (q (q (w 0x1a40c5819300f6 0x185435d826106e6 0x153442386850ac6 0x293c0ab873f040a) (w 0x15406383b30f3e 0x31437b829f08be 0x2ac3c283cb0f26 0x5860f28436825f)) (q (w 0x4bc36d84d904c6 0x31422f86f700aa 0x2ac3c283cb0f26 0x98c0b0845e825f) (w 0x2ac3c283cb0f26 0x58642587b900be 0x117a102c5210a59 0x4bc3dc826703ce))) (q (q (w 0x2ac3c283cb0f26 0x4cc4b086f6825f 0x23843d4821f0326 0x4bc3dc82670fde) (w 0x1e4c06281610e7e 0x58605587850796 0x1e4c22f80d103c9 0x4bc05587850796)) (q (w 0x2f605e81608157 0x1e7c09780d30155 0x7ec15340ab817a 0xac205ec3b30e8e) (w 0x188c33585110402 0xccc342868106ca 0x2a7c31b872b1216 0x138411c85d5042e)))))) (q (q (q (q (q (w 0x1d3c2bc857b0ac2 0x1d2c16587530e86 0x8f41b783410f62 0xc143a380f707a2) (w 0x3463a582cb0ea6 0x1aa2069c22301b9 0x1a1431180d3154e 0x2f43a5412f8a9a)) (q (w 0x12617c8048817b 0x125a0b0c0410589 0x175a0f2c4f7031e 0x15c189420187ca) (w 0x14e446e405785b6 0x1b9409e8408844f 0xb2c3a5854b018a 0x89c229874d130a))) (q (q (w 0x64c09e89608457 0x8f446e8086846b 0x14ec26282d70626 0x7bc1978188847b) (w 0x3b44c787810892 0x1544ff86568313 0x1d1c412823d009a 0x1d24165874b075a)) (q (w 0xa84260423d8456 0xeb42a7874684e7 0xb2c3a5822b0e92 0xeb41cf874684ef) (w 0x9dc1b1822b0e92 0x364165874b047a 0x25c04a853481b3 0x36405e8752812f)))) (q (q (q (w 0x8ae14e85c2817b 0xcaa11ec4bb0619 0x7d447b42778316 0x94612880bc854f) (w 0x2502157c3670179 0x1d241d782af04b2 0x2f41b680d90ea6 0xabe1fc83c084b3)) (q (w 0xebc3a380bb0435 0x3643a980bd0e92 0x12bc5128a868177 0x94437282d10176) (w 0xebc3a382590872 0x2f406c87530e92 0x2a1c02e87028177 0x2f406c8753095e))) (q (q (w 0x174068812e80bb 0x113c05d82af0d8e 0x2f43a483af0e8e 0x3643a984ad0eaa) (w 0x4e43b5405d84b2 0x10e43e840bb853e 0x1b1c1fc80bb0dca 0x1534342862301a6)) (q (w 0x2f43a483af0e8e 0x1aa412c80d90ea6 0x1edc32b405d80ba 0x246c2a2805707ea) (w 0x2a1c0bc85bf05ae 0xebc3a384ad095e 0x2f406c87530e92 0x1763ab805d04b2))))) (q (q (q (q (w 0x34602e853d0179 0xe22097c3730179 0x17409786a90176 0x3643a980d102f2) (w 0x4be19083b481a3 0x195c2578057150d 0x1d4c36380c7060a 0x7ec3a380c101b2)) (q (w 0x6dc4ab41fb80ba 0x36c042835704d6 0x13c05680690d1a 0xfb406389410cae) (w 0x56c23681fb07fa 0x2f421880d90182 0x1a6068875700ba 0x17421880d10fa1))) (q (q (w 0x23320dbc0bd0eae 0x86e14f817904ee 0x6dc37280bb0272 0x3643a9805d0446) (w 0x1dca0dbc0690d52 0x3643a982230436 0x57209ac6c7026a 0x1b942578a8700ae)) (q (w 0x88c09f81350cea 0x10c438081b70d8e 0x1d4c05e875700ba 0x1a435480d101b2) (w 0x57606881fa826b 0x255c37284af0175 0x31c2cd8657018a 0x3040ae83fd07da)))) (q (q (q (w 0x34406c87530e02 0x2f409a80690d52 0x24dc11e405d80ba 0x15cc05e836d05a2) (w 0xad42b985bf056a 0x15c2e780ee80d3 0x1d2417e853d039e 0x11dc0348747075e)) (q (w 0x3643a984af150e 0x15e02e8595017a 0x1d4c3b1817902d1 0x17415082b501b2) (w 0x1f4c3f1816a80d3 0x1a1433d86790c46 0x1a402b80d18a9a 0x3643a9805d056a))) (q (q (w 0x1d4c068805c80af 0xe0432b406981b2 0x1d1c2ec83c704f6 0xbc417c8749075e) (w 0x3643a98a8705ea 0x5a202bc057017a 0x15c03440bd8542 0x2f43aa4057856a)) (q (w 0x5e402e876301ea 0x15e06c875300ae 0x24e202ec3470929 0x1e12034c42b086a) (w 0x44f340bd87b6 0x752068c44f11c2 0x69c43940d9853e 0x110433140f58c12))))))))) (q (q (q (q (q (q (q (q (w 0x57611b82de826b 0x5a606180bf0589 0x5ae3c983cb0f09 0xdaa0bcc43b025d) (w 0x254c12441a7885a 0x32c06482c51362 0xbd41ae40c986fa 0x7f418b40cb8182)) (q (w 0x6de11787dd04be 0x209a0fdc3e50c05 0x31c16241fd87ea 0x79c128c0c10437) (w 0x9ee1d7878684b3 0xebc36642af8f2a 0xebc46a42b58d9e 0xebc3be42cb9272))) (q (q (w 0xf8436642d98f16 0x19143c542df87b2 0xbf623d878885f7 0x1f1424381f31371) (w 0x25941d281a083e7 0x11dc00f80e30f96 0x38e34485b30972 0xc1628281c71355)) (q (w 0x6aa186c4ef1355 0x14642bb43178b6a 0xd1e075879e8667 0x8a1abc37108e5) (w 0xa436740238162 0xeb4398435d8d9a 0xd9613488ee86c7 0xe41b5c9650621)))) (q (q (q (w 0x11dc4698203041a 0xff406786208073 0x3440e3830d1356 0x14e423b898501c6) (w 0x1e843b386f902a2 0x12742ff87cf075a 0x15c3ca8029097e 0x1fca068c3650bbe)) (q (w 0x38c0768487038e 0x9140b7853908ee 0x45a076c4bf045e 0x7cc148830d067a) (w 0x11dc0ab82ff01c6 0x1f3c3b386f90a72 0x15c25f80ed0bfe 0x26422384cd0f42))) (q (q (w 0xa41b285df01a2 0xa12068c38b0f2a 0x6741b540e387fe 0x2614229832b0362) (w 0x34425f82f5057a 0x1e1c01385c081a3 0x14ec4ca40d181a2 0x12ac4c0831081db)) (q (w 0xa842474117861e 0x7c3e58038833b 0x98200fc4b908ee 0x576028825d02ba) (w 0x1a220d8c2a101a1 0xbc20741f38b66 0xb1416d85eb00de 0x80c05280d5017e))))) (q (q (q (q (w 0x14e423b84b911de 0x441f80c50186 0x1bbc12088ef05d2 0x177c02b402f8b5e) (w 0x7cc14f8689005e 0x1d9a05fc3650362 0xbc15886190f9e 0x23bc13380570d12)) (q (w 0xd9405f8735043e 0x6c64638056805f 0x12e4463869f00ad 0xac430c87cf01a2) (w 0xd940178735043e 0x6ec081402f817e 0xfdc004800f0026 0x55c305420d87f6))) (q (q (w 0x12e434484870002 0x137c1e8853908ee 0x99c2af85770af2 0x123c04c8507068e) (w 0xd1c477826700ae 0xd9405f802f059e 0x2fc0f980d0817f 0x231c0c4402f805e)) (q (w 0x2fe23b8539097e 0x2a320c4c2e905ae 0xb0c07d41f383d2 0x12e423b8539118e) (w 0xa1601d88fc81f7 0xd941428aad12a9 0xa4625c8477000e 0xbc415ec2db081d)))) (q (q (q (w 0x12e4148800312aa 0x29e2148c36508ee 0x14430a80f5122e 0xc0409142cf845e) (w 0x12e44c98351017e 0xbc1b2829108ee 0x55401e41238ae6 0xec17c88d312a2)) (q (w 0x1fea01ec4b908ee 0x188c30a82b90ece 0x186c43086e282ab 0x5bc44284cb053e) (w 0x1a542bd84df090e 0x2041e889ad02aa 0x8441808303103e 0x7cc01e8203058a))) (q (q (w 0x2fc16982db061a 0xba42d1859f045e 0x231c2dc801900ae 0xd944f388e101f6) (w 0x11dc29c8573089e 0x48c01789930972 0x21ec4c581ba807b 0x20613380c1015e)) (q (w 0xf61b284530079 0x5aa05fc36508a5 0xf41b287ff0312 0xc1205fc0bf0972) (w 0x12e423b8539118e 0x232c22e810281f7 0x40c30385b88207 0x114c344803906aa)))))) (q (q (q (q (q (w 0x113c1b284771326 0x231c25f803d005e 0x1e02081c0bf097e 0x14e418e82d708ba) (w 0x267c048823e8247 0x5ac00f81d10ad2 0x11dc25c88c70246 0xd9405f803d0206)) (q (w 0x47406b835c803f 0x47c015816f0dae 0x160400f83870592 0x15a407d8571012e) (w 0x15c117812302d6 0x279c01c88c705f2 0xa8401e8365000e 0x40c19080bf01a2))) (q (q (w 0x264c25c84770a72 0x7e1b28453005e 0x15a015c5af041d 0x15bc4ab402f8102) (w 0xd9c3d78aa08073 0xec187403d86da 0x244cc403b85f2 0xdc01f81168103)) (q (w 0x2460078484806f 0x2fe1fe8a6b07da 0xd5a048c0130121 0x5d404840d182b2) (w 0x35e0ac80d111d6 0x3ee27d84410b99 0x242007c00f0101 0x14dc19c858d077e)))) (q (q (q (w 0x242040c5670b5e 0x242081c3f3080e 0x1a7a08bc3ef0802 0x24208ec55f0e12) (w 0x344237815f0856 0x128c55480be81a3 0x141c48241238b66 0xa84443415587ca)) (q (w 0x64c2aa415f845e 0x1cd448f874082eb 0x6ee14b822a8313 0x231c538800309b9) (w 0x131400f8115037a 0xc3a08ac39705ae 0x1d6c02680418082 0x1bf426282d7022a))) (q (q (w 0x80e1b9844a83e7 0xe72108c1e913ad 0x15a41f78541005a 0x243c09e893e805b) (w 0x13cc06284830dc6 0x16bc2da87410e6a 0x8ae00f87370e7e 0x8fe00f842b025d)) (q (w 0x11042c983550b99 0xba617b89488523 0xbfe1d983c50e61 0x1cca124c24913f1) (w 0xc163988303875e 0x21a186c3b9084d 0x17ec2a6431d85ae 0x1b1219cc73d0643))))) (q (q (q (q (w 0x1464355433d8ee6 0xf9430d87d30af2 0x1ff44c243578f82 0x1b8c09e829f03aa) (w 0x7cc1aec54b018a 0x2be057805683e7 0xd7439981f306c5 0x8ee11d805683e7)) (q (w 0x14421aec5210c4d 0x15a1b1c4f903f2 0x99c02b4287850e 0x95612a805684cf) (w 0x15a129c25300ad 0x95c02b40b7816e 0x93e127805684af 0x15a05cc0b900ad))) (q (q (w 0x2cc02b40a7814e 0xd962a180568167 0x15a1b5c54700ad 0x5f402b426384c6) (w 0xa3e120828e82fb 0x15a126c24d00ad 0x60c02b417f82fe 0x61e0c380568307)) (q (w 0x15a135c24104d5 0x90404a42818502 0xdbe4558056812b 0x15a1c0c8f900ad) (w 0x79c02b43878a46 0x3c6078805683cf 0x15a15dc2410575 0x21ec02b43898e3e)))) (q (q (q (w 0xed612089f2874b 0x15a072c0e500ad 0x9043b443b994ca 0xf062b58056877f) (w 0x15a1e1c241152d 0x90404342e385c6 0xf261208a7e810f 0x15a170c2e100ad)) (q (w 0x90419f40118022 0xfbe2d58056867f 0x15a1f9c2410c41 0x81402b40ab8156) (w 0x8f6120823c840b 0x15a04bc241012d 0x11f402b425984b2 0x4ae095805687f3))) (q (q (w 0x15a120c2410639 0x7c3be40579312 0x11dc08f431d8f06 0x11dc25d83bf023f) (w 0x2b44ea43bf93ba 0x101e10f895a8803 0x102618e80290f15 0x1282207c69910c1)) (q (w 0x2364097442786ce 0x4be2188471084e 0x29844758a7308e5 0x105c0ff40ff81fe) (w 0xbd42fa80ca83ff 0x41c10485ac8197 0x14ac4dd84fb0986 0x41e17a83ab0a5e))))))) (q (q (q (q (q (q (w 0x4c413a810f0525 0x7c415485ad13a6 0xd74246853104ae 0x61c08f80310586) (w 0x77a098c2db06d6 0x244a0efc4e30bca 0xf24246420986fa 0xe641cd852f016a)) (q (w 0x2a4003831a816b 0xb440fe82e913f2 0x27e410d41fd86da 0xf3a054c0a90437) (w 0x86c0098429011e 0x2a41ce852101de 0x19ea009c37d03fa 0x242054c54d0b92))) (q (q (w 0xfd41f4837d01de 0xfec2cd40138026 0x79c0b440ef87d6 0x86e01483ca83fb) (w 0x1b620b8c43102e1 0x14dc3fb4275856a 0x2c446081148527 0x1c3c09981430d9e)) (q (w 0x22d413e85b885d3 0x165440d81930e66 0x1314227801f0f16 0x264207427d85d2) (w 0x1ccc043811507a2 0x1e543ff88dd0f26 0x14ec38782e904fa 0x1de416b84c5045e)))) (q (q (q (w 0x146408581d2810f 0xa0c32f81d28217 0x1904279827d8c22 0x64c1ad42838542) (w 0xc6e25982e989e6 0x1e4c3ca835b8abe 0x1ccc49a85b50b66 0x23743c8801f0f16)) (q (w 0x1bb21ccc7910a72 0x6ec50f439b853e 0x28c3048a3710e6 0x89e1138790873b) (w 0x162c08182ab0519 0x75a081c5670b12 0x251c30c428d8532 0x64c1cc87890676))) (q (q (w 0x7c3c582270e66 0x75c0e942998f22 0xf264c2879083af 0x1e441e480d904cd) (w 0x22bc04343cb8266 0x37430d83c904ce 0x1b3c1cc87890f22 0x53c358821d0292)) (q (w 0xf2c37682270e66 0x206c4f48794810f 0x7c3c58193045e 0x1ccc099879104ce) (w 0x3760438793044e 0x1e4400f84b30f15 0x24321e4c2270e66 0x11c28d823705d6))))) (q (q (q (q (w 0xf2443687c9008a 0x186420d87cf0cb2 0x64c150833b0532 0x1e2400f878b0eba) (w 0x1ac410e81330732 0x1bb41138733029e 0x37434587950796 0x11e3c880870f26)) (q (w 0x1e542d789350f21 0x1e2c0c982830f22 0x89c3998791003e 0xea427a8238810f) (w 0x115422b857b0af2 0x186431c8861053a 0x18443e787d30cd6 0x64c117825f0c1a))) (q (q (w 0x1e4400f878b0eba 0xe643c482270e66 0x1e2c25980870f26 0x89c3998791003e) (w 0x1ccc1168836810f 0x79c11a885681bb 0x99c023801f0f16 0xe643c48791010e)) (q (w 0x11e1138733043e 0x21e0c9827d1409 0x36a113c58709dd 0x1b3c02d8235815e) (w 0x4cc09c81370d62 0x4840598856846f 0x62c25786fa84fb 0x11c10981b90386)))) (q (q (q (w 0x95411683890096 0xa660bf836b04fa 0x16b2175c14f0749 0x6e40958439040e) (w 0xa540c586cf0f12 0x1fc12f813f028a 0x188c30a82b90562 0x153425783c080ff)) (q (w 0xbac358807f0d0a 0xe24025804710ae 0x8b41c382050242 0x5fc1b5827d04aa) (w 0xa7c3bb407f8532 0x6e40df8213095e 0x1fc37680cd007e 0x11c0bf83890096))) (q (q (w 0x18e419280468097 0xe0018857053e 0x1ccc10e82eb0d61 0x4cc0f3407f8096) (w 0x1e2a095c6190572 0x4ac3e780dd023e 0x95432480cd00fe 0x12c399800307f2)) (q (w 0xfe412a823b06d6 0x12c399836b0006 0xa7c11b82b28007 0xc94001818710ae) (w 0xe0258733008e 0x36a025c0b104c9 0x1fe33e812904d6 0x61424681f50061)))))) (q (q (q (q (q (w 0x1fe03f85ac819b 0x3762dd84630b6d 0xbec2a681930221 0x1cf40c988928257) (w 0x4ac39941858f4e 0xc40138185004a 0x53c0a480730afa 0x36c33e813302a2)) (q (w 0xb94257838b04d6 0x33403f89910632 0xc7c16385450a5e 0x12ec1aa82f306a6) (w 0xb5c1858313098a 0xdf41cb81bd153e 0x95a03fc0070a56 0x1fc0c382e3044e))) (q (q (w 0xc7c1638991019a 0x14cc2a2831905e6 0x1c0de830b0a5e 0xdf451182d7072e) (w 0xb5c18583130976 0x1fe1cb8007037a 0x1032095c143081d 0xf84095414f865a)) (q (w 0x1ee43ce86d90257 0x26412084c50e7a 0x1fc01e814f1322 0x53e003839706fe) (w 0x20240bd832f09dd 0x14bc16b8545154a 0x92c39e417b80fe 0x199c52287ba830b)))) (q (q (q (w 0x6140b7848d09be 0xd3c35c823d0f4e 0x1e741a88369069a 0x4541e8800f0f72) (w 0x53c05888a910b6 0x14bc29582d70a8a 0x1c03f803d06be 0x5ec1be839706fe)) (q (w 0x6161a68008829f 0x90418782bb065a 0xb5c0bd814f095e 0xe5c00381bd06fe) (w 0x12bc201414f80fe 0x11843c9417b82de 0x13bc246817b0373 0xe541e881bd019a))) (q (q (w 0x14bc3c08007007a 0xdfc196854505ae 0x53c1be807f072e 0x20cc0b78230819b) (w 0x138427b8413091a 0x144422c84df09c6 0x1bb4110813b0a26 0x1441d887330f16)) (q (w 0x1a0c32886850c12 0x1f4c49286810cd6 0x1ac209dc54d0cf6 0x9a09dc13b0762) (w 0x137c279848d148a 0x1a0433585130a22 0x1e5c35982211216 0x30c0dc813b0e6a))))) (q (q (q (q (w 0x8f425780cd0592 0xda41a6834f0f02 0xcb4007834106a2 0xb5c2a2838b07a2) (w 0xd7c1be852f0a56 0xdfc003807f007a 0x30e0a7854b072e 0x91c119851b03c9)) (q (w 0x1e6455b40cd8c4a 0x28ca09dc7350f2e 0xf842e4417b842a 0x1b4c55b86c483eb) (w 0x1a04335850d03ea 0xd7c09d854d0cf6 0x12bc25d80330372 0x90445482c90132))) (q (q (w 0xb5c06189f91322 0x1fc01e837d00a2 0x53c1cb837f000e 0xcbc1a6800e8187) (w 0x15142648809061e 0x6f41bf852f05ae 0x53e03f8397000e 0xc3c15d86070309)) (q (w 0x2d420a41858a5e 0x15140078117065e 0x16420dcc37f0a56 0x1dc205ac545016a) (w 0x1ccc36786b10282 0x2812102c02505fa 0x16b430c82950f9e 0x37629580dd09ae)))) (q (q (q (w 0x13cc20b88230a21 0x1e9c06e86b8840f 0xdf4102873d0f3a 0x14ac05a8405072a) (w 0x504110820681bb 0x1e743d386b90db2 0x1532102c0470e7a 0x1ccc35884f3024a)) (q (w 0x9c102802505f6 0xf4420280dd0b9a 0x15141c5848d016a 0x9e1be852f0a56) (w 0x1ac42a6822110b9 0x7fa05ac0250e66 0x25143dd40dd8326 0x19bc332862301ba))) (q (q (w 0x1e9c35c82210a26 0x2d4023873d0f3a 0xda41a7802709be 0x131425d81b906a2) (w 0xb5c0618185095e 0xd7c0de837d0a56 0xdfc003807f007a 0x256a013c14f072e)) (q (w 0x5043dd85ad052a 0xf4420286d9040a 0x1ae411087a70f3a 0x81c3dd40b58e7a) (w 0x2d42de81450b4a 0x1e7402383d106be 0x1cf435c82210f4e 0x15342798108816b)))))))) (q (q (q (q (q (q (w 0x1cd43cb87a1043e 0x1e52061c35f0762 0x30c399878b0b0a 0x5bc0c9837a8187) (w 0x136c246821f0c3a 0xbf42c087330d62 0x15142de802505f6 0x30c2d285ad052a)) (q (w 0xc3c25784bb016a 0xd441b4834d069e 0x2dc1968115001e 0xf40a7802701e2) (w 0xdfc1be81bd00fe 0xb5c003852b0a5e 0x334399400f872e 0xdd42be802505f6))) (q (q (w 0x18241af832d0a1a 0x19ac33c86590d0a 0x1e4a012c54d0d02 0x9e3c486cf03ea) (w 0x45c01383b10275 0x9418582f3004f 0x962a6867b0066 0xfd43d789110121)) (q (w 0x13438682d7078e 0x3c0da8397058a 0xda4488403d8a8a 0x942a6867b004e) (w 0x134019809900a2 0x9e25d89ee804b 0x9606385fb0049 0x94019c4c90081)))) (q (q (q (w 0x134013826506de 0x6d41cb82c5007a 0x3c025870d0a8a 0x134019402585ae) (w 0x15140da8397058a 0x582019c2d7001e 0x3c2a281b5072e 0x45c09587b88083)) (q (w 0x1fe39e86d90f3a 0x1774335817b00c1 0x106422c86550c9e 0x1ae453e81410f5a) (w 0x1cf403f834106d2 0x13143ce87a70db2 0xd7c020830f095e 0x99404c836f00a2))) (q (q (w 0x11c026802707a2 0xb1401e80c7004a 0x1c342a281b5072e 0xcc16b800f0096) (w 0x1314179807e804f 0xcc01383130616 0xb14026803d004a 0x12c16b836f072e)) (q (w 0x99404c8545036a 0x1402007c00f0e1a 0x139428940258c46 0x6540c785a6804f) (w 0x196c34a849b0c12 0x13cc2af85c90af2 0x1060c182568067 0x15b442a80f30645))))) (q (q (q (q (w 0x11aa025c3f10876 0x25dc450404d884e 0x28e428787fd015e 0xf6439a854b02ae) (w 0x1f4c48283e50d8a 0x3c3988a410d36 0x1a7442189c70e7a 0x120c2ce40619482)) (q (w 0x271c33c87e300ff 0x1fa05ac4f30b2a 0x1b1203fc59509e6 0x16d413380d71532) (w 0x2de007873104de 0x1b14017839d0939 0x4cc05b87350982 0x1ce415882b31142))) (q (q (w 0x1cc410d87330e7e 0x188c5218609001e 0x165403f86a10906 0xbe03080b50e7a) (w 0x18600783b30e61 0x18603081f30e79 0x14fc2d88431041d 0x1fe00786fd083a)) (q (w 0x252a05ac43114ed 0x124405a817901f2 0x2de2188aa6816b 0x30e36280d30d4e) (w 0x1b8c1db81390519 0x138439680c5084e 0xd7c400851309c6 0x2dc23686a71142)))) (q (q (q (w 0x188c33580c302ae 0x17ec2a686850d02 0x124405a85b30e7a 0x1d04218807f0e7e) (w 0x1fe0308735005e 0x1ccc1d7896f0e79 0x1d04030873500fe 0xbe0078731005e)) (q (w 0x21ca03fc2a30c55 0xc0c39e40b583b6 0x2de0078731003e 0x30446c803908e9) (w 0xecc39a80cd818e 0x7c39e800f0e62 0x33206bc2f50976 0x2da066c2f50976))) (q (q (w 0xbe017873701ae 0x13cc1b1889f03a5 0x19ac33c87e30cb2 0x120c50740b78d02) (w 0x153433c87e30b2a 0xd206ec0d70e6e 0x16640e285150c52 0x7dc0e940358aca)) (q (w 0x120c01a40f183f2 0x19642ca83a30e72 0x13cc2a686790fc6 0x1cd40a988a081e7) (w 0x19ac079841b0696 0x3ce371854d0d02 0xecc39a80e111a1 0x1b8c0ee880106be)))))) (q (q (q (q (w 0x1534340866b09e6 0x19ac23f800f0e62 0x1662070c54d0d02 0xc9c27283bb0546) (w 0x2dc07883451202 0x1cb427980e101e6 0x19ac33c87e30cb2 0x1cdc017854d0d02)) (q (w 0x2932070c0dd01ae 0x290c01a80b71526 0x19643428623054a 0x1a0433586790fc6) (w 0x384210842509e6 0x1cb439c854d01ba 0x35c39b83a3005e 0x1ff205bc0d70bf6))) (q (q (w 0x35c39b822b1472 0x2dc39e8935130a 0x13140f98188816f 0xc4c555859a81bb) (w 0x14942458021061e 0x8616d83830a5e 0x5144008903056d 0x109c35388a10e6a)) (q (w 0x42070c35f1426 0x12008c4e7067e 0x442de80c3107a 0x14bc177859b04f2) (w 0x1a0433580e105b6 0x12bc2a686850c46 0x37439e86fd0042 0x1d0429583830a4a)))) (q (q (q (w 0x104406b8737016e 0x19ac07085f5005e 0x153434286810c46 0x1bf416d8021095e) (w 0x14ac3a0802f0822 0x149406e873d0706 0x4606b8737016e 0xe1400880c70591)) (q (w 0x12bc4ba40118dfa 0x14c412e83c10f9e 0xf3c0878257045a 0xb84037894b0ada) (w 0xbc208836b030e 0xbfc39a402185b6 0x84135886b02ae 0x1542a58913015a))) (q (q (w 0xa7c4be80c108ea 0x314371802f0822 0x4600880b70e82 0x4dc3a280d70641) (w 0x1b8c14f80110d8a 0x14e406e4011818a 0x4605b80110e7a 0x1cd2010c00f060a)) (q (w 0x8439e81f312de 0x1ff4057805680df 0x1cc410d814d1472 0x7cc39a801f0e6e) (w 0x1b8c00780210e7a 0x1ccc03787410846 0x2bc02f0022 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9482761497894420971616),(1,117660092907572),(2,1013422626704695429),(3,163),(4,119860593524869),(5,1139537164662710374),(6,14647097636781151133702),(7,213),(8,120960708837416),(9,15101255893),(10,9408979014756534509774),(12,9482761497894420988060),(15,2040039),(16,120957554335784),(17,9003024534996757266589),(18,238047019114513),(19,61147003082415714914838494917838635052),(20,16979255381),(21,77078356174464369454448802),(22,626464763342024317485643481222),(23,120957554114600),(25,172884213733463819398391217870767948898324),(26,4259929638372505564529667108835480893705797676),(27,1044962121774317703),(28,1044958823239434373),(29,1044962122311172231),(30,1843413),(32,9002857882568352759860),(33,1013431975707672733),(35,14362280022),(36,1044962121102794887),(37,77077101642727923417063556),(38,1153045214564942042),(40,67),(43,120957554630696),(46,108202919607636519910367311),(48,11275083816),(49,1153045213960839328),(50,69824693051421),(51,262466260059102798556430442500),(52,9408852910117939150934),(54,59243748473242993550229637),(55,140202497867816),(58,918838238302544004),(60,1396143375027314697),(61,515045321926098099812703469702),(63,210015244501039),(64,9408979025201760682172),(67,38387453524891682654822441),(68,101165808287765),(69,9187478468785342161058),(70,4686017987458051325990),(72,14631420108),(74,12013756469),(75,75566866754953471438577717),(82,1008892638194090080),(83,10000425012),(84,4612231011163078828052),(85,16912449588),(87,10537312308),(89,10000310324),(90,169328347848749),(92,86321663090740),(93,66527433056273),(94,9298113844446847803421),(95,123709890871453),(100,118211795476637),(101,127008023118020),(102,1040455223410491432),(104,77380661308244732228640913),(105,21475074065),(108,3557031967),(111,4686035992510107738141),(113,9445872500154033217681),(114,77075441242078467832651828),(115,631418941461512542885877375133),(117,138555177050236),(118,1121517267924459716),(119,9335065932723656384674),(122,238048428597289),(125,9445881522747994726607),(127,77380403053824951515848824),(129,633902378470266642717595656349),(131,1148544913472413903),(133,4686026997956512374822),(134,51509734935509093607023667549770498052),(136,1697914241036107814),(142,69827377872949),(143,134155922079877),(145,1148554809277939869),(147,8523259945),(151,1153061707440644256),(152,42374254082558658511833176591343591476),(154,9408956492909435781240),(165,9298258019017209553092),(170,572025877857476637),(174,11437458741348236861444),(175,69822545395732),(177,237503035449436),(178,71780786478922563354044984573366018054),(179,9445746396066267529375),(180,1302660),(181,138552828133500),(182,1139547610023633044),(184,9445881507353758130336),(186,162734633459748),(187,1315079681447600132),(190,92919806599220),(191,11342749748),(195,11074052148),(196,75264635327046117369839656),(198,262463237744544753136515039236),(206,69827377405972),(208,95668787273862),(209,126455716831366),(211,9224385467181551575197),(212,8228216247906159075487),(213,1153060607929049303),(216,16712007732),(217,1697925782552551465),(219,6287809451552621418574275821060100),(221,213862125658156),(222,116009349562505),(224,9150598493085333971064),(226,1769972931565568044),(228,1711436586065551445),(229,1013431972687224913),(230,1139540463667921060),(231,9371990951566763475142),(234,4161183776),(235,59485447805278895799877928466895962150),(236,102266259734690),(239,309517956960900548364993863684),(240,544992735221162013),(241,1144031413340717084),(242,13208337187768711372841),(243,101165808263220),(245,123159731798112),(246,9408884439714182652111),(249,136900472741928),(253,1391681012522197021),(254,101165808476212),(256,572025877857435677),(257,11806929632000511115293),(260,140202162692303),(261,572025878662783014),(262,1139534415615705294),(263,77380661434358720095813794),(264,1044942877569163397),(268,1819512526929788972),(269,8322211925),(274,9408979012007419895968),(276,97318457409577),(282,828750302903599156),(284,4612240021110173220910),(285,12013690932),(287,1153061709051338971),(292,117111814070405),(294,101716839407668),(295,846777896022474804),(296,1761412),(297,9002857885867223187508),(298,9002839868169239298100),(299,9002857882567748780084),(300,118209849327668),(305,12416524340),(307,16711622708),(309,136351858360373),(311,139104932864184),(312,1148557008301646014),(313,175930384064541),(314,1117010369560412188),(315,15503908903),(317,1144030862041358423),(319,1035944471051493460),(320,851275997957562420),(321,572014334193344550),(322,1044962122311270535),(323,103915459944500),(324,34088417493012),(325,25300549682),(327,851282595698409525),(328,9445881522746920943823),(329,1148557009912299708),(333,210015244632123),(339,130302598029444),(340,1148522919883980959),(341,1148555357825917087),(342,27649359913),(343,1144031967324389497),(346,963886878959804444),(350,963884683292631173),(351,262474421489161483201370275844),(352,9408979025202230313134),(353,16913375373),(354,9798992004),(356,950348591616016516),(357,8043744303019680432249),(359,130870130921742206844944388),(364,1035945576267456614),(367,954848891298914397),(368,59243416400315122732539956),(372,572024229865513001),(374,1468229558850871302),(381,1139537163924217958),(388,139654017507534),(390,940940215515247798287283634206),(395,1139547610023682263),(397,69827176489001),(398,116556286443604),(405,15503909030),(408,1013431975707672717),(409,208915598770227),(410,68726725001248),(412,1693489814769565736),(414,6198808636835712270367),(417,1468229559052197894),(419,138555176222816),(421,1657381843852976176),(427,68725181243421),(428,1153061709319626942),(429,69827377815593),(430,138004548583588),(434,16980549684),(437,2007092),(448,828760197904244788),(461,117658348077119),(463,17181909205),(464,1153061706769506511),(468,1657385142991847465),(474,103915594154037),(476,6789185535631103860788),(478,1121517267924459677),(479,9335151506612859207733),(480,127558516514868),(481,860291444220592181),(482,14765711573),(486,4686035992507154948113),(489,20771337609745775615891122542405337132),(491,1153061707037786271),(503,846777894948618292),(505,76171071383292465822990389),(512,7231862353554427674757),(515,56629009915936),(516,9335088446873300566118),(517,9335151503865624060082),(519,4612100378732915851284),(531,15101280465),(542,8523259936),(546,140204712927451),(550,1139547059529613432),(562,16980582625),(564,29058547750),(570,756685010740740136),(572,1391682112235446334),(576,170431214952489),(580,129757942939812),(588,1044962121035686024),(590,20669964308),(594,563009333223563296),(613,1878069770264682532),(617,227056332455986),(619,175928370339857),(629,20804788274),(631,138554371571884),(639,9150413810862975590520),(641,131407076245678),(645,14295408774),(655,139648648118398),(659,544992733677559840),(660,1153060608398819533),(680,208915598639149),(681,210015244730478),(685,1148557008704381135),(689,1441185968370737169),(698,69827109388341),(706,572023680109699113),(711,9445872506202152755387),(715,1720444884832018526),(717,981902929958592674),(738,202318260559913),(741,1387155418031472669),(744,9445881507354093740192),(745,1044958822367002760),(749,3514653),(755,6491133664182297988537250364932102),(758,69518990584005408399466537),(759,3481897),(760,3547433),(761,14942340130748496445506),(763,1783483730447679532),(764,1139534415614607388),(765,126455112474729),(766,3318087),(768,1927609366165757972),(771,139103792021709),(772,3547445),(775,3137847),(777,1044958821762605192),(778,3547447),(779,3318111),(785,3547457),(786,1387137825308483604),(790,127557308653639),(791,138551150108828),(792,140752589545631),(796,21475344425),(797,3514709),(798,3383639),(799,188574767759422),(801,544992732737953821),(812,3383655),(821,3481969),(824,88517128732700),(837,140204713124024),(839,1117012568181407864),(840,3121529),(847,20804788277),(850,4612068853535994019869),(859,25300549680),(864,1148541614467727558),(865,29058646066),(869,572025877991694367),(879,1121517267924459668),(884,14429487134),(904,27717001269),(910,170432825565215),(915,68725651120160),(919,66527433236500),(925,13208364209916567142441),(943,9445881522747390509214),(947,20804182047),(951,1116972980930379896),(953,66527433056285),(954,238051180060713),(992,21475090461),(993,123159665344633),(995,990909026882805908),(999,3383607),(1001,3416445),(1006,20804255797),(1007,1148557009912430812),(1009,3383679),(1011,116557091602462),(1018,20804182054),(1020,140754200363221),(1022,101712879058984),(1023,140204713124072),(1026,119861063303365),(1027,6287809437951726278513988089298948),(1030,69822545526804),(1036,2629943),(1038,3121473),(1044,4058752127207566000169),(1047,139104663568468),(1049,262470492037476332793191841836),(1052,127557107761288),(1053,3416373),(1058,3557023764),(1062,1144051206965936168),(1063,9335052421375286984858),(1064,1153061707440586911),(1065,1008908029410410536),(1067,8859074590),(1068,34088417542176),(1069,117111746961556),(1072,21475172384),(1074,2531625),(1075,21542354982),(1077,101165808459909),(1079,210565000568924),(1080,6509969439),(1081,20669964324),(1083,20804059155),(1088,6509994015),(1091,279252317310812180),(1099,11806627855082826498078),(1100,20737679413),(1102,222108462866476),(1107,20804059167),(1110,69827377725472),(1111,1878069769794920477),(1113,1135044007711178792),(1115,170427859386399),(1116,169334790332466),(1121,175926021455889),(1126,34088081997856),(1132,127008694296791),(1138,1720444885033213983),(1140,1153060607928934560),(1144,1153061709319749822),(1149,1445725306757038142),(1154,208915733127260),(1155,139102651064525),(1157,25233924137),(1158,13208337187768711561257),(1161,140202162667727),(1162,139102651064477),(1166,1035947774888738918),(1167,1148554810553598177),(1171,208915598639163),(1172,1117010915759259768),(1174,170437120507942),(1178,2097401),(1181,1148548762098712766),(1185,1044962121573073032),(1189,981897982156013608),(1190,1148557009912316094),(1195,127557309087877),(1203,170431214927919),(1205,140202431144134),(1207,17114800353),(1208,9150296695275316969501),(1213,6789158511834114195496),(1215,140204444491960),(1218,2039992),(1222,9335088447423123341340),(1229,8523620383),(1230,15973802199),(1233,1098999269653364869),(1236,14093884489946423287870),(1239,1008926177124515936),(1245,1148545463832297679),(1246,46732801204253),(1248,1013431976714281105),(1252,66527365947421),(1253,139102919499972),(1256,15385147558008279416877),(1260,27649359920),(1263,114362497958021),(1268,17114833145),(1270,175928370397215),(1275,7637744768021773295752),(1276,14765695109),(1281,101165808377992),(1282,1396172513494868009),(1283,20871848040),(1284,21475876912),(1285,9408852908469007302810),(1290,13960265861),(1292,10921017483819036778504),(1296,4686017987454964064285),(1300,20871364649),(1304,9371648620262064889941),(1308,69827377815605),(1313,21475344429),(1315,28992020584),(1320,136349240860792),(1322,76170886807767536089759877),(1323,1013422629388877957),(1325,56825896815999337094086789),(1327,136350113235064),(1328,9150598491985956544632),(1329,9150598490336890331256),(1334,9408956494009484279928),(1341,9408979024647776305248),(1342,136348301197342),(1346,1099008065612054692),(1351,9445881522747927412910),(1352,1153060609606656157),(1354,1153045214430625949),(1356,169330495365149),(1361,1387137825644060713),(1363,123709958094993),(1365,1099005867595538637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595842 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x188c0a8820308d9 0x1b141f285790d2a 0x108c2af86e300ae 0x7cc39a806f0e82) (w 0x1ccc10d80210e7a 0x1cc401784110022 0x37c10d4011801e 0xbe26281b08043)) (q (w 0x441e8886f0b2d 0x6242af801f0e6e 0xebc39e8539098a 0x3c398821b00c2) (w 0x28e43fe897a80af 0x15c21186e302a2 0x62400f87370436 0xebc39e8539098a))) (q (q (w 0x18439a800f0e62 0xff41f6894a80af 0x1be03087350022 0x261423280011269) (w 0xce205bc0610e6a 0x441e889050d22 0x1cd402b8733019a 0x4c437140c380c2)) (q (w 0x17ec02a80b3067a 0x30c3a080c108ea 0x31c06686fd04d6 0x2dc39e80570e66) (w 0x1cd4233845b0e7e 0xcf206bc01100c2 0x4bc0a886e30bf6 0x1cd406680c30e82)))) (q (q (q (w 0x1cf402b873300c2 0x35c061c73f016e 0x9642fd81e081af 0x1cc406b80c308ce) (w 0x1ccc0668011001e 0x1b14030873500ae 0x11d205bc0b70e7a 0x30e1b380c1142a)) (q (w 0xfec1f580ef1296 0x1cd406380110dfa 0x2dc02b873300c2 0x1bc2cd80c2816f) (w 0x31c05b83fd07da 0x18439a80570e66 0x172a008c6fd0022 0xe4c28e851703f6))) (q (q (w 0x13202bc6010c76 0x18621885b1088a 0x2472037c3eb0419 0x1a3a05bc68f003e) (w 0xe6c15b40c38852 0x179a066c13302a2 0x164206bc051045e 0x298c03a82a70ad2)) (q (w 0x1d6041807d06e2 0x163203ec13701b1 0x20e2b38a8f076a 0x1b6a06ec5610391) (w 0x1e5205ec2df017a 0x1b0206fc7870052 0x1d9c37b40e185ea 0x3ce06986ae81e3))))) (q (q (q (q (w 0xa3a07cc54b008d 0x74404080911522 0xd644a683d7038e 0x16bc2b3801f0582) (w 0x15e05080568103 0x42084c1c30021 0x8ec12a410f82fe 0x31c3b740a7814e)) (q (w 0x6fc00841158182 0x49606082c4822f 0x4ae258832b0f2d 0x166a097c839135d) (w 0xbdc1be8907005a 0x4c600f878a805b 0x1ac435c83af0d5d 0xdf401683aa8277))) (q (q (w 0x10ec2208090805b 0x1a621880688283 0x10220a2c5b3047d 0x1104083414d85f6) (w 0x13e0278400820f 0x792015c5370055 0x14fc1df414f8966 0x3460ac80d082a7)) (q (w 0x39a0acc4cf03bd 0x1c08140e7887e 0x5860b988068207 0x420bcc22f0431) (w 0x5fe2ac817b84d2 0x420c1c4c70021 0x13240084185897a 0x16602c80108313)))) (q (q (q (w 0x4202fc05f0021 0x5f4008405380a6 0x63e0cd801082fb 0x420cac19f0021) (w 0x98c00841818302 0x66e0d281a08023 0xca0cfc1a504d5 0x5ec2ab40338966)) (q (w 0xc3a0d2c5390343 0xa1c52d41b580be 0x2e409482a9025a 0x281440c89ec8173) (w 0x2952094c29f043e 0x30a096c18105b6 0xd444ab40c3885e 0x65409282f50612))) (q (q (w 0x12c40958797133a 0xb12095c4af096e 0xc241a8828512ae 0xbd44ce84bb08ee) (w 0x6fe503871c8373 0x12e10482490095 0x70e12680c707dd 0x93c008828b1215)) (q (w 0x314377829f0386 0x9dc3cb41c3845a 0x1a142f88175035a 0x5bc25b821f0a9a) (w 0x70c12982570022 0xa7c06286ee8387 0x242c34286230c72 0x5f416d8030838f)))))) (q (q (q (q (q (w 0x4412c81eb0226 0x70a089c1c700be 0x1d9a089c11306d6 0x1a14377817d8c2a) (w 0x4ba0e1c54d018a 0x1e5c17a810712d6 0x12bc25b84b100be 0x4bc0e18112825f)) (q (w 0x292089c00f0f86 0x3c3e18113018e 0x44e14f8288814b 0x70e14f8a29116d) (w 0x1bbc3e7829f0559 0x71e11780c504be 0x71a0d2c1830349 0x7c3cb802f0326))) (q (q (w 0x1140a341c78f3a 0x7142fb85e1001a 0x2a8c24e829d052e 0x17fc4308639035e) (w 0x1e643b086190bd2 0x5d2006c21f045e 0xa5c0b0824510ca 0x1f3c43b825b12ce)) (q (w 0x64c25981c3001a 0x1dec0d8817b045e 0x1e6400784c5130a 0x1e7400f879701ee) (w 0x17cc0bc400d814a 0x15ec2b084e1008b 0xa5c0b040a58af2 0xa7c51488a681ef)))) (q (q (q (w 0x3dc0ba41478326 0x17bc12d887712ce 0x8bc2ff86050f9e 0x12dc3ce40f78326) (w 0x4dc2934161803e 0x7c3ce8179853e 0x1f0c06286ef02c2 0x34368801f0f3a)) (q (w 0x5e43774161801e 0x5e63cb84b5018a 0x2a605083e50151 0x3436881790f85) (w 0x20b0c161001e 0x13144c289350ffe 0x5843ce800d0003 0x146c49685ac82c3))) (q (q (w 0x196439d890d09e2 0x1f0a0bcc1930f9e 0x5840d2879d018a 0x3c3bd41c58716) (w 0x1e720e2c6ef038a 0x26f43bd41c9834a 0x3c00686d1038a 0x4be097877283a3)) (q (w 0x1e720e9c1830361 0x1b440e881d3025e 0x360e28161001a 0x3c00687c30391) (w 0x3c3e1400d82c2 0x4bc006812a825f 0x58606081b88257 0x8b40c980110701))))) (q (q (q (q (w 0x18543cb84eb04c2 0x61c2a68685023e 0xa840df836b0166 0x1bbc0f5800d0f42) (w 0x4ae095812f018a 0x7c3cb84b30349 0x6c2097c12b0f3a 0x13cc26282a1010e)) (q (w 0x7c3cb800d0f42 0x21e097812b0f3a 0x21c42981830aad 0x4ac3ce879f0a6e) (w 0x5fe0c1817e810f 0x157c174812b0391 0x7c3cb812f010e 0x343d0812b0f3a))) (q (q (w 0x4240d18116810f 0x12cc0c982828257 0x6f44ef82c4825f 0x163a0d1c385018e) (w 0x11ac004875f065e 0x9c412880c50356 0x2621880fb00de 0x1bc14883a10345)) (q (w 0x3be003806101de 0x3ee0f481ef0211 0x22dc14f819901ad 0x66600586d281af) (w 0x3462d883ff01a1 0x1baa001c0110005 0x3140d1c7dd053e 0x6ae2a686850c2a)))) (q (q (q (w 0x320d8c06f041d 0x16c4077400d8766 0x3bc06280f081df 0x3c62a686850c2a) (w 0x1f740db829f0de1 0x18543e98927018a 0x19ec33c84d313a2 0x28c1c683910d0a)) (q (w 0x8bc397854d013a 0x3ea078c05101e2 0x12241b684ef019e 0x4b416d81810626) (w 0x3c425780c7058a 0x3402f80c101de 0x1df425881aa81e3 0x3ee3e180f181e2))) (q (q (w 0x27409680d710ad 0x35e117872f1172 0x2ec15a80d10275 0x109c42886ed1532) (w 0x1a14304854b088a 0x2ee2d883af0a9a 0x17c05d818901ad 0x185431183af05b2)) (q (w 0x12c42a686850c12 0x2ee07880fb05b2 0x111421388510345 0x153434286150b62) (w 0x35e0c4812c81a3 0x12743b380990fce 0x182407d805f01a2 0x2ec2a686850c2a))))))) (q (q (q (q (q (q (w 0x2ee05d877d0962 0x62408780c70255 0x34605d801100be 0xa078c1570469) (w 0x3ee05d80d1075e 0xee408b818f0255 0xbea0c7c05f0022 0x43c0c741a38962)) (q (w 0x3ec38580bb0312 0x34606887c2831f 0x6ae02f801101e1 0x1df20dbc15103f9) (w 0x1bac0c786cd1392 0x2ec00880d1036e 0x16c400440bb81f6 0x6d416d81248013))) (q (q (w 0xcac0ca82f5030a 0x3ee0c0811e81a3 0x25ac08388390121 0x49617a818500be) (w 0xe41c280370591 0xde46c82f501c2 0xe622286070595 0x23c1698a0b0595)) (q (w 0xfcc16284890126 0x5bc05f8157025a 0x127412282b50132 0xe4117805f0b96) (w 0x3401b84771376 0x23e00380bb030a 0x60452a80cf022d 0x1f7414f885705b6)))) (q (q (q (w 0xbe404785ff0f9e 0xe402f83af0952 0x1c01b84771376 0xe605d8185001a) (w 0x23c2ff87cf0fe9 0x2ec01c818b032a 0x55c21384728073 0xde0c28036811f)) (q (w 0x16c41b2855b0361 0x1c01b40938862 0x38600680bb006f 0x3841d780390005) (w 0x38609280ba8073 0x14a404841258f86 0x16c42ad806f088a 0x1be05d8185024a))) (q (q (w 0x1ac236842b0595 0x1264024807b017e 0x4cc36686af06e6 0x48406c807d0272) (w 0x17c05d8185024a 0x1f9a024c03901c2 0x17c24e8099025a 0x52c16d87e68243)) (q (w 0x11b42b681a70a4a 0x10e402180bf0596 0x1f9a096c6eb02a2 0x1abc1b98311057a) (w 0x26ec096827501a6 0x48441d861b08ee 0x614092854b0092 0x1bc070805f0176))))) (q (q (q (q (w 0xdac24340498072 0xcd426f8477021e 0x4dc14f806f0f0a 0x6ac0db82750dd6) (w 0x152c07081850022 0xe409280490176 0x12606286f08073 0x18e2037c639053e)) (q (w 0x34e2d888f1052a 0x562d881710029 0x188c30a848100dd 0xe425b854d0d0a) (w 0x15343ba868480df 0xe403782d9096a 0x3860be8a4680df 0xe4485817d0d09))) (q (q (w 0x4b606286f6824b 0x2a4338886b0d7d 0x494096819f018a 0x1bc2a5800904a2) (w 0xe425b800d089e 0x11dc25d86068013 0x10e40be86ec80df 0x1534342862301a6)) (q (w 0x2a601c83af096e 0x3d414b818d0fe9 0x28c34281b30c2a 0x5ac397890b013a) (w 0x1e343ae84b70152 0xe400483af001a 0x5604980148013 0xa7c2e28a4302b9)))) (q (q (q (w 0x1a1430a86230127 0xb1400b86810cd6 0x12dc2a680c1018e 0x295c04840a98072) (w 0xbd446c810700aa 0x2a1436040d384a2 0x44401882e50586 0x64c1b582db030e)) (q (w 0x33c25b854d0de2 0x34c06286e901aa 0xe4003801504b2 0x56054800d0012) (w 0x4cc0ad8151112d 0x1a1431180a9002a 0xe400684b70a9a 0xdac1438040802b))) (q (q (w 0x25ac16a80908083 0xbd408380cb04a2 0x12ec1e088568153 0x188c31c829f08ee) (w 0xebc25b854d0d0a 0x1a423840cb8072 0x16c422288e9084e 0x1e40ac833280d3)) (q (w 0xb640ba8a190036 0x18e40658297053a 0x19ec3e985f10c2a 0x188c066806902d6) (w 0x87c25b854d0d0a 0x540068039075e 0x64c0eb40098012 0x561a483a8801b)))))) (q (q (q (q (q (w 0x11dc01d84fd0335 0xb4c4ce832b0976 0xb1400b80928077 0x30406286eb018e) (w 0x19ac34286150c46 0xe4004890b0d02 0x2a52034c7c3002f 0x1bac32186cd0bf2)) (q (w 0x87c222842710a2 0x2425b87850b62 0xc3203cc03900d2 0x1543f340938696) (w 0x12740cf809901b6 0xd0c00a82ec8197 0x2a9c07983e6802b 0x15e42bb83d109c2))) (q (q (w 0x541d3851706f2 0x16540c981910126 0xa7c3758439089e 0x185c2fe81bb0c8e) (w 0x5da00ac77f113a 0x540d681af0036 0x563bf81bb0bc6 0x138c28981cb0af5)) (q (w 0x10e40a880cb002a 0x12dc2a5829f0dd6 0x1a1430485f10c46 0x19e431e867b0fa6) (w 0x1e448586810cd6 0x5c3bc803900d2 0x1adc48540098012 0xe410f80390012)))) (q (q (q (w 0x561178aa28013 0x1c48381410059 0x6240c08108802f 0x3c004401b80a6) (w 0xe65188786805b 0x1a626a84d10aa5 0x60c3ff884d0aad 0xe4444340798a6e)) (q (w 0x31437a813d053e 0x68203cc22f00f2 0x32e29b80938306 0x1bd2066c39102bd) (w 0x33409e80d3818a 0x1e0a03cc0790196 0x1eea066c079122a 0x3143754017802e))) (q (q (w 0x24a079c13d01b7 0x1e603c80cd105e 0x266c37a89a31251 0x1e0c1be882f002e) (w 0x1e41e886d907b6 0x20c27683c2802f 0xac14985af0282 0x1c29b801f0fbe)) (q (w 0x5e065801680f3 0x1a3c42d80990225 0x4f43dd89130096 0x12e003837d1336) (w 0x1b6402580c90de9 0x1ee41ec83e10f06 0x5042dc404b802e 0x3b40c187f905a2))))) (q (q (q (q (w 0x1c22783d10116 0xf6407980d88107 0x24e00b804b0106 0x24c04183d901b5) (w 0x2612041c0170096 0x12c00b80831166 0x12e0078782802f 0x1afa041c4430351)) (q (w 0x78c4cd80830162 0x3b436f82dd0282 0x36a041c0070116 0xf8402580831102) (w 0x102a025c3d107b2 0x2441c1884f012a 0x11dc25d806f03da 0x19ac31280268107))) (q (q (w 0x87c30d861f1076 0x6e409a8082804f 0x1e9c060853f00de 0x20e02587b907a2) (w 0x9c33584f50751 0x20a013c4b30c3e 0x20e06980170252 0xac2d78a910281)) (q (w 0x122015c0070ace 0x1b4c01587ab1336 0xf441e2831d07b6 0x20c00f804b0f52) (w 0x25601587868127 0x32604c86df025e 0x32403c812f0071 0xf4404c86df0f0a)))) (q (q (q (w 0x24c041804b002e 0x32e1e287848193 0x32c09783c50129 0xb5c076409587a2) (w 0x3361e887850197 0xe61e880cb0071 0x20ca079c3d10195 0x114403f829b0c4a)) (q (w 0x9c3f1883b06c2 0x50c15c86190c36 0x1b3410f83df07aa 0x3cc3bf875904fe) (w 0x25406680790072 0x12c00b83d10192 0x9e0498083003e 0x1be201cc1290259))) (q (q (w 0xac094807f818a 0xae09783d10072 0x1e401cc12f0db9 0xe2c1ed802b017a) (w 0x12c00b83d1004e 0x1e5a00bc0930106 0x8943c3400b8016 0xef43bd8157025e)) (q (w 0x1dea013c01f0016 0x9c0bd83bd04de 0x1e1a013c01707a2 0x10c4026402b92de) (w 0x1742025c5b3028a 0x28e43c3804d8b66 0xef418e877b02ae 0x5c1e88027068e)))))))) (q (q (q (q (q (q (q (w 0x1e600b8086804f 0x1e42da8317011d 0xe3c0b2408387a2 0x70c07a880d0322) (w 0x1bc410f82a5045e 0x7c2af80c506b6 0x64c0e1408f80a2 0x1343d586f90127)) (q (w 0xf440ab808f018a 0x20c1a38027003e 0xb12013c079002e 0x17c43580c71406) (w 0x9c0ab817b009b 0x4bc18e402780f2 0x201203cc0870026 0x22c076842f0852))) (q (q (w 0x21c02580790f0e 0x28e43c34079800e 0x9bc1a380cb063a 0x21c025807902f6) (w 0x7c09785ec80f3 0x1f3c45b807e8107 0x1eac0c98a990bfe 0x12c00f80830dba)) (q (w 0x1e40d283d1010e 0x9e00b83d1004e 0x452025c0130f05 0x1e7406280c3000a) (w 0x75203cc027002e 0xa7c4e086b90272 0xf4406286f500f2 0x1e600b80270f3a)))) (q (q (q (w 0x20e3dc83e50095 0x1e436c80650095 0x12e00b80270f3a 0x12c3dd80610105) (w 0x9c3ce80790db2 0x13ba00bc3d1002e 0x62400d84890422 0x9e02980d68037)) (q (w 0xa02025c00703b1 0x1c0724061800e 0x20e00387c680f3 0x8a045c0070551) (w 0x1c05c4023800e 0x741948066800f 0xacc080810504da 0x88c10b861b0bb6))) (q (q (w 0x1a9402b88af0c02 0x763dc87ad0e4e 0x15ec06e84e10019 0x1a542a889270af2) (w 0x2a6445786090cb6 0x9ca006c4b30eda 0x34a033c7110c32 0x3c3c180a10226)) (q (w 0x23e3ce86d90286 0x186c06287c10de9 0x4c3c18a991076 0x1bd2009c6d9011e) (w 0x1e7411780c510e2 0x1ae409c88c2811f 0x1f3c0618619154e 0xffc08a84eb000a))))) (q (q (q (q (w 0x55c07f87bb0b6e 0x31437a829f045e 0x9a002c013011e 0x140778115019e) (w 0x4c0478157009a 0x1bd404987a68027 0x1a52009c013018a 0xa7c11789050d86)) (q (w 0x109c0548004809b 0x16009808f11b2 0x8e2009c4e90115 0x3d40b1408f8682) (w 0x16430940958542 0x7c09387aa80b3 0x24c03f40a9834a 0x1fe0d280a9025e))) (q (q (w 0x1f4c493818d0385 0x1c9c30d809d0146 0x87c09e89ed0226 0x1e8c3be87a90de2) (w 0x1a8c43384d68127 0x28e0948193045e 0x1834027816f0995 0x28c374848105b6)) (q (w 0x6406281290dee 0x16bc0628093130a 0x694007893500fe 0x25bc0e3801f00a2) (w 0x5c00281a500fe 0x11bc55581c0800b 0x13a4038401788e6 0x2074052401989ce)))) (q (q (q (w 0xeb43c1404f8572 0x143c8800f00e3 0x18c4031868e80ff 0x1d2031c15102ce) (w 0x84c11186b900ee 0x27e404c850b101a 0x16dc41783f70106 0x1bd40a8838b00c6)) (q (w 0x1fc3ce86d900fa 0x55410d40638f76 0x1eec02f80630f06 0x1d636c80050f22) (w 0x1de03f803d0f39 0x4fc35c818900b1 0xf9402b801d059a 0x1ee403b87830142))) (q (q (w 0x1bd40a8807514f6 0x1fc3ce86d900fa 0x16601e8782803b 0x9a03ac07f0f3a) (w 0xa452f8027815a 0x143c8801d00ea 0x15ec047857880ef 0x29b44e083d1017e)) (q (w 0x85c3dd808500d6 0xac447283730426 0x1f4c30c86a10d72 0x18343e786150272) (w 0x1bd43b3829f01b2 0x17c03a821b00ee 0x1e443b6801d02ae 0x7603f879d000a)))))) (q (q (q (q (q (w 0x6a02bc3e500ad 0x62416d81810ba6 0x1ae1fb844c8037 0x1fc3ce815500b1) (w 0x272c183806280eb 0x109c03a87b9089a 0x1e74002815108da 0x25c436c87bb00fe)) (q (w 0x8402c40758db2 0x1ae411080748043 0xf42264075803a 0x7041b684730b6e) (w 0x1fc3ce800502a2 0x1dc01086f480ef 0x1eec03f879d00ea 0x8636c80050f22))) (q (q (w 0x157c2bc80250d29 0x841e8806b0f72 0x1e7400e80050db2 0x8635c87bb00fe) (w 0x55c00e819f09fd 0x8a012c07f0f3a 0x86c226882f033e 0x1e7400287910f72)) (q (w 0x1bd2011c01d00fe 0x1eec01186cb004a 0x84011c0050f22 0x14031844c8043) (w 0x1e9a031c02100b6 0xc4c17284bb0066 0x18ec1c982cd0616 0xddc05083e50c02)))) (q (q (q (w 0x18c3dc803d0f06 0x743d6876d0db2 0xdcc00287910f76 0x8402d807f0f3a) (w 0x1a9402c40218046 0x29ec3dc813f0047 0x8403f879d02a2 0x8844b8801d0442)) (q (w 0xce36c86b9003a 0xc4c25d800d0f4d 0xf43c18057059a 0x7421c8aa707a2) (w 0x1ee402d83730db2 0x1e74019815b14f6 0x8a006c07f0042 0x3437a821f026e))) (q (q (w 0xcc0ad8a7b0f72 0x1fc3ce801d0db2 0x86012800d8042 0x8437a813901b1) (w 0x22442240238d72 0x340ab801d033e 0x8c02d807f0f3a 0x11a006c0210dea)) (q (w 0x3c3c3401d800a 0x8e10d84170043 0x3400f80670f55 0xa8447d8272804b) (w 0x86c012802109e6 0x5aa00ec01d0046 0x1400689e9001e 0x694006401d803a))))) (q (q (q (q (w 0x1df40a7810c8043 0x249c1218515001e 0x19643e984cb0af2 0x133c30c861b0f9e) (w 0x1c9c352809b013e 0x87c20784a510c2 0xf84010801f00a2 0x760a1800d003a)) (q (w 0x1b3c00783ad0d99 0x76043801d000a 0x2540ce80fd0879 0x962da817e8047) (w 0x16d41cf4033801a 0x4bc00080de80af 0x140198057029a 0x742278347003e))) (q (q (w 0x5543d54001801a 0x7c3be817b12fe 0x17c00d851e8067 0x28e403e86f902f6) (w 0x60c29c891f0ae6 0x16cc0bf401b8066 0x34007801a8067 0x7200dc001003a)) (q (w 0x8c3d5403d807a 0x1ed407b8a988047 0x25bc0118a390f0e 0x7401e800d003e) (w 0x1b7200dc01b0002 0x7c3698a390066 0x6c00e8001001a 0x131448f80388003)))) (q (q (q (w 0x6c36980010a72 0x6006801f003a 0xa84275860f1351 0x37a00dc4f3045e) (w 0x7c0a6801b0d16 0x1407c821b0f0a 0x20200dc00d02f6 0x1bac2d781030026)) (q (w 0x6c097812901be 0x1e140a6877b0a6e 0x86c000801f001e 0x4e002800d01f2) (w 0x6e07580b102d9 0x94097812301bd 0x3ac005801b02ae 0x7c0028013089e))) (q (q (w 0x1a52009c001001a 0xf4a00dc0a508d2 0x13c14b829d07ba 0x115400d401d90b2) (w 0x64c07b8015003a 0x1f9a00ac21f045e 0x1bac0a4817b10d6 0x13d417388288037)) (q (w 0x6c259801506c2 0x7c3be877f1102 0x4c0078001001a 0xeb4002804700a2) (w 0x560028087008e 0xafc02284f50935 0xc541f180a48037 0x198434a80dd0036))))))) (q (q (q (q (q (q (w 0x12740b9809d059e 0x64c07b8aa3048a 0x1eac3da84b3045e 0x49c01581570246) (w 0x8410f8051008e 0x4006801f000a 0x600a800f0026 0x1eaa002c2fb0f51)) (q (w 0xb437c400d805a 0x5601687a08027 0x1b4a00dc0b51411 0x250a005c7a90016) (w 0x11dc0e6401d884e 0x145402e4021830a 0x1a42a980350b3a 0x243c340238542))) (q (q (w 0x6e00d8022804b 0x215a011c3b10001 0x1b3c1c88027009a 0x1de42b98155033a) (w 0x40078009055e 0xbc41b383108057 0xc042c180e28067 0x54c010811f0032)) (q (w 0x22e40b7811b0232 0x55c29f822f10e6 0x22640e7809707fe 0x3c00482af08ee) (w 0x2442b4853f0002 0x194367803300de 0x1de4157802b0f26 0x21c007805f0012)))) (q (q (q (w 0x13200cc001095e 0x62010c19d0722 0x9c42b401981a2 0x2c0cc86d30042) (w 0x1df4006879700ca 0x64010c001001e 0x9e2ba80008033 0x7602f81850039)) (q (w 0x7200cc019004d 0x1e5200ec02111b2 0x740008019005a 0x11e40904019810e) (w 0xa840c2816b0d96 0x41d780090f0e 0x7600c800f0746 0x108c2ce85091411))) (q (q (w 0x1a842a680fb0fce 0x1f3c30a86190cf2 0xa8400e853f0d3e 0xebc00780090f0e) (w 0xb6200ec0010032 0xe8c000801d001e 0x113c3e1401d8032 0x40078491003a)) (q (w 0x2ec13d402181a2 0xce0008021001e 0xcc0118a390039 0x142588026803b) (w 0xcc0008021003a 0x6a00ec02b000b 0x188c30486590fc6 0x15340cb86850cf2))))) (q (q (q (q (w 0x1e540d184f30506 0x84002878b0176 0x4007801d02d6 0x6e0708000800b) (w 0x4a00ec3b30001 0x4013801b018a 0x2011c0050037 0x26343be402b8962)) (q (w 0x8400e802b0f52 0x760118067000a 0x8c00cc4b10031 0x7400283a30002) (w 0x141d18018803b 0x124c08e40198002 0x14105899b0092 0x6400e80230042))) (q (q (w 0x12c43d540058046 0xb40108023000a 0x12dc00d40058002 0xaba00cc0050002) (w 0x640078009004e 0x1400084b70002 0x42001c0030003 0x14c09540058002)) (q (w 0xfc08b4011858a 0x3440c4805f0022 0x4087836b014e 0x36a00cc003000a) (w 0x12d40c9808d083e 0xecc3c3877d0542 0x64007800902c2 0x6e227800f0f86)))) (q (q (q (w 0x7614f813d080d 0xec17a896b016d 0x34a010c7a7020e 0x763dd8021003a) (w 0xc6c0c984b30215 0x5843d3802389e6 0x6400e80278b2a 0xec400cc01b0f22)) (q (w 0x6600c800f00e2 0x6400dc001005d 0x7610d80f88033 0x2ca015c00104ad) (w 0x41b5402d8002 0xce0008186805f 0x79a01ac00100c1 0x403c40398002))) (q (q (w 0xf600083c08077 0x2aa01fc00105c1 0x413340458002 0x13e00080ae809b) (w 0x29a028c001021d 0x40d540538002 0x16600080f080af 0x1a02ec001036d)) (q (w 0x402040078002 0x62406380108003 0x144017800500a6 0x10625a85848023) (w 0x4a029c019010d 0x4e0628261053e 0x22b201cc03902d1 0x42030c3e5026e)))))) (q (q (q (q (q (w 0x1962ca806382c2 0x87c0208a210015 0x2e0328019096e 0x2c03280410091) (w 0x14c23280268017 0x584005804500ca 0x188c31c400b8b2a 0x9e150890b0d0a)) (q (w 0x6c3d3404180ca 0x2c2af831b0082 0x2e2ca816100ca 0x84c0c581371199) (w 0x42408b86eb0083 0x17c15082b500ba 0x624028800500ae 0xebc0014045801e))) (q (q (w 0x1160058053008a 0x12600781a50f05 0x17637a800500b9 0x17402b806104e9) (w 0x3c023821b034a 0x14c02280490016 0x5ac00e844c808b 0x9e0138044803b)) (q (w 0x8e00780230639 0x18b2023c1310f21 0x4ec31f83a706e6 0x12615083cd0846) (w 0x1bd43188a61002d 0x3c01781570092 0x1e9c13a84770976 0x8042b985950b6e)))) (q (q (q (w 0xc6c0238377043e 0x8c007801d0abe 0x14c0058045004e 0x16c1e686b4802f) (w 0x55c01c80590de2 0x7c369801f009a 0x11c10f8201002e 0x8c00e855f0636)) (q (w 0x9c0078053008a 0x943c1400b8016 0x3c0048062802f 0x543ce401d8006) (w 0x1eec01b8010802b 0x6400a8003003a 0x243ca40038016 0xa7c02040118f22))) (q (q (w 0x17c13a81170212 0xe8c02e800500ae 0xebc3ce80510312 0x3c00c800b002e) (w 0x4a001c1a50006 0x1a1400686150326 0x2425b854d02c2 0x16001800f0016)) (q (w 0xb9414f817913b1 0x14bc06286c10dea 0xc4161835d091a 0xb14016803305b6) (w 0x3bc06384b314a2 0x1eec01084310182 0x87c005802f000a 0x4400c80870006))))) (q (q (q (q (w 0x1bd2002c00f0016 0x39c0484009828e 0xb0c01d835d0556 0xcc16d803f00da) (w 0x10c0b4800701aa 0x55c00484390072 0x140a003c491009e 0x1cc114893b13ee)) (q (w 0xac0f8862f0116 0xb0c198848d0a62 0xcc02a82db0062 0x10e40a88169005a) (w 0x124400381470dea 0x29b2003c029005e 0xa1403d8313066e 0x26ec1b9805b154e))) (q (q (w 0x12c074811a8013 0x13f400082c5006a 0x12a4253822d05f2 0x23343e7818b04ba) (w 0x4ec2b181390c32 0xe8c37a829f0012 0x11dc25d803d001e 0x2fc0b48157009e)) (q (w 0x11dc25d803d1376 0x29f41ab821a8003 0x12ec01e800104ea 0x1eec00387a708ee) (w 0xe8c10f8017075e 0x640058087000a 0xd8003001e 0x0)))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595842 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1144 21),Z2372,Z3564⟩,⟨Z402,Z1532,(R u114 Z2583 114),Z3862⟩,⟨(R Z694 u30 30),(R u100 Z1845 100),(R Z2853 u120 120),Z3984⟩,⟨(R u114 Z925 114),(R u121 Z2100 121),Z3198,Z4119⟩⟩,⟨⟨(R u65 Z64 65),(R u56 Z1201 56),Z2398,Z3618⟩,⟨Z478,(R u32 (R u27 Z1560 27) 32),Z2636,Z3886⟩,⟨Z724,(R u101 Z1895 101),(R u121 Z2931 121),Z4012⟩,⟨(R Z983 u91 91),(R Z2169 u108 108),Z3240,Z4140⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1288,Z2425,Z3722⟩,⟨(R u76 (R u75 Z542 75) 76),(R u37 (R u1 Z1677 1) 37),Z2682,Z3941⟩,⟨Z792,Z1958,(R u121 Z2978 121),Z4033⟩,⟨Z1040,(R u101 Z2307 101),Z3322,Z1040⟩⟩,⟨⟨Z261,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2470,Z3792⟩,⟨Z622,(R u114 Z1757 114),(R u56 Z2767 56),Z3962⟩,⟨(R u21 (R u1 Z842 1) 21),(R u56 Z2019 56),(R u57 Z3111 57),Z4085⟩,⟨(R Z1102 u30 30),Z2345,Z3470,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1166 85),Z2376,Z3570⟩,⟨(R Z429 u11 11),Z1544,(R u114 Z2590 114),Z3868⟩,⟨Z700,(R (R u100 Z1865 100) u108 108),(R u56 Z2866 56),Z3995⟩,⟨Z930,Z2112,Z3205,Z4124⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1230 u96 96) u120 120),Z2409,Z3644⟩,⟨(R u76 Z489 76),Z1595,(R Z2644 u123 123),Z3901⟩,⟨(R u75 Z756 75),(R u37 Z1912 37),(R u121 Z2939 121),Z4016⟩,⟨Z992,(R u75 Z2214 75),(R Z3260 u123 123),Z4152⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1312 u28 28) u58 58),Z2432,Z3755⟩,⟨(R u75 Z551 75),(R u101 (R u65 Z1703 65) 101),(R u114 (R u100 Z2689 100) 114),Z3947⟩,⟨(R u76 Z804 76),(R u37 Z1970 37),(R u121 Z2982 121),Z4040⟩,⟨(R u85 Z1061 85),(R u101 Z2317 101),Z3331,(R u85 Z1061 85)⟩⟩,⟨⟨Z284,(R u76 Z1440 76),Z2481,Z3828⟩,⟨Z650,Z1785,(R u114 Z2797 114),Z3968⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2044 100),(R u121 Z3137 121),Z4092⟩,⟨(R u85 Z1106 85),Z2356,Z3508,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1171 85),Z2382,Z3577⟩,⟨(R u75 (R u65 Z446 65) 75),(R Z1548 u96 96),Z2594,Z3876⟩,⟨Z709,(R (R u100 Z1869 100) u108 108),(R (R u56 Z2884 56) u64 64),Z3999⟩,⟨(R u27 Z944 27),(R u44 Z2130 44),Z3209,Z4130⟩⟩,⟨⟨Z87,(R u57 Z1242 57),Z2414,Z3665⟩,⟨(R u76 Z498 76),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u56 Z2652 56),Z3908⟩,⟨Z774,(R u101 Z1935 101),(R u121 Z2943 121),Z4023⟩,⟨Z1023,(R u44 Z2229 44),Z3293,Z4158⟩⟩,⟨⟨(R u100 Z180 100),Z1336,Z2437,Z3762⟩,⟨(R u76 (R u75 Z596 75) 76),(R u100 Z1749 100),(R u37 (R u21 Z2716 21) 37),Z3952⟩,⟨(R u76 Z810 76),(R u101 Z1987 101),Z3096,Z4045⟩,⟨(R u85 Z1066 85),Z2329,Z3341,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1470 u30 30),(R Z2486 u108 108),Z3833⟩,⟨(R Z666 u69 69),(R u100 Z1797 100),Z2806,Z3974⟩,⟨Z894,Z2052,Z3155,Z4099⟩,⟨(R u85 Z1110 85),Z2362,Z3515,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1193 32),Z2389,Z3614⟩,⟨Z459,(R u32 Z1556 32),(R Z2618 u59 59),Z3881⟩,⟨Z719,(R u101 Z1889 101),(R u57 Z2925 57),Z4006⟩,⟨(R u27 Z956 27),(R Z2164 u108 108),(R (R Z3233 u59 59) u64 64),Z4135⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1268 121),Z2418,Z3708⟩,⟨Z502,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u114 Z2675 114),Z3915⟩,⟨(R u32 Z785 32),(R u101 Z1939 101),(R u121 (R u114 Z2974 114) 121),Z4028⟩,⟨Z1036,(R u37 Z2278 37),(R (R Z3314 u96 96) u120 120),Z4165⟩⟩,⟨⟨(R u76 Z184 76),Z1340,(R Z2459 u64 64),Z3784⟩,⟨(R u76 Z608 76),(R u100 Z1753 100),(R u101 (R u85 Z2742 85) 101),Z3958⟩,⟨Z818,(R u101 Z1998 101),(R (R Z3103 u108 108) u123 123),Z4081⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2341,Z3452,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z335,(R u85 Z1487 85),(R u114 Z2568 114),Z3858⟩,⟨Z675,(R u100 Z1801 100),(R u56 Z2815 56),Z3980⟩,⟨Z920,(R u57 Z2076 57),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4114⟩,⟨(R u21 Z1131 21),Z2368,Z3524,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),Z2373,Z3566⟩,⟨Z404,Z1533,(R u114 Z2586 114),Z3863⟩,⟨(R Z696 u30 30),(R u100 Z1848 100),(R Z2855 u120 120),Z3990⟩,⟨(R u114 Z927 114),(R u121 Z2102 121),Z3199,Z4121⟩⟩,⟨⟨(R u65 Z65 65),(R u56 (R u32 Z1202 32) 56),Z2401,Z3619⟩,⟨Z479,(R u32 Z1562 32),Z2639,Z3897⟩,⟨(R Z747 u11 11),(R u101 Z1898 101),(R u121 Z2932 121),Z4013⟩,⟨(R Z988 u91 91),Z2170,Z3245,Z4148⟩⟩,⟨⟨(R u65 Z130 65),Z1296,Z2426,Z3724⟩,⟨(R u76 (R u75 Z543 75) 76),(R u37 (R u1 Z1678 1) 37),(R u100 Z2683 100),Z3942⟩,⟨(R u32 Z793 32),(R u37 Z1959 37),(R u121 Z2979 121),Z4036⟩,⟨Z1041,(R u101 Z2310 101),Z3325,Z1041⟩⟩,⟨⟨Z262,(R u76 Z1434 76),Z2471,Z3816⟩,⟨(R Z644 u5 5),(R u114 Z1758 114),(R u56 Z2768 56),Z3963⟩,⟨(R u21 (R u1 Z847 1) 21),(R u56 Z2025 56),(R u57 Z3112 57),Z4086⟩,⟨(R u85 Z1103 85),Z2346,Z3488,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),Z2378,Z3572⟩,⟨(R u75 (R u65 Z434 65) 75),Z1545,(R u114 Z2591 114),Z3873⟩,⟨Z701,(R (R u100 Z1866 100) u108 108),(R u56 Z2875 56),Z3996⟩,⟨Z936,Z2117,Z3206,Z4126⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1232 u96 96) u120 120),Z2411,Z3649⟩,⟨Z495,Z1599,(R Z2645 u123 123),Z3904⟩,⟨(R u75 Z761 75),(R u101 Z1932 101),(R u121 Z2940 121),Z4017⟩,⟨(R Z1010 u28 28),(R (R Z2217 u108 108) u123 123),(R Z3262 u123 123),Z4153⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2433,Z3756⟩,⟨(R u75 Z556 75),(R u101 (R u65 Z1704 65) 101),(R u100 Z2693 100),Z3948⟩,⟨Z805,(R u37 Z1972 37),Z3052,Z4041⟩,⟨(R u85 Z1062 85),(R u101 Z2320 101),Z3333,(R u85 Z1062 85)⟩⟩,⟨⟨Z288,(R (R Z1442 u91 91) u96 96),(R Z2482 u108 108),Z3829⟩,⟨Z651,(R Z1787 u36 36),(R u114 Z2798 114),Z3970⟩,⟨(R u85 (R u65 Z873 65) 85),Z2046,(R u121 Z3138 121),Z4094⟩,⟨(R u85 Z1107 85),Z2358,Z3509,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,Z2386,Z3578⟩,⟨(R u75 (R u65 Z447 65) 75),(R Z1550 u96 96),Z2601,Z3878⟩,⟨Z711,(R (R u100 Z1870 100) u108 108),(R (R u56 Z2885 56) u64 64),Z4000⟩,⟨(R u27 Z945 27),(R Z2142 u58 58),Z3210,Z4131⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2415,Z3668⟩,⟨(R u76 Z499 76),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u56 Z2654 56),Z3909⟩,⟨Z777,(R u101 Z1936 101),(R u121 Z2944 121),Z4024⟩,⟨Z1029,(R u44 Z2235 44),Z3296,Z4159⟩⟩,⟨⟨(R u76 Z181 76),Z1337,(R u44 Z2442 44),Z3763⟩,⟨(R u76 (R u75 Z597 75) 76),(R u114 (R u100 Z1750 100) 114),(R u37 (R u21 Z2719 21) 37),Z3954⟩,⟨Z812,(R u101 Z1995 101),(R (R Z3099 u108 108) u123 123),Z4047⟩,⟨(R u85 Z1068 85),Z2332,Z3378,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z297 u69 69),(R u85 Z1475 85),(R Z2487 u108 108),Z3835⟩,⟨(R Z669 u69 69),(R u100 Z1798 100),(R u56 Z2811 56),Z3976⟩,⟨Z897,(R u100 Z2055 100),Z3158,Z4100⟩,⟨(R u85 Z1111 85),Z2365,Z3517,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 (R u32 Z1197 32) 56),Z2390,Z3615⟩,⟨Z465,(R u32 Z1557 32),(R Z2619 u59 59),Z3882⟩,⟨Z720,(R u101 Z1890 101),(R u57 Z2927 57),Z4007⟩,⟨Z968,(R Z2165 u108 108),(R (R Z3234 u59 59) u64 64),Z4136⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1271 121),Z2420,Z3713⟩,⟨Z503,Z1659,(R u114 (R u100 Z2676 100) 114),Z3916⟩,⟨Z786,(R u101 Z1940 101),(R u121 Z2975 121),Z4029⟩,⟨Z1037,(R u37 Z2290 37),(R (R Z3315 u96 96) u120 120),Z4166⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2464,Z3786⟩,⟨(R (R u76 Z617 76) u108 108),(R u114 (R u100 Z1754 100) 114),(R u101 (R u85 Z2745 85) 101),Z3959⟩,⟨(R u76 Z821 76),(R u101 Z1999 101),(R Z3104 u108 108),Z4082⟩,⟨(R u21 Z1077 21),Z2342,Z3456,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z352 u69 69),(R u85 Z1490 85),(R u114 Z2573 114),Z3859⟩,⟨Z678,Z1808,Z2849,Z3981⟩,⟨(R u114 Z922 114),(R u57 Z2080 57),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4115⟩,⟨(R u21 Z1133 21),Z2369,Z3525,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1158 85),Z2374,Z3568⟩,⟨Z405,Z1536,(R u114 Z2588 114),Z3864⟩,⟨(R Z697 u30 30),(R u100 Z1856 100),(R Z2856 u120 120),Z3991⟩,⟨(R u114 Z928 114),(R u121 Z2106 121),Z3200,Z4122⟩⟩,⟨⟨(R u65 Z66 65),Z1214,Z2402,Z3620⟩,⟨(R u76 Z486 76),(R u32 Z1563 32),(R Z2641 u123 123),Z3899⟩,⟨(R u75 Z751 75),(R u101 (R Z1904 u69 69) 101),(R u121 Z2933 121),Z4014⟩,⟨Z989,(R u44 Z2175 44),(R Z3258 u123 123),Z4149⟩⟩,⟨⟨Z147,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2427,Z3725⟩,⟨(R u76 (R u75 Z545 75) 76),(R u101 (R u65 Z1692 65) 101),(R u114 (R u100 Z2687 100) 114),Z3943⟩,⟨(R u32 Z797 32),(R u37 Z1960 37),(R u121 (R u114 Z2980 114) 121),Z4037⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2311 101),Z3327,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z264,Z1435,Z2475,Z3826⟩,⟨Z647,Z1765,(R Z2778 u50 50),Z3964⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2033 u36 36),(R u57 Z3118 57),Z4089⟩,⟨(R u85 Z1104 85),Z2348,Z3491,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1168 85),Z2379,Z3574⟩,⟨(R u65 Z437 65),Z1546,(R u114 Z2592 114),Z3874⟩,⟨Z704,(R u100 Z1867 100),(R (R u56 Z2880 56) u64 64),Z3997⟩,⟨(R u27 Z941 27),(R u44 Z2121 44),Z3207,Z4127⟩⟩,⟨⟨(R u65 Z70 65),Z1235,Z2412,Z3651⟩,⟨(R u76 Z496 76),(R (R Z1600 u91 91) u96 96),(R Z2646 u123 123),Z3905⟩,⟨(R u75 Z762 75),(R u101 Z1933 101),(R u121 Z2941 121),Z4020⟩,⟨(R Z1011 u28 28),(R u44 Z2224 44),(R Z3263 u123 123),Z4156⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1316,Z2434,Z3758⟩,⟨(R (R u75 Z564 75) u91 91),Z1712,Z2700,Z3950⟩,⟨Z807,(R u101 Z1985 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4043⟩,⟨(R u85 Z1064 85),(R u101 Z2322 101),Z3337,(R u85 Z1064 85)⟩⟩,⟨⟨Z290,(R u21 Z1461 21),(R Z2483 u108 108),Z3830⟩,⟨Z657,(R Z1788 u36 36),Z2799,Z3971⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2048 100),(R u121 Z3143 121),Z4097⟩,⟨(R u85 Z1108 85),Z2359,Z3510,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 Z1189 56),Z2387,Z3579⟩,⟨(R u65 Z449 65),Z1553,(R Z2615 u59 59),Z3879⟩,⟨Z715,(R u37 Z1873 37),(R u57 Z2923 57),Z4003⟩,⟨Z946,Z2150,Z3211,Z4132⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u27 Z1248 27) 57),Z2416,Z3670⟩,⟨(R u76 Z500 76),(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2656,Z3911⟩,⟨Z779,(R u101 Z1937 101),(R (R u121 Z2945 121) u123 123),Z4025⟩,⟨Z1030,(R u44 (R (R Z2245 u12 12) u36 36) 44),Z3302,Z4160⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1338,(R u44 Z2448 44),Z3764⟩,⟨(R u76 (R u75 Z599 75) 76),(R u100 Z1751 100),(R u37 (R u21 Z2720 21) 37),Z3955⟩,⟨(R u76 Z814 76),(R u101 Z1996 101),(R (R Z3101 u108 108) u123 123),Z4048⟩,⟨(R u85 Z1069 85),Z2333,Z3408,(R u85 Z1069 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1481 85),(R Z2511 u50 50),Z3841⟩,⟨(R Z670 u69 69),(R u100 Z1799 100),(R u56 Z2812 56),Z3978⟩,⟨(R Z906 u50 50),(R Z2061 u120 120),(R (R Z3179 u58 58) u64 64),Z4101⟩,⟨(R u85 Z1112 85),Z2366,Z3519,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u32 Z1199 32),Z2391,Z3616⟩,⟨Z469,(R u32 (R u27 Z1558 27) 32),(R Z2620 u59 59),Z3883⟩,⟨Z722,(R u101 Z1891 101),(R u57 Z2928 57),Z4008⟩,⟨Z969,(R Z2166 u108 108),(R (R Z3236 u59 59) u64 64),Z4138⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1280 121),Z2421,Z3716⟩,⟨Z505,(R u37 (R u1 Z1666 1) 37),(R u114 Z2677 114),Z3917⟩,⟨(R u32 Z787 32),(R u101 Z1941 101),(R u121 Z2976 121),Z4031⟩,⟨Z1038,(R u37 Z2296 37),(R (R Z3316 u96 96) u120 120),Z4167⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2465,Z3787⟩,⟨Z618,(R u114 Z1755 114),(R u101 (R u85 Z2746 85) 101),Z3960⟩,⟨Z830,(R u101 Z2000 101),Z3105,Z4083⟩,⟨(R u21 Z1080 21),Z2343,Z3458,(R u21 Z1080 21)⟩⟩,⟨⟨Z400,(R u85 Z1493 85),(R u114 Z2574 114),Z3860⟩,⟨Z684,Z1811,Z2850,Z3982⟩,⟨Z923,(R u121 Z2093 121),Z3192,Z4117⟩,⟨(R u21 Z1140 21),Z2370,Z3531,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1159 85),Z2375,Z3569⟩,⟨Z406,Z1543,(R u114 Z2589 114),Z3866⟩,⟨Z698,(R u100 Z1857 100),(R u56 Z2863 56),Z3992⟩,⟨(R u114 Z929 114),(R u121 Z2109 121),Z3204,Z4123⟩⟩,⟨⟨(R u65 Z67 65),Z1220,Z2406,Z3635⟩,⟨(R u76 Z488 76),(R u27 Z1572 27),(R Z2642 u123 123),Z3900⟩,⟨Z753,(R u37 Z1908 37),(R u121 Z2934 121),Z4015⟩,⟨Z990,(R (R Z2196 u11 11) u59 59),(R Z3259 u123 123),Z4151⟩⟩,⟨⟨Z153,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2428,Z3742⟩,⟨(R u76 (R u75 Z547 75) 76),(R u101 (R u65 Z1698 65) 101),(R u114 Z2688 114),Z3944⟩,⟨(R Z799 u12 12),(R u37 Z1969 37),(R u121 (R u114 Z2981 114) 121),Z4039⟩,⟨(R u85 Z1060 85),(R u101 Z2313 101),Z3328,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u76 Z1436 76),Z2477,Z3827⟩,⟨Z648,Z1782,(R u114 Z2796 114),Z3967⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z2042 100),(R u121 Z3132 121),Z4090⟩,⟨(R u85 Z1105 85),Z2351,Z3495,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1170 85),Z2381,Z3575⟩,⟨(R u75 (R u65 Z443 65) 75),(R Z1547 u96 96),(R u114 Z2593 114),Z3875⟩,⟨Z705,(R (R u100 Z1868 100) u108 108),(R (R u56 Z2881 56) u64 64),Z3998⟩,⟨Z943,Z2124,Z3208,Z4128⟩⟩,⟨⟨(R u65 Z71 65),(R u57 (R u27 Z1239 27) 57),Z2413,Z3661⟩,⟨(R u76 Z497 76),(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2647,Z3907⟩,⟨(R u75 Z763 75),(R u101 Z1934 101),(R u121 Z2942 121),Z4021⟩,⟨(R Z1014 u28 28),(R u44 Z2226 44),Z3291,Z4157⟩⟩,⟨⟨(R u76 Z178 76),Z1335,Z2435,Z3761⟩,⟨(R u76 (R u75 Z594 75) 76),(R (R Z1735 u36 36) u50 50),(R u37 (R u21 Z2710 21) 37),Z3951⟩,⟨(R u76 Z808 76),(R u101 Z1986 101),Z3091,Z4044⟩,⟨(R u85 Z1065 85),Z2325,Z3339,(R u85 Z1065 85)⟩⟩,⟨⟨Z291,(R u21 Z1467 21),(R Z2484 u108 108),Z3832⟩,⟨(R Z665 u69 69),(R u100 Z1796 100),(R Z2803 u120 120),Z3972⟩,⟨Z883,(R u100 Z2050 100),(R u121 Z3144 121),Z4098⟩,⟨(R u85 Z1109 85),Z2361,Z3512,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,(R u56 (R u32 Z1191 32) 56),Z2388,Z3589⟩,⟨(R u65 Z450 65),(R u32 (R u27 Z1554 27) 32),(R Z2616 u59 59),Z3880⟩,⟨Z718,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z4004⟩,⟨(R u27 Z954 27),Z2161,(R (R Z3232 u59 59) u64 64),Z4134⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u57 (R u27 Z1251 27) 57),Z2417,Z3689⟩,⟨(R u76 Z501 76),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u56 Z2665 56),Z3913⟩,⟨(R u32 Z780 32),(R u101 Z1938 101),(R u121 Z2973 121),Z4027⟩,⟨Z1033,Z2276,(R (R Z3312 u96 96) u120 120),Z4161⟩⟩,⟨⟨(R u100 Z183 100),Z1339,(R u44 Z2453 44),Z3774⟩,⟨(R u76 Z603 76),(R u114 (R u100 Z1752 100) 114),(R u101 (R u85 Z2736 85) 101),Z3956⟩,⟨(R u76 Z816 76),(R u101 Z1997 101),(R (R Z3102 u108 108) u123 123),Z4049⟩,⟨(R u85 Z1073 85),Z2335,Z3447,(R u85 Z1073 85)⟩⟩,⟨⟨Z331,(R u85 Z1482 85),(R u121 (R u114 Z2516 114) 121),Z3854⟩,⟨Z671,(R u100 Z1800 100),(R u56 Z2813 56),Z3979⟩,⟨(R Z908 u50 50),(R u57 Z2067 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4102⟩,⟨(R u21 Z1130 21),Z2367,Z3521,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 (R u32 Z1200 32) 56),Z2392,Z3617⟩,⟨Z476,(R u32 (R u27 Z1559 27) 32),Z2630,Z3885⟩,⟨Z723,(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4011⟩,⟨Z972,(R Z2167 u108 108),Z3239,Z4139⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R Z1282 u91 91),Z2424,Z3719⟩,⟨(R u76 (R u75 Z539 75) 76),(R u37 (R u1 Z1672 1) 37),(R u100 Z2681 100),Z3940⟩,⟨(R u32 Z791 32),Z1957,(R u121 (R u114 Z2977 114) 121),Z4032⟩,⟨Z1039,(R u101 Z2304 101),Z3321,Z1039⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2469,Z3789⟩,⟨Z621,Z1756,Z2753,Z3961⟩,⟨(R u21 (R u1 Z836 1) 21),Z2011,(R u57 Z3106 57),Z4084⟩,⟨(R u21 Z1083 21),Z2344,Z3467,(R u21 Z1083 21)⟩⟩,⟨⟨Z401,Z1496,(R u114 Z2579 114),Z3861⟩,⟨Z686,Z1817,Z2852,Z3983⟩,⟨(R u114 Z924 114),(R u121 Z2096 121),Z3197,Z4118⟩,⟨(R u21 Z1142 21),Z2371,Z3563,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
