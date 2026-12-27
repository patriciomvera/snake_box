import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218149) (lf 5839151123) (lf 958517)) (node (lf 1207006484530044932) (lf 1098981675319459988) (lf 139103322218715) (lf 9445881521099733975230)) (node (lf 12282159251) (lf 55531042021381) (lf 4280131071041755430948) (lf 3293511)) (node (lf 125905692565637) (lf 14631420108) (lf 7315497005) (lf 139650191573046))) (node (node (lf 10000343173) (lf 11879702671) (lf 121510330671253) (lf 16577781975)) (node (lf 2951695242168969052172) (lf 9076653868811560468630) (lf 53332690034775) (lf 3350935)) (node (lf 1269787) (lf 1630279) (lf 56631493189671) (lf 3228003)) (node (lf 100617059377319) (lf 13758931085) (lf 69826438291535) (lf 139652204838996))) (node (node (lf 4765048839) (lf 97318390276241) (lf 999917328870719638) (lf 2072701)) (node (lf 12013723795) (lf 68723570860085) (lf 123710025195735) (lf 3227941)) (node (lf 2214780943) (lf 118210990497927) (lf 57731273498697) (lf 3342715)) (node (lf 468400752277372964) (lf 14027448463) (lf 60480119504944) (lf 468400752277372964))) (node (node (lf 40134926016521) (lf 12550824083) (lf 14967070931) (lf 9445872513900345131196)) (node (lf 1745045) (lf 4228309039) (lf 1153045214564942032) (lf 3178813)) (node (lf 29140078370853) (lf 468418346611163144) (lf 7047028777) (lf 1474612)) (node (lf 1532077) (lf 5436416017) (lf 2007251) (lf 1532077)))) (node (node (node (lf 1106053) (lf 3288719399) (lf 14698602707) (lf 7852564565)) (node (lf 13758472325) (lf 34638307581975) (lf 16980353243) (lf 141304359002337)) (node (lf 14429905047) (lf 117111747322053) (lf 130307766132901) (lf 3244363)) (node (lf 1368103) (lf 7315529805) (lf 139104127590605) (lf 1835104))) (node (node (lf 13221601413) (lf 16040452263) (lf 1098995421161226388) (lf 8523849851)) (node (lf 7674638256168252850316) (lf 4094124059) (lf 69825498701911) (lf 3244301)) (node (lf 12684845197) (lf 56630687899719) (lf 468430992672604198) (lf 3309933)) (node (lf 127005875314855) (lf 1695823) (lf 140203773452463) (lf 125359358771296))) (node (node (lf 13355786375) (lf 3691421747) (lf 9076798001593970114710) (lf 563017031416119388)) (node (lf 46732801122323) (lf 12685107381) (lf 140202833862863) (lf 3211559)) (node (lf 6375858209) (lf 127007486173319) (lf 7047274537) (lf 117657408552976)) (node (lf 128104447402149) (lf 16040845519) (lf 958547) (lf 128104447402149))) (node (node (lf 92918464454791) (lf 29140480991253) (lf 1810525) (lf 9445872510601273245884)) (node (lf 12147925125) (lf 11732696719070832541742) (lf 1153045214564843680) (lf 3326269)) (node (lf 55528088969221) (lf 936859236700815496) (lf 128108608430249) (lf 125356405981236)) (node (lf 3288703013) (lf 114912858284177) (lf 2023635) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 51132995625029) (lf 16980549845)) (node (lf 113261375774854) (lf 34088551759894) (lf 139103322218701) (lf 3162371)) (node (lf 10805764245) (lf 117111478853765) (lf 8707908163813707907236) (lf 3178833)) (node (lf 30239321546759) (lf 7315628109) (lf 130307430383788) (lf 2080894))) (node (node (lf 7231862348606289805445) (lf 1450033) (lf 52232641470487) (lf 8523833403)) (node (lf 1812111379) (lf 8254906427) (lf 8523620447) (lf 3227925)) (node (lf 990879889287708812) (lf 56630687883271) (lf 9076870068535266394278) (lf 3285391)) (node (lf 127005875298439) (lf 7449731143) (lf 131407076245678) (lf 126459138850916))) (node (node (lf 11208417415) (lf 3691405331) (lf 6241869851) (lf 4612235521360850026556)) (node (lf 1220755) (lf 139100905971885) (lf 1144037465621479630) (lf 3162411)) (node (lf 1318945) (lf 1035945575865442438) (lf 860261) (lf 1376296)) (node (lf 1044928033423917192) (lf 53331750412361) (lf 1007667) (lf 1044928033423917192))) (node (node (lf 9731907717) (lf 522450545680990228) (lf 53332555767885) (lf 69827176546398)) (node (lf 1237015) (lf 139650796044462) (lf 194620404039779) (lf 3350935)) (node (lf 10773348923201055662084) (lf 1044949476249731208) (lf 128108541313192) (lf 1490998)) (node (lf 7315234853) (lf 123709085556881) (lf 2056371) (lf 7315234853)))) (node (node (node (lf 2483200005) (lf 7449600047) (lf 522468140014780436) (lf 16443416757)) (node (lf 26940249612297) (lf 1107989974220161190) (lf 14832804045) (lf 3252619)) (node (lf 10738647188) (lf 125908377182341) (lf 1892455) (lf 3342685)) (node (lf 56628540137479) (lf 15906513101) (lf 7449927759) (lf 138551887888456))) (node (node (lf 4764803079) (lf 26941055115281) (lf 47834259308566) (lf 16980599003)) (node (lf 10134659219) (lf 12685107355) (lf 69825364418639) (lf 3326235)) (node (lf 990895282853150860) (lf 118211393167559) (lf 9076870067985174806694) (lf 3187075)) (node (lf 1384489) (lf 4058707078566841466894) (lf 7315529777) (lf 139653412798566))) (node (node (lf 1122313) (lf 12550840499) (lf 4501428942933745877018) (lf 141304224653533)) (node (lf 14295408787) (lf 1564735) (lf 53332622934096) (lf 3309867)) (node (lf 1843361) (lf 44535120453641) (lf 7047258153) (lf 125355600674856)) (node (lf 483373) (lf 5436448841) (lf 549502932790951986) (lf 483373))) (node (node (lf 11342585993) (lf 1098981675319574692) (lf 12839366271999406669900) (lf 141304358756543)) (node (lf 3691175943) (lf 55531042054213) (lf 55531981545509) (lf 3293509)) (node (lf 99517145063557) (lf 181425459019852) (lf 7315693645) (lf 123157516910646)) (node (lf 12685025453) (lf 5839167571) (lf 9224480056518695862450) (lf 12685025453))))) (node (node (node (node (lf 155653) (lf 12684992653) (lf 14430150867) (lf 8389566565)) (node (lf 9731940485) (lf 1499191) (lf 15101305051) (lf 9445881521099197104318)) (node (lf 14429642899) (lf 11953868503918762827780) (lf 4280113054993776934948) (lf 3342663)) (node (lf 125906229436549) (lf 1679437) (lf 68726792429645) (lf 1638472))) (node (node (lf 11074084997) (lf 16040468655) (lf 1098999269653364932) (lf 16577781943)) (node (lf 114910844690577) (lf 1531963) (lf 69825498701915) (lf 3178761)) (node (lf 1270064576834265106) (lf 47834058006599) (lf 61029808136231) (lf 3309923)) (node (lf 96218610196615) (lf 15906611405) (lf 69826438291503) (lf 125358687682646))) (node (node (lf 9597689991) (lf 97318457409704) (lf 1108007568553951382) (lf 68727732019293)) (node (lf 12013756563) (lf 68723570810925) (lf 140202833862875) (lf 3260709)) (node (lf 4228128791) (lf 127007083520135) (lf 57731273498665) (lf 100065222246416)) (node (lf 468396903785332744) (lf 14966972615) (lf 59380607877168) (lf 468396903785332744))) (node (node (lf 9740061023700435124228) (lf 837769598330101906) (lf 16846151899) (lf 9445872513900345000124)) (node (lf 12147925125) (lf 69823216672815) (lf 1013431976714698912) (lf 3195197)) (node (lf 55528357437477) (lf 468418346611146760) (lf 7047028777) (lf 109963242962996)) (node (lf 1532079) (lf 6510223377) (lf 2007219) (lf 1532079)))) (node (node (node (lf 1204357) (lf 4228259887) (lf 14430134419) (lf 7852564533)) (node (lf 918828891648401540) (lf 34088551858214) (lf 123709890928845) (lf 17249059068)) (node (lf 118209782145171) (lf 125907840344261) (lf 130307497435301) (lf 3260747)) (node (lf 30239724216359) (lf 6241755205) (lf 139104127590573) (lf 1867876))) (node (node (lf 11074183301) (lf 12819226767) (lf 9003002017000365523092) (lf 8389615707)) (node (lf 7674638256168252850312) (lf 8254890043) (lf 6510338135) (lf 3244303)) (node (lf 12684894357) (lf 47833655336967) (lf 495453140528185382) (lf 3342701)) (node (lf 127004935774343) (lf 5436465223) (lf 131407143362735) (lf 126458870415456))) (node (node (lf 10134610055) (lf 3959857203) (lf 1794139) (lf 563017031416119356)) (node (lf 46732801122309) (lf 139100906021045) (lf 140202699612375) (lf 3227943)) (node (lf 6375858199) (lf 127008023044231) (lf 7047274569) (lf 138548129792016)) (node (lf 128104447402121) (lf 16040714383) (lf 958515) (lf 128104447402121))) (node (node (lf 110510650499207) (lf 33538661720085) (lf 53332555817045) (lf 2089087)) (node (lf 14295408773) (lf 140200551866551) (lf 1153045214430625952) (lf 3244351)) (node (lf 29140078338053) (lf 8560226109437932765320) (lf 128108474212521) (lf 126455917625396)) (node (lf 4094042157) (lf 123709085573265) (lf 2023603) (lf 4094042157)))) (node (node (node (lf 1409359877) (lf 3154436111) (lf 51132995624981) (lf 16980549813)) (node (lf 26939175854089) (lf 100617327796375) (lf 15101305037) (lf 3187075)) (node (lf 10805764233) (lf 125907571875973) (lf 9003056068993060733092) (lf 3342673)) (node (lf 56628540153895) (lf 6241755149) (lf 138554371571884) (lf 123158724870216))) (node (node (lf 1105927) (lf 26941189333009) (lf 47834326425623) (lf 8255135803)) (node (lf 3422724115) (lf 8254873627) (lf 69825364451415) (lf 3277077)) (node (lf 990895282853200020) (lf 12027664488512367419398) (lf 8781695141208057757862) (lf 3309935)) (node (lf 819750800968704134) (lf 5302181903) (lf 139654017433774) (lf 138553766936676))) (node (node (lf 13355901063) (lf 3959840787) (lf 6376087635) (lf 563013732344234044)) (node (lf 12147925139) (lf 16980091061) (lf 1843297) (lf 3195179)) (node (lf 6509830161) (lf 1646665) (lf 7047258185) (lf 109962437656616)) (node (lf 1044931881915957384) (lf 5436465225) (lf 811091) (lf 1044931881915957384))) (node (node (lf 110510650499205) (lf 522446697188851732) (lf 68725987057749) (lf 69827176546366)) (node (lf 3691175955) (lf 1613893) (lf 15504023779) (lf 3178821)) (node (lf 10773348927599370608644) (lf 647245) (lf 128108407095464) (lf 109963377180726)) (node (lf 7315365933) (lf 1008921229322191048) (lf 1859795) (lf 7315365933)))) (node (node (node (lf 4630683653) (lf 4058562945784431820814) (lf 522464291522641940) (lf 17114783975)) (node (lf 44532435656713) (lf 1107989974220161174) (lf 16980353237) (lf 3260675)) (node (lf 10067542152) (lf 954875284611965060) (lf 61029942616135) (lf 3318163)) (node (lf 10846928735012546469894) (lf 14027432077) (lf 7449927727) (lf 139651399532616))) (node (node (lf 4764852231) (lf 3288703017) (lf 51682885550102) (lf 16980598971)) (node (lf 10403094675) (lf 12819325083) (lf 6376054863) (lf 3244321)) (node (lf 2214813719) (lf 127007486189767) (lf 1908841) (lf 3219847)) (node (lf 26940786663461) (lf 14027448519) (lf 60480388137040) (lf 139654889193596))) (node (node (lf 40134925950983) (lf 12148170899) (lf 14967087323) (lf 141304224653501)) (node (lf 117110136283283) (lf 4228341815) (lf 53332622934048) (lf 3326251)) (node (lf 15100813457) (lf 44535120437257) (lf 57731139051561) (lf 126455112319016)) (node (lf 483375) (lf 6510223437) (lf 2023669) (lf 483375))) (node (node (lf 13490069641) (lf 1098981675319574676) (lf 12839492374438441861196) (lf 140203773386943)) (node (lf 5838659591) (lf 46734143692805) (lf 59930430971973) (lf 3342661)) (node (lf 125906229469349) (lf 1695949) (lf 7315693613) (lf 125356540198966)) (node (lf 15906250925) (lf 6107603027) (lf 1024117) (lf 15906250925))))) (node (node (node (node (lf 155655) (lf 15906349229) (lf 14698586323) (lf 8389566549)) (node (lf 11611021453) (lf 34638307680279) (lf 139103053766869) (lf 9445881518900173848766)) (node (lf 12282159239) (lf 11953940561512800755716) (lf 4280131071041755185188) (lf 3162443)) (node (lf 810742502202318980) (lf 5436448837) (lf 68726792429613) (lf 1736788))) (node (node (lf 13221568645) (lf 12819226791) (lf 990909030104334484) (lf 16577650871)) (node (lf 6493974569610265067656) (lf 4228358203) (lf 6510338139) (lf 3211529)) (node (lf 14698111123) (lf 56630151028807) (lf 495453140528414790) (lf 3342691)) (node (lf 127005338443943) (lf 15906480269) (lf 13503584176538181550126) (lf 126458199326806))) (node (node (lf 10134560903) (lf 97318457409680) (lf 1108003719927611542) (lf 68727731888189)) (node (lf 7748434236364146507923) (lf 1423171021246464044) (lf 123710025162959) (lf 3309861)) (node (lf 6375612439) (lf 127008023109831) (lf 860263) (lf 1179664)) (node (lf 468400752277372936) (lf 16040714439) (lf 1007733) (lf 468400752277372936))) (node (node (lf 9740205138888510980100) (lf 1482805) (lf 14967070875) (lf 9445872513899808129212)) (node (lf 14295408773) (lf 8523341879) (lf 1153045214564941984) (lf 3244349)) (node (lf 29139809902597) (lf 110514274869385) (lf 128108608659657) (lf 116560312827956)) (node (lf 12483674284) (lf 101553310987325458780586000) (lf 2056439) (lf 12483674284)))) (node (node (node (lf 1204359) (lf 3288719375) (lf 14698569875) (lf 7852433461)) (node (lf 3154255887) (lf 34088551858198) (lf 139103322218709) (lf 17249059040)) (node (lf 118209782145159) (lf 112713432342661) (lf 9003074085041039229124) (lf 3293515)) (node (lf 25841275035655) (lf 7315497029) (lf 130307497500845) (lf 1884262))) (node (node (lf 13221666949) (lf 16040583343) (lf 1098999269653250196) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 4228341811) (lf 69825498701903) (lf 3326223)) (node (lf 14832378005) (lf 56629748359175) (lf 131407277777095) (lf 3211631)) (node (lf 127005875364007) (lf 6376005711) (lf 140203773255855) (lf 138553498501216))) (node (node (lf 11208351879) (lf 3557187603) (lf 6376104027) (lf 563017031415988284)) (node (lf 1243022085866012676) (lf 16980091067) (lf 140202699579599) (lf 3309863)) (node (lf 279240770828025870) (lf 963883583378350214) (lf 7047274537) (lf 98967321215016)) (node (lf 792726454291169416) (lf 8781650092566125265038) (lf 1007715) (lf 792726454291169416))) (node (node (lf 11342520455) (lf 270245118056103956) (lf 68725987057755) (lf 69827243663455)) (node (lf 14295670933) (lf 140200551833775) (lf 1859683) (lf 3277119)) (node (lf 55528894341157) (lf 1044945627757707400) (lf 128108541542600) (lf 138550545711156)) (node (lf 7315267629) (lf 123709085556937) (lf 2056419) (lf 7315267629)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 51132995510293) (lf 16443547861)) (node (lf 44531361898505) (lf 105015642742935) (lf 16980386013) (lf 3195139)) (node (lf 87970997764232) (lf 125908377247941) (lf 9003074083391570215076) (lf 3178845)) (node (lf 56627600613383) (lf 14027432133) (lf 1957999) (lf 125357748158536))) (node (node (lf 1543577607) (lf 3288719401) (lf 51682885648454) (lf 13946306041455445753914)) (node (lf 3422740499) (lf 4501284810151336230938) (lf 6376087639) (lf 3293461)) (node (lf 990895282853200012) (lf 12027736546106405347334) (lf 9076843046387410583718) (lf 3342703)) (node (lf 1035923583082487942) (lf 7449862223) (lf 7449976913) (lf 139653278580836))) (node (node (lf 13356032135) (lf 11289668611578937106450) (lf 8255168603) (lf 141304224768189)) (node (lf 14295408787) (lf 16980091053) (lf 53332690051105) (lf 3244331)) (node (lf 158336117121040) (lf 44535120453701) (lf 7047258153) (lf 117659019165736)) (node (lf 1044931881915941000) (lf 6510223439) (lf 811059) (lf 1044931881915941000))) (node (node (lf 11342520453) (lf 522450545680875540) (lf 68725987057741) (lf 69827176415294)) (node (lf 5838659603) (lf 46734412161093) (lf 1876069) (lf 3227973)) (node (lf 99517413531813) (lf 745549) (lf 1941613) (lf 116560447045686)) (node (lf 3984766962290204639244) (lf 1008921229322190992) (lf 1859763) (lf 3984766962290204639244)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 522468140014665748) (lf 17114783959)) (node (lf 44533509529617) (lf 1107986125593821334) (lf 16980353229) (lf 3293443)) (node (lf 10738647176) (lf 1026932878649892996) (lf 57731273252903) (lf 3162467)) (node (lf 10847144907794660253702) (lf 14832738501) (lf 8523735119) (lf 117661971955796))) (node (node (lf 2617434119) (lf 3288702993) (lf 122609976631447) (lf 17114816731)) (node (lf 12013707411) (lf 12550824091) (lf 8523604055) (lf 3326241)) (node (lf 4228128795) (lf 113812943986823) (lf 7047274597) (lf 3277179)) (node (lf 22542605918217) (lf 14966989007) (lf 60480388137008) (lf 22542605918217))) (node (node (lf 40133315338245) (lf 12550856883) (lf 16846135515) (lf 141304224522429)) (node (lf 1220741) (lf 69823216705591) (lf 53332622835744) (lf 3309875)) (node (lf 15100813457) (lf 468418346611163204) (lf 860233) (lf 138549740404776)) (node (lf 163831125229612) (lf 6510223433) (lf 2056437) (lf 163831125229612))) (node (node (lf 13490266249) (lf 1098977826827436180) (lf 12839492372788973043788) (lf 9445881521099734106334)) (node (lf 5838921751) (lf 55530236715013) (lf 59930162274341) (lf 3211591)) (node (lf 125905424130181) (lf 1794253) (lf 8389501005) (lf 126456051843126)) (node (lf 12684992677) (lf 5704933395) (lf 958565) (lf 12684992677))))) (node (node (node (node (lf 141838207991812) (lf 15906218125) (lf 14295916691) (lf 8389566517)) (node (lf 13758505101) (lf 30239992635415) (lf 14832853205) (lf 9408965512754617893054)) (node (lf 14429642887) (lf 11953940565911115702276) (lf 130307766132933) (lf 3195211)) (node (lf 1026915284316102788) (lf 6241787981) (lf 13429788191944442740780) (lf 1753174))) (node (node (lf 11074117765) (lf 11745419407) (lf 1098999269653364884) (lf 2056315)) (node (lf 7674566190327676371080) (lf 4094124083) (lf 53332690001999) (lf 3326217)) (node (lf 119859250946194) (lf 43435608825863) (lf 495453140528414758) (lf 3178861)) (node (lf 100616656707719) (lf 8707854109071898083468) (lf 140203773452495) (lf 139652339056726))) (node (node (lf 11208302727) (lf 1466419) (lf 1108007568553853078) (lf 68726792364093)) (node (lf 1220629) (lf 1423205656064114732) (lf 140202833862871) (lf 3326245)) (node (lf 4228128783) (lf 118211393151111) (lf 7047274569) (lf 109960827043856)) (node (lf 468400752277356552) (lf 13893165199) (lf 958563) (lf 468400752277356552))) (node (node (lf 9731907719) (lf 33538661834773) (lf 9224371956933029675162) (lf 9335178535360133824700)) (node (lf 14295670933) (lf 8523341871) (lf 9445746397716005126304) (lf 3277117)) (node (lf 55528894308389) (lf 1044949476249747652) (lf 128108608659625) (lf 123157382692916)) (node (lf 1417261) (lf 123709085573321) (lf 2023651) (lf 1417261)))) (node (node (node (lf 9798992004) (lf 7449485359) (lf 1744981) (lf 16980549861)) (node (lf 9961593105863934074886) (lf 30239925518358) (lf 15101305045) (lf 17249042656)) (node (lf 963870385950048390) (lf 125908377215173) (lf 9003074085041039229092) (lf 3342667)) (node (lf 56628003282983) (lf 5167947789) (lf 139104127393965) (lf 2064508))) (node (node (lf 13221798021) (lf 16040452239) (lf 1761367) (lf 8523833435)) (node (lf 1543675923) (lf 4228341787) (lf 6510338127) (lf 3178773)) (node (lf 846764701211852940) (lf 56630687948871) (lf 9076870068535266394310) (lf 3244399)) (node (lf 127005338427527) (lf 6375989319) (lf 139654017630414) (lf 139653010145376))) (node (node (lf 13355835527) (lf 3959873587) (lf 8255152219) (lf 563017030879117372)) (node (lf 1243039678052057092) (lf 12685058221) (lf 1008928926708973774) (lf 3326247)) (node (lf 423372451980984334) (lf 1035941177416278150) (lf 57731273269289) (lf 100066832859176)) (node (lf 1044931881915957412) (lf 1712209) (lf 1007699) (lf 1044931881915957412))) (node (node (lf 13490004103) (lf 522450545680990244) (lf 68725718605909) (lf 69827243532351)) (node (lf 117110136283269) (lf 105015844192430) (lf 6913040483) (lf 3326271)) (node (lf 55528894275589) (lf 1044949476249747592) (lf 128108541542568) (lf 139650057355316)) (node (lf 4094009381) (lf 114912724066449) (lf 2056403) (lf 4094009381)))) (node (node (node (lf 4630585349) (lf 4228243471) (lf 522468140014780484) (lf 16443547829)) (node (lf 44533509398543) (lf 855784546461073558) (lf 139103053717709) (lf 3227907)) (node (lf 87970997764232) (lf 117111747289221) (lf 9003074085041038983332) (lf 3277149)) (node (lf 56628540203047) (lf 14832771277) (lf 8523735143) (lf 126457259802696))) (node (node (lf 2617319431) (lf 3288719377) (lf 51682885648406) (lf 17114833147)) (node (lf 3025491222364862709779) (lf 12819341499) (lf 8523604059) (lf 3244315)) (node (lf 990895282450497676) (lf 12027736550504854511622) (lf 9076870068535266164902) (lf 3252619)) (node (lf 1035927981531652230) (lf 7449731087) (lf 7449976881) (lf 138553901154406))) (node (node (lf 7305658333200028598407) (lf 12282405043) (lf 8255135771) (lf 141304224719037)) (node (lf 12147925139) (lf 1135011022429913260) (lf 53332555735073) (lf 3260715)) (node (lf 1319057) (lf 40136939708425) (lf 7047258185) (lf 123156577386536)) (node (lf 385069) (lf 53331750395977) (lf 679987) (lf 385069))) (node (node (lf 13490004101) (lf 846776247694688404) (lf 68725718556749) (lf 69826371108926)) (node (lf 47832446984211) (lf 55530505183301) (lf 59930162520133) (lf 3260741)) (node (lf 125905692598437) (lf 745551) (lf 8389501029) (lf 117659958689846)) (node (lf 11879686309) (lf 1728595) (lf 1728691) (lf 11879686309)))) (node (node (node (lf 9463472261) (lf 12819243183) (lf 121510330785941) (lf 17114783927)) (node (lf 2951695233922430500872) (lf 1107989974220062870) (lf 1826911) (lf 3326211)) (node (lf 10738630792) (lf 1026937276964839556) (lf 61029808365639) (lf 3195235)) (node (lf 10847144912193109417990) (lf 15906480325) (lf 8523735087) (lf 126458065109076))) (node (node (lf 4764917767) (lf 3288670225) (lf 1108007568553951430) (lf 17114816699)) (node (lf 10403111059) (lf 1548349) (lf 8523604047) (lf 3178789)) (node (lf 6375612443) (lf 127008023060679) (lf 7047274597) (lf 3309947)) (node (lf 26940786663433) (lf 16040730831) (lf 495455339618631728) (lf 26940786663433))) (node (node (lf 40134925950981) (lf 12282388627) (lf 14832853147) (lf 9445872513900345131228)) (node (lf 1482901) (lf 8523341883) (lf 53332488618016) (lf 3326259)) (node (lf 1351717) (lf 468414498119122952) (lf 860201) (lf 100067638165556)) (node (lf 1433773) (lf 53331750363153) (lf 2007267) (lf 1433773))) (node (node (lf 7379454313395251101828) (lf 9002857884217955877012) (lf 123709890978005) (lf 9445881521099734106302)) (node (lf 47832446984199) (lf 55531042086981) (lf 4280131071041755430980) (lf 3227975)) (node (lf 125906229502117) (lf 1794255) (lf 8389500973) (lf 138550679928886)) (node (lf 11611185293) (lf 6107619411) (lf 958549) (lf 11611185293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d23dec3290869 0xa7a3dfc32f094e 0x133a14bc2970bd6 0x17dc23082a1087a) (w 0x9dc2f18280853f 0xa0612b829a84ef 0x10f6074817904ed 0xb94267c6290ce9)) (q (w 0x1f0e1fc84368f83 0x1f160fe81ff025d 0x1f1e32485cf082d 0x19923e4c5cf0ce9) (w 0x10fa332c6690bba 0xa3a334c61d099a 0x10ea3e5c5290baa 0x12c43e047cd8652))) (q (q (w 0x19fc11482a08f9f 0xb3416a81e505da 0x177c28b47d18cca 0x62c14545118a22) (w 0x1b540b881dd05c6 0x1a5c34986990d7e 0x14c228bc0070d22 0x19f23e9c5eb0bea)) (q (w 0x49a3eac5e90bde 0x1f5e09881390572 0x19d43ecc5d10519 0x1f762eb84368fb7) (w 0x109621685e10849 0x184432f85ef084d 0x1f7e124828c885b 0x18dc32f47e181fa)))) (q (q (q (w 0xfe420c47e38c22 0x1f9e30e84428fcb 0x10e23f4c6290c99 0x111a3f5c3f901fa) (w 0xce4220c4410bd2 0x179432f4447898a 0x1fbe27785248fdb 0x1c1a3f8c0e7084d)) (q (w 0x18dc33147f38e76 0x18dc16886628feb 0x15142e047f78d12 0x15e1a080568ff3) (w 0x1e2a3fdc5d30a05 0x1ff63a887830ad6 0x14d23ffc56b0a19 0xcfc2224801867e))) (q (q (w 0x201631486709007 0x19c2403c24904e5 0x202e21a88098b9e 0x108a20ec5ff0839) (w 0x18a4339480d8612 0x1fc630c87f0901f 0x1fd2408c3410881 0x180440347f58d12)) (q (w 0x85c109828a900f 0x204e1848424842f 0x11a440ac5750ccd 0x9d42e5826c902f) (w 0x9d62cb87f884db 0xde436c871b0e19 0x96c13d481983ba 0xecc1db880a9037))))) (q (q (q (q (w 0x202e1a0800e876f 0x1b6a40ec17504ed 0x111236dc1dd0d42 0x100c213481f8bc2) (w 0x208e30f829a9043 0x140a412c3f90835 0x184c33148278baa 0x3843b2482985a6)) (q (w 0xe541b7476581be 0x7dc0f2482b86da 0x126406c8424905b 0x188c29b40d98612) (w 0xb4c13d482f8352 0x20ce17581e49063 0x1e2241ac4ef0a05 0x15d4332483782b2))) (q (q (w 0x20962ff88249073 0x45a408c4c11021 0x18bc33a483b82b2 0x17a42fb829c907b) (w 0x210631c8466907f 0x106a421c61f0539 0x1b640ee48458bae 0x211e2cb86768db3)) (q (w 0x1f463e885e30cbd 0x496206812508cd 0x212627785970a49 0xa72425c7c9086d) (w 0x184c418484d8c4a 0x1264409483184ae 0x214603d8116909f 0x144a429c0dd023d)))) (q (q (q (w 0x1fcc3964855861e 0x18dc33e47f386f2 0x216639b869690af 0x164a42dc0070daa) (w 0x217628685130402 0xb2e16582d103c9 0xde400388590e11 0x217e124826e90b3)) (q (w 0x1402430c7370e11 0x12a421a48638b9a 0x219e2c4850c90cb 0xa2a434c5890a1d) (w 0xb540f2486b8492 0x1a8434f486d859a 0x1a862e984fe8d3f 0x35c40d486f882e))) (q (q (w 0x21c60b381c09037 0x9740f248738aaa 0x21de1fc843490eb 0x17e243cc6290c91) (w 0xb9433a487b8c72 0x59c2ad850290fb 0x1e2c17c878290ff 0x220e1ee84de9103)) (q (w 0x1372442c63f03c9 0xbe420b488787c6 0x1a6434b80069113 0x1d8c17c87688d2f) (w 0x1dec17c87728d33 0x22361c686489117 0x792447c25704f1 0x15841b04891834a)))))) (q (q (q (q (q (w 0x216c0ee489387ba 0x22560bf888e90b7 0x77244bc3dd06b9 0x175414546d58daa) (w 0x10642e786489133 0x22762e684fe9137 0x792384c70906f1 0x193244fc2cf0592)) (q (w 0xd72450c4170b9e 0x229617c88a38aa6 0x9ca2c6c58d0a1d 0x9ea453c60d108a) (w 0x30c13148a983fa 0xf741f187468187 0x22ae041813884c7 0x106a456c58b0a1d))) (q (q (w 0x174433a48af85e6 0x22ce23884169163 0x1a463498691000d 0x10ea349c4a910ed) (w 0x18dc33f487781e2 0x22de124828e916b 0x192245cc3190a25 0x110a45dc6030aee)) (q (w 0x2a245ec0f1093e 0x174432648bf810a 0x230e0d487509183 0x21c1f948c58ee2) (w 0x231e0ab80a50156 0x109a464c071014d 0x100c22148cb8936 0x15fc161864a919b)))) (q (q (q (w 0x234604188c8919f 0x47a15cc2b905ad 0xbcc21248d380fa 0x235e1dd84e291ab) (w 0x140246cc4030851 0x237613988db8baa 0x1492113c2270121 0x238621c88df8ba6)) (q (w 0x19842f881f704f1 0x165c33848e383f6 0x77c0f082f091cb 0x23a62d481e491cf) (w 0x10fa475c4c5087d 0x1112476c4090982 0x23be312810b0816 0x149a478c6090835))) (q (q (w 0x15414e48f389de 0x57c13b48f580a6 0x23e61e285b291ef 0x14c247dc5d30a51) (w 0x8c13e48fd89e6 0x1f0247fc0e3023e 0x17342924901897a 0x12441f684ea9207)) (q (w 0x241e03b8852920b 0x14e2484c5770c95 0x1412485c5950642 0x8408c490d8aee) (w 0x11a4212490f823a 0x244e06f82769223 0x14a248ac3e106c5 0x149248bc4ef0652))))) (q (q (q (q (w 0x17ec3f449198b2a 0x246e47d84388fd3 0x14a248ec5950ce1 0x31c47b491f8642) (w 0xa5402881b29243 0xca421c41b3844a 0x20b610f882c852b 0x10a2491c0490a69)) (q (w 0x165c402492581ce 0x24a629c8570924f 0x9e2495c4bd0f85 0x14d2496c5df0bea) (w 0x17d413e492f8c36 0x100c49249318bbe 0x1a7c00349258c32 0x24ce26384408d3f))) (q (q (w 0x170a49ac06106c5 0x6c414e493787c2 0xbc615b82f09273 0x9f2419c2ed1065) (w 0xa620c1c6170306 0xbb433f893b8452 0xa7249ec61f0c6e 0x24fe12b8281044a)) (q (w 0xbc24a0c3210869 0xdba178c281127e 0x22a413e49438686 0x251626387e69153) (w 0x251e0058009021d 0x6244a4c2d9052d 0x16f24a6c6771297 0xafc47b494f8b2e)))) (q (q (q (w 0x2546194878c91ef 0x14a24a9c8330501 0x189c333495589de 0xbc413d49578aea) (w 0x187c4a942f184ae 0x95c49e82ca92a7 0x25662468426927b 0x1d124adc0250851)) (q (w 0xb64340495d847e 0x257e2e88627051a 0xc141bc88610de9 0x25862bb857d10c3) (w 0x1a0e34185e50d09 0x1a163cc82f90f65 0x9e01381ff030d 0x30a026c04d044d))) (q (q (w 0x184c3fb40c3857a 0xaf63078868844f 0x22b23fbc61510a9 0x55c46848558c1e) (w 0x22b630a88b890d3 0x21fa45cc541122d 0xb44471487f8c16 0xa7e2f4829e85a3)) (q (w 0x1f421dbc4b9076d 0x1a7400347d18c6e 0x1a5634a80068d3b 0x772003c69b000d) (w 0x1b4c0ee469b8da2 0x77636b81dc8da3 0x952369c6dd04a9 0x1c141bc42558dbe))))))) (q (q (q (q (q (q (w 0x1b7638383788daf 0xde236fc70b06f1 0x1c3c1bc47058e1a 0x1c1e39084f086f3) (w 0x13c2385c72509e1 0x1c8c278470d8e3e 0x13c638e84f08e1f 0x18d238ec73d0c69)) (q (w 0x1cfc31a471f8e82 0x1a6e39c869a8c6b 0x13c236bc7390dad 0x1cec37144f18e72) (w 0x1a5639d86948dc7 0x1b72368c73b0da1 0x1cec38646dd8e76 0x1ac639b86b08e1b))) (q (q (w 0x1b2a360c7370d81 0x1cdc37a46cb8e6e 0x1bfe39b86fe8deb 0x1b0a383c7370e0d) (w 0x1cc437b46c38e62 0x1e39880068def 0x1b7a0eec73103b9 0x1c6c35a46df8e62)) (q (w 0x1be638d86f88d6b 0x1a72380c71b0e01 0x1c6c382469d8e36 0x1bbe37886ee8e0b) (w 0x1b1a356c6f10d59 0x1bc435c46c78de2 0x1b3e37886ce8d73 0x1ba2353c6f10d4d)))) (q (q (q (w 0x1bc435e46e98de2 0x95637882548d7b 0x1f42168c61305a1 0x175413946f18c3e) (w 0x1c860b388dc8e37 0x1c8e0828101001d 0x1c9632985750a29 0x9ba398c1670a09)) (q (w 0x3a39bc167104e 0x109420387398622 0x1cee308848d084e 0x1cf6126824b10b5) (w 0x242239bc60b0e6d 0x3f4146473f8c0e 0x1f4630189088e83 0x6a4413c6230a69))) (q (q (w 0x165c4a688f291a3 0x238e102866291bb 0xe7c2f789098b22 0x10b43088427084a) (w 0x87c122442d891a 0x245e17287e0848b 0x208a4a6c24904e1 0x39400749639066)) (q (w 0x1daa4b3c0d512cb 0xbba3b5c7630652 0x18dc42b8681045a 0x1004195869692d3) (w 0x1c124b5c4370876 0x1dea4b6c4bb096a 0x15743ca496f8aa2 0x242432f49718aa2))))) (q (q (q (q (w 0x25ce203800e9213 0x1da62fe86010ed1 0x24da4bac0fd0f85 0x182c13749378aba) (w 0xbcc215497782ce 0x1cfc2e8897692f3 0x87c11580a48e7f 0x25ee37983028457)) (q (w 0x25f613b80270271 0x180c28085cd0c91 0xff41fd885892ff 0x260e1ee83629303) (w 0x140a4c2c3db09bd 0x174c13b898782be 0x182420e8417018e 0x262e42282709313))) (q (q (w 0x26360c7819510b5 0x136a4c7c6370d01 0x64c29349918962 0x20f24c9c4ef0b2e) (w 0xf6c1bc49958946 0x17bc222499787aa 0x266e0c988f29333 0x205e26f88170b85)) (q (w 0x16924cec4a509b5 0x1ca42c3499f8e66 0x94414647298e0a 0x268e235899c9343) (w 0x7024d2c46b082d 0x18744c749a7833e 0x26ae23488389353 0x26121d1c3a30b21)))) (q (q (q (w 0x64c294498588e2 0xb942588676935b 0x26c619e8368935f 0x20324d9c3390cd1) (w 0x255c33849b5892e 0x26de2e8828a92af 0xa3a4dcc0f10885 0x15d42dd49bb8322)) (q (w 0xb7e16f8674937b 0x14124dfc6310962 0x49c09a49c18bfa 0x27162bb84fe9387) (w 0xb124e3c6290fa1 0xaac4e4c69b0dc2 0x273625784dc9397 0x272e32989cb0c91))) (q (q (w 0x273e1d080290639 0x1a1a4e8c24f0bb1 0x63c29349d38c3a 0x83c33949d58b36) (w 0x83c33b49d78416 0x26dc4eb49d98416 0x14124dbc20b0412 0xcfc21f49db8036)) (q (w 0x1a7c37d49dd8c42 0x1762181c01b0606 0x82c14549df854e 0x278e27785d893c3) (w 0x21ba4f2c1eb0ca5 0x19224f3c58305fe 0x82447949e9913a 0x13bc28049eb841e)))))) (q (q (q (q (q (w 0xa2a4f7c5fd13db 0x13bc27f49f185b2 0x27d6091814e93e7 0x14124edc16913b5) (w 0x198a4fbc38b0722 0x19d24fcc27f0be2 0xe4427f49fb8c62 0x27e630989f893fb)) (q (w 0x14124ffc33f0a5d 0x22743254a018b0a 0x280e017800e913b 0x70a4fac20d13e9) (w 0x7b44f24a058032 0x281e347868093cb 0x19d2504c4031005 0x127c2204a0b85b2))) (q (q (w 0x283e0af8504941b 0x283607883211419 0x1122508c6310ce5 0x136a509c6870366) (w 0x18ac3264a1588e6 0x28662f68686942f 0x18941a0810d0889 0x28760c481c29437)) (q (w 0x14e250fc3fb082d 0xec42944a21868a 0x64c27785431336 0x288e0f685009337) (w 0x11024eec40313b9 0xcfc1b74a258642 0x10a41ce831c944f 0x28a600580db084e)))) (q (q (q (w 0x136a48fc91f0891 0xfec4d24a2b8c8e 0x28b62ca8676934b 0x1122517c5f104f9) (w 0x28ce0788a318642 0x22864c482bf1141 0x1824239857710dd 0x28de19c8380946b)) (q (w 0x192206dc0db001d 0x941b34a398c56 0x8b42d84a3b86de 0x26a64d48857147b) (w 0xa4251fc04506d1 0xda2520c44101e2 0x1ce039830d07de 0xc361a0810d0881))) (q (q (w 0x4e2521c40b001d 0x96c13f4a45810e 0xd741d784dc948f 0xf444e64a4987a2) (w 0xcce02083329497 0x180c2c182ff0f8d 0x228630188a08b07 0xd3a526c4cb087d)) (q (w 0x2fc0934a4f878a 0x294e25584da94a3 0x9ea52ac5cf0f79 0x38c08f4a5781be) (w 0x187c45a4a5980ee 0x296e2468424916b 0x24e2450c2f91141 0x180c44e49398c46))))) (q (q (q (q (w 0xbe452ec577113b 0x298617c835e94bf 0x46a491c0471245 0x13fa531c29d008e) (w 0x4242214a658aea 0x29a62a8875894cf 0x1372535c0f1086d 0x20fc2224a6d87ba)) (q (w 0x1bc0074a6f8212 0x29ce1e1834e94e3 0xc942924a758886 0x12ac3e14a778b32) (w 0x29ee194835c94f3 0x29f608c8045023d 0xc1253fc0f10f85 0x61a540c6910de6))) (q (q (w 0x15144a741879152 0x2a0e30c827a929f 0xa5c0c488fb0f79 0x23ee3e682d901e2) (w 0x1372542c3dd09b1 0x18244444a878956 0x22862ab88a09113 0x2a2606e80710229)) (q (w 0x111249dc22d1275 0xedc1dc4a8b8806 0x27121dbc59d0646 0x24ec44249c58c06) (w 0x221641986830d02 0x60a44ac2cf1129 0x4345454a8d81d2 0x13bc29e8500951f)))) (q (q (q (w 0x113422984189523 0x2a4e27985f888a7 0x2a56211802d084d 0x214a54bc4f3069d) (w 0x96c5014a9980ea 0x176254dc27704f6 0x54c4434a9d8492 0x2a862ae835c953f)) (q (w 0x2a8e07583110849 0x14ba552c15b09c5 0xcee30d85a70676 0x2742553c17b04ed) (w 0x131446b4aa98556 0x2aae04487d691af 0x2ab626283e709c5 0x46a557c6210889))) (q (q (w 0x18844014ab180fa 0x2ace285842a9007 0x199a55ac30f0851 0x256255bc6110936) (w 0x7c08b49598c22 0x111255cc0dd0272 0x45255dc4430786 0xe742144abd80f2)) (q (w 0xd143344abf884e 0x2b0e24584249583 0x2b1621f80530885 0x1102563c39f0b21) (w 0x5642724347868e 0x19f451e86809593 0x9243038270947b 0x2ad630a8ab49597)))))))) (q (q (q (q (q (q (q (w 0x100c4dac6111369 0x184407088ca959b 0x46a567c4031197 0x11140248ad181c2) (w 0x6ac4974ad38806 0x2b12497c34309e6 0x138a56ac5e50bde 0xc2c1b44ad787da)) (q (w 0x165c4074ad987da 0x39c187842495b7 0x111c408838095bb 0x131408383469023) (w 0xd0456c8810868f 0x45a56cc06f020e 0x101c55a4adf818e 0x2b8e279851295c3))) (q (q (w 0x119a572c4c11081 0xda2573c4c30c7a 0x8142c94ae980ee 0x2bb62048ac495d7) (w 0x1442577c40b1005 0xef41b44af182be 0x2bce083844100de 0x10fa57ac06f022d)) (q (w 0x11cc20b4af7869e 0x2086073882095f3 0x110a57dc2d90541 0x97c14e4afd8812) (w 0x2c060ac811c95ff 0x472570c0d515c1 0x2c160828b0380de 0x462531c10514c5)))) (q (q (q (w 0x18941504b0782b2 0x2c2e50582969613 0x2c3624686890fc5 0x9f2587c1a90539) (w 0x261c588c0e70c32 0x94016811a930f 0x2c5615b86649627 0x29ba580c1091601)) (q (w 0x2c5e31280470092 0x233258cc37d09a1 0x11a43334b1b8c4a 0x95c30b827c963b) (w 0x2c8603e811c963f 0x290a591c7dd051d 0x188422084430696 0x34406e800e9487))) (q (q (w 0x2c9e3118298964b 0x14ba594c3f90871 0x18841a64b2b8c36 0xde2596c5310a66) (w 0x2822597c391089a 0xb8c40c4a098c42 0x13cc4684b3185ba 0x29de2a38a769667)) (q (w 0x2cd606480cb0d3d 0x2b96240840915c9 0x2cde1f383ed0701 0xa3245ac8331169) (w 0xadc0f24b398fba 0x2cee331865f040a 0x293239ec73d04e1 0x1932526c61d0812))))) (q (q (q (q (w 0x54c26e4b3d8586 0x38c4544b3f87be 0x2d0e08484409683 0x2032599c5671665) (w 0x26ec0b8480d8916 0x1b5434e86c101fe 0x7c43294b458db2 0x8bc1e585b0968f)) (q (w 0xb0c5a3826e9693 0x77c0f182d6968f 0xa3c02084389697 0xeac19a4b4d81fe) (w 0x2d460fc81cc969f 0x254a5a9c2f30a21 0x131c5a14b559152 0x23f60d688fc96af))) (q (q (w 0x10da3f2c5ff0fc9 0x3f414748099012 0x1f6e17287da96b3 0xc6a4ffc4f313fd) (w 0x123c3f84b5b873e 0x11cc5424b5d8806 0x2d861aa84d896bf 0x2d8e29883c50699)) (q (w 0x2d96082806d0229 0x294a5b1cb6311a1 0xafc41c4a5388d2 0xe9410385909073) (w 0xc1437b86e696cf 0x126c3314b69858e 0x2db62f7842a96d7 0x13aa46ac0c711a9)))) (q (q (q (w 0xe1c23e4b6f877a 0x23f631188fc96e3 0x26aa4aac53f12a9 0x40c57749ab857e) (w 0x2dce30a89ce95df 0x2af25bac05906c5 0x18542134abd82ae 0x18644104b77891e)) (q (w 0x2de629f88f29043 0x2a3a44ac6171129 0x15244c94a8f8c4a 0x14f629e88489327) (w 0x27ba398c60b0e61 0x186451448498a7e 0x160e23b858293df 0x262a514c62514dd))) (q (q (w 0x1824437498b8c1a 0x279e30289e690df 0x27124d4c61d1351 0x182c39049c58aa2) (w 0x284e30e8a128e43 0x22121dbc4b9076d 0x186c50348858c3e 0x14cc2f38536940f)) (q (w 0x14de20389ee8a67 0x279a4a6c6011299 0xf4c1db49e788ee 0x27be0b38806876f) (w 0x29be235847106f1 0x13bc0b3860b0a05 0x27e42f78ab296f7 0xb4c24d86630cca)))))) (q (q (q (q (q (w 0x2b1c2154ab381da 0x27e433285ef0402 0x126c07682d31052 0x14fc5bd4ac78c22) (w 0x22244d5873096fb 0x4e24d5c5570e6e 0x27ac0e04b6796ce 0x2dfe38585d893d7)) (q (w 0xca407b82850d3e 0x10d421b84cf0656 0x181417c82fb1703 0xfe4302841707f2) (w 0x2e160b782729707 0xa3a5c3c68910ad 0xa9c1454b898326 0x22642934b8b854a))) (q (q (w 0x83e107820b1133 0x13bc5c6c3290a49 0xd741fb8978971f 0x187c2fc4b91886a) (w 0x171c38d4b938c6e 0x1b40d381d08b8f 0xbdc2bc84fe8e37 0x36a17bc5d30b92)) (q (w 0x102422440db81de 0x11bc20b45c98c3a 0x1a7c5408b9586f2 0x2e66128828e972f) (w 0x223420b4b9b81ee 0x8542d2488d88ee 0x1a4435780cc973b 0x2e860f48172973f)))) (q (q (q (w 0x2e8e08180d30231 0x39c30c81871621 0x12c425587a6830f 0x2e9e2d48532974b) (w 0x12f4425c2e51095 0x218c3e84ba981fa 0x186c47485388fa3 0x2dbe5b784e490c7)) (q (w 0x2eae07b80ff173d 0x2eb610482150b81 0x16ec2e081ed0e51 0x14402a8440975f) (w 0x11402484409763 0xe342bd88189767 0x23b25dac5030a02 0x19c25dbc621067e))) (q (q (w 0x19ca5dcc62f0966 0x1c0c19a4bbb8fb2 0xfc41f58380977b 0x24242c5865e977f) (w 0x13741c384da9783 0x1d0e03c87429787 0x2f1634e86cd0339 0x2dc45e3c6df0e2d)) (q (w 0x2f2622d84d096e3 0x14a24ffc56513fd 0x23c0a74bcb865a 0x2f3e59a8378979b) (w 0x1b125e8c6910d45 0x27d25e9c1710d3a 0x1a7434b86d90d6e 0x1b54365819a93eb))))) (q (q (q (q (w 0x2f5625c86768337 0x19da5ebc3dd0b81 0x1c762ec871d0952 0x149a5ecc06d0239) (w 0x2f6e0c9828f0baa 0x102c312810b0885 0x2f7e0b3827297bb 0x17d42f585690a61)) (q (w 0x81c102813897c3 0x41c5d9811697c7 0x2ec45d9805697cb 0x42458d4057820e) (w 0x19c41d685ba9637 0x2cd43854be78b3a 0x2e7a5f4c3290656 0x12843844beb815e))) (q (q (w 0x68443a4bed894e 0x1a1a43ac29712c6 0xbd442c4bef9066 0x2c3e3118b0e97e3) (w 0x10625f9c1890a61 0x12a42674bf588e6 0x2fe6024834c97ef 0x2fee29880550a5d)) (q (w 0x2ff638486ff0669 0xa725ffc1931171 0x64c1454c018212 0x18a42548b829807) (w 0x30160c981c49707 0x462601c2491805 0x2e408f4c0781a2 0x54c26f4c09823a)))) (q (q (q (w 0x30362f084489817 0x14aa607c4b109b1 0x15fc40c4a25944a 0x64c17282909823) (w 0x3056072811e9827 0x21da5dec69f1779 0x188c29c82a10642 0x305e20085d890ef)) (q (w 0x45260cc66f0bb1 0x3dc21b4c1b81ba 0x40c06a811a983b 0x308607e843a983f) (w 0x2ee01680bb001d 0x45a611c0d1001d 0x61a612c157164a 0xc84452418784ae))) (q (q (w 0x30a6458828a984f 0x2a52615c1450521 0x30b624686110806 0x1072617c83f0885) (w 0x3d434f4c3184d6 0x7cc2804c3386f2 0x178c14c4c3583de 0x92c126898c986f)) (q (w 0x30ee34f87029873 0x71a61ec2f916f5 0x2f440324c3f82ca 0xcc407f891a97a3) (w 0x310636086d49237 0x310e315846f0c91 0x1f0c20c80f115bd 0x127c6144adf87f2))))))) (q (q (q (q (q (q (w 0x311e36d8734988b 0x90a624c055069d 0x166c40c42438372 0x15dc0b38a909897) (w 0x18a43254c4d8c0e 0x314625484d8989f 0xbcc4884c5387ba 0x13e027834e9223)) (q (w 0x228262ac46d09b1 0x92c13748a188e6 0xbe42378a1e98af 0x316629181c2943f) (w 0x5a60b483010a05 0x25560ca833112a9 0x1a5a62dc2510bb1 0x317e36a8c5d8322))) (q (q (w 0x3186315844d0c91 0x318e31682c10c95 0x2712632c59f0da9 0x16ea633c4ef05f2) (w 0x16ea634c5c103da 0x92c15a4c6b8722 0x31be36886c898db 0x15f432483870b75)) (q (w 0x31ce2bb85ba98e3 0x2232637cc6f0339 0x31d62fd888d87f2 0x47a63bc0250849) (w 0x123c2124c7982b2 0x31f617c873698f7 0x165c47285cd0a4d 0x29e607e8a7898ff)))) (q (q (q (w 0x246a640c0fd1645 0x39408d4c838332 0x21ac0dd826e990b 0xbe42e3887e990f) (w 0x7cc2e145c782ce 0x1fee17c87fa9913 0x1a5a645c60f0a1d 0xec42e04c8d8196)) (q (w 0xe402081c4991f 0xfc5f54c91866a 0xfe43e184351927 0x325e00e81c6992b) (w 0x1c0c6488b4f191d 0x1f0c21a803f0d3e 0x1a244c74c8f87f2 0xbfc4fe84169933))) (q (q (w 0x1bec1828b9493fb 0x1b7c38b847a972b 0xdde1bb847a8dbf 0x285e2ff846f142d) (w 0x1c0c1bc8a1f0669 0x326e17f8416943f 0x32760c98b9b10b1 0x67a156c2ad0da5)) (q (w 0x1b4e0e181c70412 0x120e24184930701 0x70a64fc3af0dad 0x18b43254ca18082) (w 0x7140eb819e9947 0x5ce3698ba102e6 0x1fd2652c6cf0da5 0x1e3c3c8861705a6))))) (q (q (q (q (w 0x1762653c78b0f12 0x2e840e246358c6a 0x27944e54ba18386 0x2a024e5c5c3046a) (w 0x1ee2654c01706ae 0x32ae14e86230c3e 0x1b9e16381dd0dcd 0x148c33b4cad83d6)) (q (w 0x32c629186d2995f 0x12e4314888d06f1 0x32d62ff8cb38966 0xed436485250da5) (w 0x71c10488190da2 0x291c00746d18386 0x45c09c806f004e 0x37c30982d31572))) (q (q (w 0x1e243c1878f02b2 0x3c42378761004f 0xbe427a84690f86 0xa0416c8bd4948f) (w 0x1e341d887710c46 0x32de1fc8435065e 0x1b640b18a230381 0x1734318828905c6)) (q (w 0xec465b867117aa 0x3d434e869f06f2 0x10d401f80f10bfe 0x1f0c1c5830107f2) (w 0x106c20c8a470ec2 0x9a511c5ff07f2 0x9e27a846901e2 0x5645b789050701)))) (q (q (q (w 0x1a643b6876f0d12 0x112c23780270ece 0xbe427a84690f86 0x10641c58c32804f) (w 0xfe420d8301007e 0x89c4a946998bfe 0x3c43c787710f22 0x10644ba87c308d2)) (q (w 0x1dbe1fc8a230bfe 0x22a40d880d3001d 0x95c4a98cab1682 0x1de2523c7ab0f5e) (w 0x1eb43098a4712ea 0x3c434c832f0ede 0x288c01384350f86 0xfe42ff84190836))) (q (q (w 0xcbc61946998ec2 0xb3c4be476f807e 0xeac1d88c72948f 0x9c34c876f17fa) (w 0xfc20c838b1446 0xbe418087c3086a 0x9e2ff83f90836 0x5ca34cc0f51501)) (q (w 0x1b1c367869f01ee 0x2e040b9476f86f2 0x18a443083570652 0x1b1e1bc86cf0d8e) (w 0x5c00e8c5917f9 0x20141d886c705f6 0x37c41846c788de 0x17641438ba09063)))))) (q (q (q (q (q (w 0x1a7c34e870b0d8a 0x113c418877101ee 0xca43b7876107f2 0x1e3c34c832306ae) (w 0x1f0c2ff803f0716 0x1e3234cc3f9086a 0xa7416c8623195e 0x1dbe0c48257052e)) (q (w 0x1e342b28a2d0a65 0x1dbc3b882890326 0x3c43b0878b0f06 0x6241fc84350642) (w 0xbec00b801d0386 0x17fc36387c30d32 0xfe421a803f0716 0x329438546998f86))) (q (q (w 0x2d52363c1c30a42 0x1dc430b80df04ae 0x1dbe3b0878b0f22 0xc8c42c4a2381e2) (w 0x25d45114a2d85f6 0x17fc20c841b0d32 0x9e01387c307f2 0x16ea1f2c23f07c9)) (q (w 0x1dc234cc23b0b0e 0x288e3c788319062 0x2d06197818f1031 0x288a5aac2ab0bb1) (w 0x1d842398b8192ea 0x316600b8c9697ab 0x9a511ca230ec1 0xfe42ff841917aa)))) (q (q (q (w 0x31fc4a58846804f 0x2f560d885349297 0x19944fc8575141d 0xec434c85c093f3) (w 0x28160098a048d33 0x283e0098019038d 0x32c2418c9751061 0x1c140e186cd0512)) (q (w 0x32541d880130032 0x11dc2378805099e 0xfc01388310f1e 0x20c63e183f9086a) (w 0x210c00980191439 0x3c43b88257192a 0x28764ba87910f86 0x2872639c2571085))) (q (q (w 0x20c613280271062 0x325e1d583b10b75 0x2b7e2ff805915bd 0x1b52652c2f506f1) (w 0x6c6494cab8466 0x17fc3e18417086a 0x32be0138c9387f2 0x20c63b0883104ca)) (q (w 0x32c60b081eb04d9 0x1b5216fc63105bd 0xde265bccb113b2 0x19dc33a83b10c5e) (w 0x175461a8ca89973 0x584139826d038e 0x32dc65c82e70daa 0x7b40e342e785be))))) (q (q (q (q (w 0x106c1c582e6996f 0x1a7c34b85ff0832 0x1f0c1fc8435007e 0x32ee3e180f505cf) (w 0x145c51682dd1079 0x201c0b381611502 0x10d401f824901ee 0x106420d838b0f86)) (q (w 0x1b4a65ec3f90bfe 0x82436a86cb11ca 0x70c2e8824b03d6 0x201c139826d038e) (w 0x106c65d8165002e 0xfe421a803f0bfe 0x7cc1634cbb8f86 0x71a65fc5050e6e))) (q (q (w 0x20dc08c4cc18b72 0x1f0c661c0f1018e 0x32f265dc8311976 0x1b4a65ec80702ca) (w 0x26aa662c3570652 0xb744fd49ab85f2 0x9240b08516998f 0x9cc12682e68a2f)) (q (w 0xfe420d81670602 0x59c28b4cc98bfe 0x148c40282c68a2f 0x1a6c36586e10da6) (w 0x92c1048cb10daa 0x9cc13681c3038e 0x10d401f8165002e 0xfe42ff841b0f86)))) (q (q (q (w 0xb0c17186d49997 0xec43824ccd899e 0x17444588671055a 0x2d0436586d2855b) (w 0x1372667c1c30daa 0x334665c83ab0286 0x11c416f823b199d 0x283c20b89a513b2)) (q (w 0x3254009801b0032 0xfe42ff8435007e 0x8ec36d4cd38f86 0x11c433a8cb90c62) (w 0x70c20b89d90512 0x4c00d8019141e 0x1f0c0138cd3192a 0x32ec2ff83f9086a))) (q (q (w 0x1efc3de8860992b 0x18c4152867499a7 0x29bc37482c699ab 0x2da266bccd508e6) (w 0x9c466a8cd70646 0x5940b082e7049a 0x3324238841b086a 0x17fc1fc841908e6)) (q (w 0x93466582e696d3 0xb9e2ff8b6904e6 0x2da62388cd114dd 0x13640a183851971) (w 0x2cd45b4841709b6 0x17fc21a803f05ce 0x702173c7c307f2 0x332614482c703d6))))))))) (q (q (q (q (q (q (q (q (w 0xec42388c531779 0x332460186771972 0x331c28b826f199a 0x32c59a86970dca) (w 0xb9c12480f7197a 0x17fc21a803f192a 0xb9e65d87c307f2 0x8d40e282150b7d)) (q (w 0x17642c3824b0daa 0xd54387844f08de 0x2a043958329145a 0x1a7c34b869d1952) (w 0xfe40b2816702c2 0x191c16345bf8716 0x33145408721186a 0x1a5c34a86e50d92))) (q (q (w 0xfc20c841b0716 0x9b43e183f9086a 0x17fc139824b0baa 0x1b8423782c698a7) (w 0x32c4104869b199e 0x314c00b81c3038e 0x16fc139826d0496 0x17fc20c841b0716)) (q (w 0x1f0c1fc8435007e 0x1bdc19183048b7f 0x11ec38a87170dae 0x1c1438746e18716) (w 0x1c5e19183290def 0x2184379832f09e1 0x19142ec8717060a 0x18d2629c38b0dc2)))) (q (q (q (w 0x18d619187170e0a 0x16fa64ac70f0bb1 0x9e01387c301ea 0xa822dfc15916dd) (w 0x8d436a4b6f8c3e 0xe442c34cb98476 0x11dc23787089977 0x33264198b6e997b)) (q (w 0x1e2211cc2391955 0x5545e64cab892a 0x71c41b8ade9997 0x8245e881c295bf) (w 0x333634b86d50472 0x67a62bc2c118ad 0x278e0ed82ab13c6 0x1d82668cbd10da5))) (q (q (w 0x24f413d4a1d943a 0xdcc1bb493d84ae 0xd8c0308cca86ef 0x11ec0ed82b1070e) (w 0x1c64227871f0566 0x844109814e99af 0x834105814e99b3 0x2f3266dccd90382)) (q (w 0x48a5e6ccdb05d2 0x1840aa8bcd08a2 0x176412582690da6 0xca45f48cbd19ae) (w 0x2cd41fc84350646 0x1aec35b86ab0dd6 0x32c34a86c90d2e 0x5540a74cd7882a))))) (q (q (q (q (w 0x83611c820d0416 0x147c2de83e50b75 0x11ec2c3844f0bb2 0x337601f8377177a) (w 0x23410d81430141 0x834046c1c517a2 0x1b5409185d90a3e 0x1aec35b871f131a)) (q (w 0x27a66fc03f0d2e 0x332a04fc1550282 0x176415982b1047e 0x147c2dd4ce183b6) (w 0x337e66f85c319c2 0xdd41c98391070e 0x1c4c0b0826919ba 0x1a5c35d86ab0e56))) (q (q (w 0xfc38c8377177a 0x33340e04713815e 0x26c2e04cdd931a 0x53c04a85c08137) (w 0x7045e885230136 0x5545e64095838e 0xba404a809b8472 0x1bac1258cdd03ae)) (q (w 0x2ef434b86bb0d56 0x8e4152814e812b 0x2f440e080990126 0x9bc2ec86c70a42) (w 0x11ec2278451012a 0x2561bb8bbd0d2e 0x48c66e809b03e9 0x1aac375824b04ce)))) (q (q (q (w 0x26e34b86bb0d6e 0x7ac2ec85210381 0x53a0fac2c70e3e 0x704049c0990126) (w 0x1764363852117a2 0x26615582a50552 0xe4404d826f03ea 0x1c4c04a83750726)) (q (w 0x1b9438c8377177a 0x25601f80af0d2e 0x6f404fc09f19b1 0x23634b86bb011a) (w 0x8e4105815513e9 0x18b409186d5011a 0x58413480810bb2 0x1a5c35d86b70d52))) (q (q (w 0x8e4647408d815e 0x1b243698bd10d2e 0xfe421a803f0d2a 0x1c3c0468c570f86) (w 0x32f41d583b1065e 0x335c04a847708de 0x32c34e8697166a 0x17fc21a803f015e)) (q (w 0x712046c7c307f2 0x18cc36a820d013e 0x9a404085d908ae 0xbd46628a2d02c2) (w 0xfe41ab835517d2 0x1b2434b86bb0d52 0x2bc01f80cb0d2a 0x9ac3298cde8103)))))) (q (q (q (q (q (w 0x1aec355816104d2 0x2bc01f8bbd0d2e 0x337416181f4812b 0x9bc04c86970dca) (w 0xe3c5de80950136 0xdcc1ba8385071a 0x23420b80811502 0x2bc01f80cb166a)) (q (w 0x1f0c1fc85ff086a 0x76c1528cca8103 0x11ec65f806108a2 0x31f465e86d313ee) (w 0xc8c19482f91112 0x1b9435d86ab07f2 0x191c1bb408d82ce 0x1cc45bd8737177a))) (q (q (w 0x2cd438c80cb082a 0x2f4411c8ade812b 0x23404a81670da6 0x2cd438c86950d92) (w 0xb9c04080cb0d2e 0x1f0c0578435007e 0x2662ff83f9004e 0x212466e81ed15bd)) (q (w 0x1b24046809502ce 0x1a5c59a87190d2a 0xfc17380810196 0x9c3e180af086a) (w 0x25604c85ff07f2 0x21c40e1809317a1 0x9bc4f182a50552 0x59c04680950496)))) (q (q (q (w 0x1a5438c86c90102 0xb9c0658b350d2e 0x10d401f8027015e 0x2063e183f90bfe) (w 0x20401382e71439 0x2060de8362804f 0x85c10d408d90d6 0x113c155871e8127)) (q (w 0x32c0b28806812b 0xe1c158808c8133 0x1054227847b0e3e 0x82c0e2408d8e32) (w 0x18cc5a2818b10d6 0x105c1ab82f506f2 0x9241fc8161011a 0xd5c0e3408d8646))) (q (q (w 0x254163841703d6 0xfe4046826f0556 0x329420b408d8492 0x17640468cbd0c56) (w 0x1b941fc824917d2 0xe34329408d8646 0x27e2e886488137 0x105a013c975004d)) (q (w 0x2d5413841ed96c2 0x1c5c516824d0c6a 0x2cd420d81f587f2 0xfe4235847114de) (w 0xfc2ff81ed0646 0x8361fc87c3086a 0x17fc106847303d9 0x30fa0f6c3f9086a))))) (q (q (q (q (w 0x1c3a106ca811952 0xb1c15585d919a6 0x1bec37c81610dd2 0x934182827104e6) (w 0x82466740038006 0x32c413981c30496 0x32a410681650132 0x17fc20a80031502)) (q (w 0x1f0c1fc8435007e 0xe238846b03da 0x48c0e08cdb033d 0x53a106c24b04d2) (w 0x176438f82b30562 0x76c38e414f841a 0x7140e3819f04d2 0x53c0a1815317a2))) (q (q (w 0x1b2434b86b7000e 0x1c3c07e80af0d2a 0x1a743df83b10766 0x1e21a803f015e) (w 0x92c134823919a1 0x53e34a86c90d2e 0x1c7c0ec8cbb0b75 0x1c3c395814f0bb2)) (q (w 0x321a0a7c0af0d3a 0x176438f80950562 0x1c387814f0492 0x29bc3df83ab0762) (w 0x2bc0658b350d3a 0x17fc23580030836 0x1f0c1fc8435007e 0xe1426c400383da)))) (q (q (q (w 0x105c05780cb1502 0xfc2ff80030832 0x7b43e183f9086a 0x2e52001c2e7004e) (w 0x32c59a83ab070a 0x11cc20c841709b2 0x10d401f81ed0006 0xb9c1fc85ff0f86)) (q (w 0x3f45114003804e 0x9c23980030f86 0x1c0018cae800f 0x21c45a78bac8007) (w 0x337436c8ccd0e06 0x934125869f0d3a 0x9b418082f903e6 0x59c20d872104e6))) (q (q (w 0x3f436940078bfe 0xc8c2e0823f17a2 0x29bc5bd83ab0762 0x1a543648b35082a) (w 0xfc00380cb0192 0x59c1fc84350f86 0x2f446608848829f 0x222426c83e3169e)) (q (w 0x3240658167029e 0xc0038b350e06 0xfe421a803f004e 0x7d2001c8310f86) (w 0xcac51640078656 0x3ec59a402785ea 0xbd401383790872 0x12ec25a80c907f2))))))) (q (q (q (q (q (q (w 0x10e401c8ca0829f 0xde459a81ed81f6 0x7d61fc84bb096a 0x12ec36f420d85fe) (w 0x106420d84530716 0x2f02154c3f90473 0x187c4c788331956 0xe0c3c887710c6e)) (q (w 0x12d40a788610557 0x32c24f860f0976 0xace34487888563 0xaac36f42e78f22) (w 0xac425d84b5082e 0x1e3c3c5860f05ce 0x12ac24f83f90552 0xc25e80030bfe))) (q (q (w 0x2cbc126869e8553 0x106c39082730602 0xfe425d81670832 0x7b42ff820d0557) (w 0x11ea106c3f902ce 0x105c4fb844d17da 0x2cd434b8719041a 0x7b415580cb0192)) (q (w 0xfe42ff82a902ce 0x3dc348420d8006 0x11ec37087150872 0x3dc21c42a98716) (w 0x218434b80070563 0xaa425384a917da 0x106420d84530716 0x9245a685ff0132)))) (q (q (q (w 0x64c5de400787f2 0x53c21c828f0553 0x9241fc80fd0976 0x23415443758192) (w 0xfe407e8439051e 0x32434b8b350492 0x64c3378b7e811b 0x232154c28f051a)) (q (w 0xdd420b8377097a 0x1c59a87190bfe 0x9245a680990006 0xc255820d07f2) (w 0x27dc226847a800f 0xdd61ba8416811b 0x1c640b383f9011a 0x29bc64d408d966a))) (q (q (w 0x1a5c04684a717da 0x59c40380c9166a 0x92404c8b4d000e 0xc1fc85ff041a) (w 0x23625d8378800f 0xd82106c24d0d3e 0x1c2c182852b037a 0x12ec61941bd8df6)) (q (w 0x8341388c530872 0x114c20c847708e6 0x8362ff83f90836 0x16c0c682350389) (w 0x32e20c6c8611032 0xd840e283050dea 0xeb421c8035007a 0x584125818d075e))))) (q (q (q (q (w 0x1be4387437783da 0xf41b0852b060a 0x10e41d683b5006a 0x1914629818d0bb2) (w 0x5841bb82710582 0x11dc239820d03da 0xfe420d84530832 0x333c368418d8bfe)) (q (w 0x175412582c30412 0x9cc13681c3038e 0x6340008165002e 0x106420d845308ee) (w 0x7d20c6c3f90bfe 0x174420a8651071a 0x7d2104c26904ce 0x82420b820d88ee))) (q (q (w 0x6341fc85ff04d2 0x99e13586528413 0x10e410981450141 0x1b4c19a81c100ca) (w 0xb0c36c8cdd199a 0x1a74133826f0582 0x1a5436486910d46 0xdcc1c2838d071e)) (q (w 0x1bec381814f060a 0x82406480cb166a 0x63420a85ff07f2 0x32c0a788608143) (w 0x17643168cb88427 0xc1437986f509e2 0xf41b081c50a56 0xeb41da8439006a)))) (q (q (q (w 0xfe40658213075e 0x7b41358a170136 0xfe410484150142 0xc003818d0bfe) (w 0x23659a808c8137 0x8cc10581550299 0x176431688190246 0xcc401d81c50e0e)) (q (w 0x3ec21c80390082 0x32f41bc86bd0d72 0x113423985ff07f2 0x58404684bb08ee) (w 0x105c2268477041a 0x63406482090136 0xfe400380030bfe 0x7b40fa82aa8077))) (q (q (w 0x17fc01d816713ce 0xee003800307f2 0xeb41da869f0379 0x176421c8c3301ee) (w 0x11cc23b864518a6 0x106c403845304e2 0x2d342ff80990832 0x14aa046c3f90492)) (q (w 0x12ec65e409b8326 0x23406480a18d2e 0x2641fc8249169a 0x1c001808d06ea) (w 0x9245a685ff0132 0x21aa046c03b07f2 0x1b640c588710416 0x32416082c30d3a)))))) (q (q (q (q (q (w 0x2340b3880704de 0xec1248099169a 0x1e1fc85ff000e 0x10e414a835702e5) (w 0x114c25586de8077 0x17fc20c841b0716 0x3a046c4bb07f2 0x2340014123820a)) (q (w 0x19b42cb8c94811b 0xc1437c86c4831b 0xd401e83611742 0x41d783ad0872) (w 0x2e8401e8438837b 0x2184362832b00b6 0x6f600081bd0e0a 0x22a40fac72312a5))) (q (q (w 0x1eec30b82570306 0x60e3b687b30efe 0x12d425d81bd10b1 0x1b14366803a8413) (w 0x25b40de8861015e 0x12d425d801b0412 0x1dc449e87908077 0x60c17387610c26)) (q (w 0x1c00184bd018e 0x23600184ab011a 0x8361fc85ff0471 0xb2c30d85a9170d) (w 0x8ce07b89a08427 0x184c3fa82130f19 0x94460c82328427 0xcd414384388473)))) (q (q (q (w 0x7417d80170386 0x1c3c11c85d90d3e 0x70a11cc4b907f2 0x2e6c34f801d002e) (w 0x6c0138bbc84cf 0x12f4653876084d3 0x8cc16d8634850f 0x12f410488610166)) (q (w 0x3f421c84b50976 0x8fc60242ab8036 0x159402c87450f1a 0x13a41b3836902ba) (w 0x1e2c1c0878307ce 0x124417a82e70902 0x1e2419082870556 0x17fc1fc80fd0872))) (q (q (w 0xbcc24f820d097a 0x105c2348ca6841b 0x12f42ff8761041a 0x612106c78f07f2) (w 0x83404642878b16 0x6e43208003000e 0x2e6c50280cc8557 0xc25582aa860b)) (q (w 0x7bc4d342ab8372 0x1b3c16281d713ca 0xcd437e87030dc6 0xa1abcbeb0872) (w 0x2e821b3c1b90956 0xd621c803d006a 0x2e8436286b50199 0x3ec21c80390082))))) (q (q (q (q (w 0xd5c3294373800a 0x1bf438685d90c5a 0x10e413483350166 0xbd41c6837317d6) (w 0x6c25d84b50076 0xc2ff83f9082a 0xee0dc8007011a 0x1b5c36183af0069)) (q (w 0x406686af0d66 0x2a343914035800a 0x9a63b882570ede 0x16ec2d282350b85) (w 0x2ff4321835906af 0x5cc05984390bb2 0x1c143998b9f17d6 0x4c00c86d282e7))) (q (q (w 0x1b04365870702e6 0xd425e84bb197a 0xec20b844d08ee 0x1c2ff83f9011a) (w 0x170201ac1b90006 0xb6c01dc6d90476 0x8cc1aa8b9d0316 0x82443087331736)) (q (w 0x12ec25e801b12da 0x6e40018007096a 0xfe401a80fd0872 0xe341c289ca811b) (w 0xc1b3820d011a 0x6e40038035082a 0x8ec2de408d8bfe 0x176416d86430db2)))) (q (q (q (w 0x27420b9c0b30466 0x8ec50742098c5a 0xdcc0b980cc86e7 0x2e740c582090db2) (w 0x1ac43838733060a 0x83423b8cbd12da 0xd9c00384bd0976 0xfe401a808d082e)) (q (w 0xd60dc80030bfe 0x12f43b082690f15 0x2360dc8003000e 0x2e6c48d8a05173d) (w 0x6e4003808d0326 0x82401d4035806a 0x2e7419a870f06aa 0x1bfc133818b0326))) (q (q (w 0x10e465e83790e66 0x6f407e84bb12da 0xaac3c7841908ee 0x17fc01a84530836) (w 0x6e40018007011a 0x64c11c403b87f2 0x32f438282670dfe 0xec25c8629196a)) (q (w 0x106c2298477037a 0xfe43c7808d0832 0x6e400380030bfe 0x1f9201ac0350556) (w 0x3ec5f5403b88e6 0x25fc47b8652811b 0x30d416241738aee 0x2d044f58818837b)))))))) (q (q (q (q (q (q (q (w 0x8e65a089ea841b 0x10e41d7820d17f9 0x13f42c281ed17d6 0x285c32686530c5a) (w 0x279c0dc80070006 0xfe420b83011112 0x6f2106c0350bfe 0x2ff427785d90c5a)) (q (w 0x10e406680050166 0xde404686b10dd2 0x2cc5cf408d8e12 0x13f427b81ed0bb2) (w 0x232059c45518c2 0x1c10680b30976 0x22244f381b90006 0x17fc1fc84170602))) (q (q (w 0xd2046c7e5006a 0x2ce046841514ba 0x23e0aa808f0299 0x71404b809d0299) (w 0x278c047893500c2 0x1af416281db054a 0x2ff435686cf0dd2 0x2c421c83af143e)) (q (w 0x11341fc8005015e 0x13bc2ea84770006 0x191c282816309fe 0x1c0468473082a) (w 0x23e01a85ff0372 0x33435784bb0dad 0x2cc32389db011e 0x11dc001844d0bfe)))) (q (q (q (w 0x2340dc8007006a 0x854108880e811f 0x18a44eb81c1012f 0x94c11c86d8813b) (w 0x140432185850bb2 0x166c47940b189de 0x277c65140b3831e 0x13f405988190c5a)) (q (w 0x2ff427780b102c6 0x113438280f50872 0x11dc00184bb000a 0xfe4047841b05f2) (w 0xd42ff81b9011a 0x32441f283568167 0x7b407d84fd0872 0x1a5c399871112aa))) (q (q (w 0x1c2438286d70dfe 0xd417c830107f2 0xc22680b30976 0xfe4047841b08ee) (w 0x17fc0dc808d08e6 0x192c27e80b08167 0x94c05a81bd0872 0x702058c4ef0bb2)) (q (w 0x1b4c0cf8065047e 0x2d42ec84f9013a 0x140588bfd0872 0x952032c7050c52) (w 0x13f42ec864b054e 0x19434f81ed09f2 0x32cc36786a70dd2 0xbe405984b90c52))))) (q (q (q (q (w 0x11dc047841b0602 0x17fc1fc808d089a 0xd40dc80070006 0x227c49d8bee80cb) (w 0x9f413b85dd059e 0x1de430f825701be 0x2ff2047c7670f5e 0xb6c40c409d896a)) (q (w 0x2c40b18a008163 0x64c1d78bfd05f2 0x2e6c11984390316 0x17fc1fc800501ee) (w 0x113401a806513ce 0x282059c1b90006 0x6e400183f903da 0xd4180808d0166))) (q (q (w 0x6e40508002829b 0xd4180808d0166 0xebc17080b08143 0x3fc0c884390522) (w 0xfe40a681630142 0x113401a806513ce 0x2860dc8003011a 0x1944f380b10e81)) (q (w 0x28140c584bb006a 0x7b42c285d5173e 0x113400385050a06 0x23405981b90006) (w 0x1941fc80a10836 0x1aba0a6c5ff006a 0x2eac0668439193e 0x28420d814d0032)))) (q (q (q (w 0xfe4046844d0166 0x6e400380030bfe 0x19601a806513ce 0x1940dc80071445) (w 0x64c1d7809c811b 0x1407b8b9b0872 0x12d4384409d87f2 0x2c2050c2ff0976)) (q (w 0xebc648820b096a 0x255421c829102c6 0x1a5c07f819103da 0xc0404e80a10dfe) (w 0x17fc444841705fe 0xc046803507f2 0x5a464e409d8372 0x13bc4cd895513fa))) (q (q (w 0xd601a85ff07f2 0x1d843c782130f21 0x19424f80070f12 0x23401a836708d2) (w 0x6e4001809d089a 0xe0dc8003097a 0x199c1d28be30b21 0x89c44240078272)) (q (w 0x1a01ac2570d12 0x1e16986370c26 0x1e0a032c2491699 0x19459a408d9112) (w 0x234c1fc808c813b 0xc3a880c7106e 0x1c92046c4ab0fca 0x185c5538931057e)))))) (q (q (q (q (q (w 0xa543c640a182f6 0x1e2c3a887fd0ace 0x234c0a787828167 0xbcc0508761106e) (w 0x1e2c06383f9082e 0x17fc00187510f1e 0x2363f2808d0956 0x127c655883709c9)) (q (w 0x12ac04682e70f12 0x2761fc809c811b 0x2b8a050c5d104dd 0x14840ce40cd8ace) (w 0x53e1958438829b 0x16420aac2d3154d 0x4e43338085010e 0x5a62ca868282c7))) (q (q (w 0x1e620c7c9bd0cbd 0x1a0dec75d11a6 0x12ac3c4415582aa 0x82e001875083b7) (w 0x9dc3c5815f1219 0x13b44e2420d954e 0x22445d388630166 0x83416482cf113e)) (q (w 0x2ce21c832101be 0x220430b817b0199 0x1e34059820d85e6 0xc2ff83f9052a) (w 0x3f406f88d30f06 0x76c3b881590416 0x18dc34488288167 0x23423480030eba)))) (q (q (q (w 0x37c0aa878e8427 0x1a24272415588d2 0x84c0ac81548473 0x2ce04681db0166) (w 0x23c0ba817903e9 0x12ac24f80030eae 0x462047c0b30506 0x291a0aaca590e46)) (q (w 0x6b43ad41f5912a 0x1d644be889f18ce 0x20cc3918299151a 0x5543a981f512a6) (w 0x95c00180df02b2 0x227c40e41558c3e 0x3a109c2ed1066 0x4040d0889f087a))) (q (q (w 0x95c10982810532 0x5645b280df0c3e 0x2d4413b425381be 0x99e0d3884284ab) (w 0x9560ba807504a9 0x552133c10504cd 0x2cc046846904a6 0xd43ae4155811e)) (q (w 0x56404742698006 0x20cc12a800e852b 0x95c42182990202 0x22e43db42558c3e) (w 0x6f412a81890352 0xa0c001818316ca 0x38c133800e8307 0xd414a818301a6))))) (q (q (q (q (w 0x95c047815504d2 0x234234849f0166 0x2f6400740358ec2 0x56406880dd0e46) (w 0xb8416180b0811f 0xde404e87e1129a 0x3ec0a787828167 0xfe40638b3511a6)) (q (w 0x556599878c829f 0x1e0a0c1c8810652 0xd4c0c141bd9642 0xc8454c8723037a) (w 0x6f417d86968307 0x10e407880f501f6 0xfe40a788250306 0x56400187710ea2))) (q (q (w 0x113423b870906f2 0x76c25d8035011a 0x53c11c878e829f 0x234234849f02b2) (w 0x12ec059414f83b6 0x53c0468477089a 0x5342ec40b3806a 0x27434a871f0d92)) (q (w 0xe2c20d80cb0192 0xa3c21c82e105b6 0x12ec07e87e10dbe 0x23422680030166) (w 0xfe403281db09a6 0xd42ff814f0492 0x185c0bd888e806b 0xd601a8790811b)))) (q (q (q (w 0x58c33383a50115 0x4e413b85f102ea 0x37c21e8a57154e 0x19f2045c61305a6) (w 0x54408c409d878a 0x2ce3f280c709b6 0xe020a6c83310e9 0x3c4059414f8912)) (q (w 0xf8c3a240b38f86 0x76e0a8815709ba 0x199c10081fb0399 0x3c0d3829d0bc6) (w 0xb5408a80dd01a2 0x1b4603800e84ab 0x5340ed825500ea 0x187c31b87c301e2))) (q (q (w 0x11cc3a8878f0ee2 0x25d400180b308d2 0x2542ec4255806a 0x9c45c2869f09f2) (w 0xa0204ac41b04e6 0x8344a842138426 0xfe420b8435041b 0x84a133c3530bfe)) (q (w 0x324c20c42138c3e 0x1de2134c3f90bfe 0x1d5c06f89750426 0x4541f087428427) (w 0x94c3b9836302b2 0x5640fa42959562 0xa543a7895303eb 0x31c20a8beb0026))))))) (q (q (q (q (q (q (w 0x3c40018469007e 0x254c06f81f4852b 0x159c29741f58e9e 0x24c444f861b0b52) (w 0xca40bd8aa70efa 0x2ac412987731116 0x37c00181f50642 0x17fc1fc82950836)) (q (w 0x84c07e846901e2 0xfe421a80f10006 0x3a0fac2690f86 0x1dac03a8b0f04be) (w 0x23c5b28ab1022a 0x3f40ac874d0ebe 0x3c421a81f50ece 0x95400183f90f86))) (q (q (w 0x2ccc3d4408f806a 0x13e462941f58f56 0x74322846f0bb2 0x9c420c841b086a) (w 0x9543c44213900e 0x22240aa878a84a7 0xc8c1958697197a 0x10d41fc83210652)) (q (w 0x1dc43a888d30f06 0x31c01a800307f2 0x23c0ac80cb0192 0x9a601a897504a6) (w 0xa560808aab0e45 0xa543788be30299 0x8e426484c30702 0x1dc43c782b31956)))) (q (q (q (w 0x25d414ac1590ea2 0xd400180c704d2 0x10d2134c25304aa 0x17fc1fc841b0306) (w 0xc0ac87710ea2 0x60e1348253006a 0xfe40c182490425 0x23c12a80350bfe)) (q (w 0x163c0a6418384d2 0x130c39183810de2 0x32ac11c80dd0992 0xa543a8878f0566) (w 0x84e00181590ee2 0x740f7809517a5 0x201c13884190836 0x92403287c301ee))) (q (q (w 0xfe413481830426 0x95401a80030bfe 0x270a01ac253011e 0x11cc059408f81a2) (w 0xd601a8790812b 0x23420c1c59b0b81 0x84e2b48b0f0bea 0x8cc11cc2110339)) (q (w 0x12f401a42539736 0x9a607e892a84ab 0x9c2ec851f17f9 0x17fc07a82ad052b) (w 0x10d433883b1007e 0xa1414a42ab87f2 0xfc1d882ab01ee 0x11bc20d84350ce2))))) (q (q (q (q (w 0x133c3f287c308ee 0xd42ff83f90c52 0xa5638b85d8850b 0x9ec0bc825b001d) (w 0x25441b42ab84ee 0x25612a8b8104aa 0x1e41b183e10e89 0x3c420a811500b2)) (q (w 0x1e0c14287c304ce 0x254105825511a6 0x1b453f811484cf 0x1e3c16986130556) (w 0x82c12a809504ce 0x10d41a9820c84cf 0x1f0c07881bd0836 0x99c06385ff07f2))) (q (q (w 0x1d8412a820b012a 0x6f617d8bf0812b 0x19ca105c89f04fd 0x11bc14a420d8b3e) (w 0x99e2ff83f90c52 0x99a142c1f104dd 0x99e17c8027049a 0x32f214ac59f0b79)) (q (w 0x105c06480cb0d2e 0x249c19a42ab8836 0x11bc65e82670dfe 0xec41558629111a) (w 0x17fc21a803f100a 0x32c42d426787f2 0x106459e8cd50192 0xfc10c82670fd2)))) (q (q (q (w 0x133c3e18435100a 0xd42ff83f90c52 0x1e32133c255012a 0x2da441b42ab8352) (w 0x32c01f81190d3e 0x106c21a80c70192 0x17fc1fc87c301e2 0xab612a8095006a)) (q (w 0x1b84155862f1615 0xbec17c832909a6 0x23743fe42ab81e2 0x1f4109836d0f1a) (w 0x10d419082ab0f06 0xc1fc87c301e2 0xbcc1338255006a 0x3d40134267855a))) (q (q (w 0xbe419481f508d6 0x10d41908267055a 0x9e12a87c307f2 0xc843c182130f19) (w 0x3c421a80271296 0x95401a83f90f86 0x2cc66140278ee2 0x9c12a87c30fca)) (q (w 0xd72001c0030ea2 0x245c01a4027870e 0x14c2001c003012a 0xbb459d403591f2) (w 0xa5c11688f8812b 0x6a41098b0f17c2 0x7d60f989c88167 0x2152109c4ed0a69)))))) (q (q (q (q (q (w 0x165c481425582ee 0xaae169891284cf 0x2e0a156c58b03c9 0x227c13b42b388e6) (w 0x275c14a42c581be 0xbfe0208bbc852b 0x144c287802d16b5 0xc163028bf4805b)) (q (w 0x30421aac1970a4d 0x181420b43678afa 0xdd62e68bb486e7 0xdde4838c09001d) (w 0x2e1a1c3c31b10b9 0x14ca1c7c5a70c36 0xca429e43938b2a 0xd362d3834c8757))) (q (q (w 0xbfa1d6c01d1315 0x10e43e1828f075e 0x23d400742ff87f2 0x6de10e81b68767) (w 0x206210ec3c706d1 0x1b2c5f643e582da 0x10f60cc885a87cf 0x1f4a1c9c3210725)) (q (w 0x1136593825d11d2 0x5c2228c56b125d 0x21b43fa44539882 0x7bc3734455892a) (w 0x11ee1ef836088af 0x53a244c3d90dbd 0x59428b414f893a 0x10dc078894a8973)))) (q (q (q (w 0xf7e1ef893489cb 0x18dc33f83c9131d 0x71c3658cb889d3 0x8a414b44f78da6) (w 0x9b441c872089f3 0x145e3068a9c89ff 0x306a0fec1fd0309 0x16741ba451f80ee)) (q (w 0xb7c33b86750b3e 0x1434143851286eb 0x157c53442878c1e 0x16462af87528a43) (w 0x1ea22cdc55f0eb5 0x16a429845e38aa2 0xc4c0be80cc8c5f 0x10bc5d28974819b))) (q (q (w 0x18d62a280028c67 0x14d2111c22311f9 0x15143d84035806a 0x19462a880028c87) (w 0x9a43b887230165 0x1d442a2878d019a 0x1e0c33580030abe 0x2ce328878b0c1e)) (q (w 0x186c0f288910c5d 0x18be185886684d3 0x9842fc840d0702 0x3c12a833b04d2) (w 0x114430d84f3019a 0x15143c5878d0c1e 0x2cc3c886370aa2 0x157c3a8855d0f06))))) (q (q (q (q (w 0x27b2059c0030a76 0x81c09740cd8a86 0x98631d82ac84ab 0x2422134c4b904dd) (w 0x98433242ad8732 0x197a130c86d0cc6 0x163c33242ad855a 0x452206c86d03ca)) (q (w 0x16c449445182ae 0x163e2cc8c4a8a87 0x12741f78087074d 0x9ba328c5890616) (w 0x374455466d82c2 0x19fe23281268cdf 0x27fa2e4c4cb0b91 0x95c54646a38c42))) (q (q (w 0xbde2a982f68d4f 0x21e2354c6171565 0x182c5c246ab8bf6 0x1ac62a68c048d5b) (w 0x30f2359c61f17dd 0x189461746b58ab6 0x1ae630388ce8d6f 0x22a35dc6031219)) (q (w 0x12c454f408b82b2 0x98630782608d7b 0x1932360c607168d 0x65c10746c38bf6) (w 0x140e3048502841f 0x94a362c60913f9 0x76c41b4005800a 0x5ce2fe817283b7)))) (q (q (q (w 0x206a129c981172d 0x2b1a363c61305a6 0x15045c746a98d52 0x22e24a808a8d93) (w 0x94a0b9c55102e5 0xbe447842538c0a 0x1b7e1dd852e8da3 0x1b861ec805f10b1)) (q (w 0xd7a371c06f06dd 0x1b862b0835d0dc2 0x1642372cc470b49 0x17d414d45918aba) (w 0xd0c00746eb8bce 0x146e28d84348de3 0x1e5a321c5510c85 0x59c27f46f58a8a))) (q (q (w 0xde01b819e89ff 0x1f8a0cfc02b0849 0x1be6308863711c6 0x13de27b824b04e5) (w 0x4e2369c1650da5 0x1fda075c08301d6 0x79237dc4f30aca 0x188c5b1421f843e)) (w 0x5f445647038352 0xbdc384470d89e6 0xbde21b896b07fe 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(2,10847144930335655264275),(3,77078356079875580388180116),(19,3837341644433029382212),(22,604184865318429938479321612437),(26,76775866388575340004229286),(27,10847144912193109417993),(29,563003285574426644),(38,13825794191),(39,1035941177416278159),(43,999917328266281095),(50,391858251249393671),(57,923348437818286213),(64,31435023117832311015792677),(69,139103321890985),(70,1031427681043259561),(71,66498963705999737239019660),(73,33247747683392912806502438),(74,633902378470293668717298966711),(75,69827377356839),(76,382836208453361669),(77,4058752127206894788649),(78,77380661420849020725223623),(79,563013732344234035),(80,554006529867948068),(88,27203708975712865108738092),(89,16979255381),(93,108312298430598),(97,100067639189659),(102,4280131070491999150116),(108,117111747322003),(109,117110136283270),(117,8117526762517664243845),(145,100615448576132),(146,1126021967399051411),(166,1148518521837527190),(167,16980353230),(170,1031433178601300070),(177,5132068673496403010081378203238545),(180,1153061707239112815),(185,815232904803950684),(193,468430991464464431),(195,8412674664949647474820),(198,1000293939417504606236000796722),(199,633901773896676362161167859792),(205,17531416839961858464342022),(207,990909029164556421),(217,105014636109975),(219,1035927981732978822),(222,27203967239142594794635270),(237,1319006),(238,220455974060076),(246,3837314625581896466439),(250,490925898380771374),(254,851279296895164548),(260,4612208489865736052791),(261,9002826357371028406420),(262,69827176153135),(263,468430989786751023),(265,9076843046385531273315),(267,30239925592079),(270,7674777890300112265352),(271,105015844151468),(273,8560329707621518287023),(275,9408979012007419617453),(277,7047444454062500708488),(281,47832917008403),(284,10847144917140509089798),(289,97318457409577),(290,105015240130704),(297,2535548814156867580247910194921476),(298,8744603462786767601812),(304,1153060608197492910),(305,109960827248721),(307,572024779621326918),(308,21103847341169899244127726452871413766),(310,32988905898004),(314,69825901232176),(315,103366241058964),(320,1107989974220185750),(322,4280135550448905371693),(323,626467786025566774630070681732),(330,572024230133956655),(331,104465886920854),(335,67708074096648892068585638),(340,67793203938282689045187290295360102422),(341,16980025508),(342,77380587633871626778149073),(344,391858252256043027),(345,38388006895679902000422967),(348,1135011022027194523),(350,9335097462319832735908),(354,12148129956),(357,139100905971886),(360,1153060604975915181),(367,8523595835),(371,141304223744096),(376,76775866442592144233513108),(379,30528845325011297490878468),(383,2069021206831636285093404989341700),(385,25390246441303524251942918),(386,563003285440184340),(390,999917328266616967),(409,12027664488512367419431),(413,9408884439714182586569),(419,123709488226439),(422,77077839584549018143350918),(426,4058752127208773836847),(427,906210193905181372408134221865),(435,4612176960270029504558),(441,563000536661114948),(442,314471832664633096647481999396),(443,110511657123974),(444,224306412503116),(451,5111771404985539376773186914418820),(455,9408979015306290381007),(457,1044962118283944007),(465,130307430523052),(469,572013784303591497),(470,3136216737647807332357),(473,9076694401208206639236),(475,69824827482185),(495,3837359656632179826705),(498,250091091644622525645818544165),(499,1328615222764298316),(518,9445872497405053059246),(526,50583239688212),(530,120960574849172),(534,9445872501804441968788),(542,255033179546521786635035754500),(544,122060220711062),(547,1013428127551529110),(550,77077581330118790929023142),(552,82473305383048),(553,30225285519868054475153412),(554,1148557009576796334),(555,558479892791279653),(573,3837359656632313847816),(577,15101305038),(580,37480242601799905454964809),(604,314454301432251563378183651334),(615,69827377741886),(626,55313042188794999373226066),(628,9445881522749001294014),(632,213861857525859),(635,19275915562036150399151205651964821510),(636,1076464776828543126),(639,633901772789241148365995319316),(641,3837377684775725727780),(648,1062977070777794724),(651,4501446953483360460853),(653,4095650118955552137298),(655,110511657238661),(656,15302197353),(665,1071984270166769830),(667,1026937826452086931),(670,69825901404230),(673,436889300727308295),(705,68726255427661),(710,73753035317191154129543332),(711,4095641104608263618604),(712,13423149161),(717,126455112343654),(735,140752589652175),(739,3726625148993387438100),(740,1148538315932745878),(753,125359358812256),(791,76473561146694288360972489),(793,1143967637505220663),(794,6912925781),(801,15436906601),(808,1139536613565079697),(818,1153060608667254972),(820,1148536116574019782),(822,4279914870218672152617),(823,990895282853126277),(831,122608030015634),(833,1153061708313116862),(834,9298185943824139460677),(840,213856219611140),(841,572010484829167686),(842,216055242866692),(843,218254266122244),(844,7383104136294711827751480903393321),(845,213858904293420),(846,222652312633348),(847,224851335888900),(848,4280131071041755308100),(849,1071983720276877513),(851,125906363785349),(852,140754468642997),(853,69827377856604),(854,454892702778163205),(856,463901001410486280),(857,9408965508355497320620),(858,3800484189480675614761),(859,999917327058518166),(860,68727664451629),(861,563007134804508708),(862,8523620369),(864,563000534513369133),(865,68727664771132),(866,3837377684775725842509),(867,16980025491),(868,495452590638293065),(869,3252519),(871,3350823),(872,454910297112125460),(873,5963285945831363350983996258435077),(874,217707194990636),(875,213861052039244),(876,222105241501740),(877,224854020571180),(878,216060075294796),(879,74357719601440902302277839),(880,222852783818390858872406556678),(881,1044949476249747591),(882,38085258954455229361668140),(883,558479892791279660),(884,3350845),(885,124807321936022),(887,3350847),(888,1040442028197036164),(890,126457259827272),(891,3763586205431351590988),(892,9445881522747256512685),(893,1040457422299799716),(895,3252551),(896,3318087),(897,574474002033391393988452622470),(898,222657145061452),(899,218259904036963),(900,217709342736460),(901,224307217989731),(902,8560329707623531487365),(903,222108194734179),(909,1044935730206638215),(912,3984965149811403989012),(913,12282159236),(916,37480722248671019093557292),(920,3984965149812410720297),(923,3837377668281373466665),(924,959377234770149510),(925,9335065928324669931654),(926,287220224957064504800886964228),(927,563005482785480745),(946,9999908916),(948,15302295669),(951,675609220049453108),(990,463922444504809545),(992,69827377741879),(993,51682885672982),(994,779213455983067284),(995,4612208495363965493316),(996,69825297276990),(997,3837386676579804168214),(998,463922444504735766),(999,69827377766455),(1000,37783211994028203464687652),(1002,1153061708313116883),(1003,8117549265121833009292),(1004,67624126308374),(1005,69825297047574),(1006,51682885394454),(1007,34088551882774),(1008,47832917008437),(1009,9445881522748330311893),(1011,1148539965200285846),(1013,47834460635191),(1014,9445872512251077689564),(1015,495453140528439366),(1016,120960574963893),(1017,201766424133708),(1018,9408979022453115945148),(1020,60480052396080),(1021,35062686146501874832449572),(1022,128099816112168),(1023,73753182891143743537709225),(1024,74357498236005668642955430),(1025,1040449725517078678),(1026,69827377872990),(1027,30240126828564),(1028,572017632124526614),(1029,968384434159108228),(1030,9003024534998502449353),(1031,69827377872958),(1032,8302003219252859027591),(1033,990909029768831124),(1034,9335178535359059820653),(1035,5132068673494926748087891515539488),(1036,3320765255823988736044),(1039,1108020212937572502),(1040,120960709206197),(1041,1148522370866495638),(1042,47834460618772),(1043,8560329705973257527462),(1045,1044947826982305928),(1046,105015844151461),(1047,8781695141206178586793),(1049,140200551833772),(1050,4280113056093489889316),(1051,1319008),(1053,123705125666952),(1054,69825297342526),(1055,116010759012502),(1056,9335052421375286984858),(1058,522464290582978580),(1059,69825901346878),(1061,572008835561480214),(1062,968374537145335958),(1063,117111747322004),(1064,905311496099233937),(1065,10738532485),(1067,9445881522749001547998),(1070,76171329691790631067287748),(1071,522450545815232548),(1072,30226466255621554296102916),(1073,77077544414117043620905126),(1074,572010484829143110),(1076,114358941237381),(1077,34088551882790),(1078,16980091054),(1079,3984965149814021595204),(1080,3837377660034230853670),(1081,454892702644117542),(1083,4827785482278566801817606686490711),(1085,76473634987712128990462130),(1086,69827176415287),(1087,3726683695789549985833),(1088,125357748035653),(1089,53332488560672),(1091,53332622442513),(1092,454914145604223049),(1093,8412616117598292582454),(1097,436889300727308296),(1099,468427692459999300),(1100,4058752127206357917734),(1101,4612208495363965493268),(1102,4612172464368527114300),(1103,12685058222),(1104,6678284360168126455881),(1105,454907547729051716),(1106,454910296977907782),(1107,382843355278901268),(1108,1098977826827509908),(1110,8560320698775009263749),(1111,887272903971323924),(1112,69825297104947),(1113,4280081520999218651204),(1114,9445881522748464226476),(1115,30240126844950),(1117,68727664844892),(1118,1108003719926767639),(1119,7674638263316085088398),(1120,563013731270230067),(1121,127005875298344),(1122,127004800630824),(1123,67707446857794294348103816),(1124,7674566190327676371077),(1125,16980287698),(1126,1108007568553975958),(1129,110512261300372),(1130,120960573808661),(1131,8302025743298712887456),(1132,1098996520874180756),(1133,4280131071041755045924),(1135,495453140528291910),(1136,4058752127208035762198),(1138,69827176489054),(1139,17047216301),(1141,9076811512392852299974),(1142,1108009218089869510),(1143,118210789040275),(1145,495453140528439334),(1149,453117490250211826354417614911),(1151,1098977826827403397),(1152,69827377684535),(1154,9445872500153832251552),(1156,77380587633871626778149068),(1157,9076838540034976899143),(1159,10738647173),(1160,117107921231941),(1162,468414497984487432),(1163,69824827285557),(1164,1076417492459208774),(1166,131400163344478),(1167,4990022472863264745527480802885670),(1168,103366240018453),(1169,9076843046387410083975),(1170,118211795779765),(1172,609138439011874827515152629926),(1174,124807187701924),(1176,124806717800596),(1177,1148541614467629206),(1178,3837283095438514528273),(1179,59378527240209),(1180,1040432131183132807),(1183,1107986125795221654),(1184,109407715909714),(1185,8560329696077853819015),(1186,1148541614467727510),(1187,117659959222405),(1188,100616455241791),(1189,6752183940747769995358),(1190,32989040254996),(1191,69826236964912),(1193,1148518522441531542),(1194,463926292795170823),(1195,626471412470813050467133530206),(1196,1139534415078768788),(1197,9002970490149545255045),(1198,9664077865),(1199,77380661402821421431185430),(1200,37782953658532082641051652),(1201,1148518522240204950),(1202,117107988775046),(1203,14295408774),(1204,77380661434359819607163062),(1205,14647138180724011745284),(1207,125356540239926),(1208,15302459497),(1209,117112149426308),(1211,454896551270432809),(1212,9003002017000365129797),(1213,14315051745353585434628),(1215,4612172464368527310884),(1216,3136320334185749331972),(1217,468427692459982856),(1218,53332018831392),(1219,527417167196472924055941169220),(1220,56826191711672146827321412),(1222,31131979875570177766735876),(1224,69825498677280),(1225,572013784303329321),(1226,69825498669118),(1227,224306882363473),(1228,1130538760830238870),(1230,53332488708128),(1231,14905536726140107472942),(1233,53332421550112),(1234,522470889196527684),(1236,77380661434351023514378446),(1237,633901768398830479986183807017),(1238,3837386691973973729321),(1239,69826371133495),(1240,7674777890300112208007),(1241,1148536116574019785),(1242,1139527817807634633),(1243,69822679752751),(1244,1108007568553951255),(1245,247725470047715335),(1247,8523620411),(1248,486445941139210276),(1250,68726255534148),(1251,69827377799228),(1252,274751466596843564),(1254,53331683303456),(1255,125357748953229),(1257,9408965508355497582782),(1258,468430992672415785),(1259,69827176046639),(1260,69825296998447),(1262,1040453574143418569),(1264,247725470584791078),(1268,37783211994028203464949828),(1271,454893802491289620),(1272,105007051849766),(1273,4280131071041889673284),(1275,4280113054993441464356),(1276,42540427859497475283016244316735316036),(1277,69825297104955),(1281,108312969494662),(1282,468396903785209861),(1283,77078319285472674971369662),(1284,1040449725718405270),(1285,105011884277854),(1286,118203875909655),(1287,468400752277233669),(1288,69826370846779),(1289,5172633490890096238072543470485671),(1290,563003286044188704),(1292,9408947493957323702462),(1293,968389382095954055),(1296,74357719596934553157623974),(1297,8321941556),(1298,67103315764164038528655398),(1299,8560329699926614810760),(1300,118210789040294),(1301,4612176964119393968160),(1303,1130537659036631188),(1304,9076798001593969721415),(1305,9076798001593969074199),(1306,4612154448320481894468),(1307,981902929958609095),(1308,563013732344234075),(1309,1044949476249747589),(1310,77380661420849021262217422),(1311,7674750867053080666247),(1312,8191322751502737924134),(1313,1040453574142902404),(1314,8117490733720645304465),(1316,3837359659931050475552),(1317,53331616145440),(1318,140202431144134),(1319,1076486768202145926),(1320,119859250946199),(1321,121502545141792),(1322,553999385324347465),(1324,110513066606725),(1325,1139534415078654100),(1327,4612154448319676489788),(1328,3837377677628094857224),(1329,1107986125593673863),(1330,8744279165676485886020),(1331,1108007568553951415),(1333,83019436843090),(1334,53332622778400),(1335,1837521980522930254),(1336,110510717608068),(1337,1035950523265114246),(1338,609136020496080754009288392838),(1339,56631426146377),(1340,53332153114679),(1341,3837386685927331012676),(1342,10738630791),(1345,959370086871089300),(1346,53332622934089),(1347,53332153073696),(1348,87970997739653),(1349,1108003720128938134),(1351,968391031162069127),(1352,522476937315917860),(1353,75566940623003906559590578),(1354,1098999269653364869),(1355,8449631216137508806790),(1357,9002898420463094104198),(1359,6510329873),(1360,43985364631620),(1361,120960574890117),(1362,1013431976714698897),(1364,4280086022948169146423),(1365,66498963782546636447826053),(1366,8302025743298712903840),(1367,1040449725517054102),(1368,110512261218452),(1370,1031441426750709908),(1371,1139548160517644476),(1372,990895282853167237),(1373,1108003719927685270),(1374,92918800089233),(1375,1098995421161300116),(1376,1148544913002610895),(1377,1013427027905642644),(1378,1108007568553951367),(1380,140752589668572),(1381,562982942461566996),(1382,1139528917520589001),(1383,16980304085),(1384,14295416968),(1385,1108003720128544903),(1386,138003609215111),(1387,8302034753246612496544),(1388,1031448024156020871),(1389,69827377815614),(1390,1031445275242733749),(1392,125908377215123),(1394,1139534415481462938),(1395,9408852908469007302810),(1396,936859236700815493),(1397,138554371571901),(1398,1108007568822427783),(1399,127008023060627),(1400,1062977070777794597),(1401,7933032307332180639879),(1402,905311496099233927),(1403,609136020754357694537387278470),(1404,4612208489316181753924),(1405,9076622340864584368191),(1406,1108007568822427798),(1407,1107986124788383891),(1408,123709488029832),(1409,110511657238663),(1410,110513200824455),(1411,15100723348),(1412,7932955736241568268438),(1414,1148557009039925461),(1416,117110136520868),(1417,13221675141),(1418,9445872506202152755387),(1419,118209782030471),(1420,1144037465621381325),(1421,122060220833975),(1422,9335178535360133562461),(1423,1031424932129833108),(1425,423386197419933718),(1426,1220742),(1427,1040435979809603750),(1428,47834460635158),(1429,9408911461862038323398),(1430,589329584920792348176835461254),(1431,1837528577726980174),(1432,38386715538020300621275180),(1433,1040457421293019305),(1434,1842018980395655174),(1435,123709689569481),(1436,423386197889835030),(1437,77380587633871626241040558),(1439,53332622778385),(1440,2089311044680134223620899460161575),(1441,122060220711095),(1442,16617114660564635238629881849370001412),(1444,16040902799),(1445,138551150149807),(1449,1062977070777532485),(1451,1148541614467629239),(1452,47832447205414),(1454,123709488275637),(1455,563003286044188745),(1459,8744783632612264771732),(1461,9445872513900344942780),(1462,9261364524271848161428),(1463,9408695262138332397718),(1464,37480131907821365780660300),(1465,1103499020117516429),(1466,617050328923709508),(1467,1031448024021876884),(1468,60480052568102),(1470,463926291520200745),(1475,9408979023553500029150),(1476,463901001544704022),(1477,33539064520742),(1478,4058752127208774099017),(1480,40545916528959928319303275651009159238),(1481,77078356151936474907336882),(1484,30239120080915),(1485,47832447107091),(1487,234198726703366148),(1489,118209648001171),(1491,9408884439712303276198),(1492,8523538487),(1493,3209981195393813356548),(1494,57179973738535),(1495,307042379040186887255003611212),(1496,122060220457095),(1497,122060220211335),(1498,2353017036080758040749745209983012),(1499,1040455223679312073),(1500,69826371084375),(1501,572017629976780822),(1502,30830486416546749686530052),(1503,123709689569425),(1505,53332622811168),(1506,30829305680793252013326340),(1507,191870819483724),(1508,1144037465621504206),(1509,3837386691974174916615),(1511,27203967239144242988359686),(1514,74357498236005667501957255),(1515,495453140125556784),(1517,4058752127205888040982),(1518,122060220588179),(1519,4280099517803394310164),(1522,999917325514866823),(1523,572024230133956687),(1525,234199826416320516),(1529,9076870068535266394151),(1531,572025878663061566),(1532,963883583378350217),(1533,9076870068535266394247),(1535,3800484190580187258921),(1536,1108003718115508390),(1537,463904850171043881),(1540,10738622600),(1541,53332488618001),(1542,9076901588234025877654),(1543,69825498677328),(1545,572013781216206870),(1546,117108726890629),(1547,4501528025423814213651),(1549,87970997665925),(1550,423386199232012307),(1551,118211795378312),(1552,51682885550135),(1553,10000318596),(1554,82473103982726),(1555,896271856888840265),(1556,572008833883758630),(1557,427876053151957025),(1558,1139534415213011077),(1560,3394583752918373408805),(1563,1108020211259728038),(1564,31131795439656287464644612),(1565,179771359150084),(1569,563013732344225877),(1570,1004372540053184550),(1572,1035941177416278183),(1574,563006585048571945),(1575,572025879938302012),(1576,572010485164728400),(1578,563003286044237904),(1579,563013729055580196),(1580,468412297619251205),(1581,4501528025423478710291),(1582,14646962515047495122948),(1583,143617668984422448746939432964),(1585,563013732343963701),(1586,1783495278876639276),(1587,563006585048834121),(1588,60480119504941),(1589,495453139857178701),(1590,4501284810151336255514),(1591,30829748429675369062522886),(1592,4612235521360984342605),(1593,1148518522441482390),(1594,563017029469773901),(1595,990909025943101573),(1596,15100706952),(1597,123709353918612),(1599,572014334193680422),(1600,51682885427238),(1601,468430991934283783),(1602,117108055801989),(1604,468418345805676589),(1605,9335115478367811158180),(1606,14647097629632178044934),(1611,59380607868999),(1612,9408979023552627589310),(1621,16980353120),(1622,558479892791304238),(1627,4021858607171692167176),(1628,217707195015209),(1629,13429788191944442880044),(1630,1783494178157273166),(1635,69825297080375),(1636,9408663734191759081622),(1642,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c2388c3950639 0x17d459347138496 0xc842ca82d90a72 0x10dc21d88090f92) (w 0x182c5ef47178c46 0xa3c020843a8e33 0x31ac5d7471d81fe 0x1c962ae85ba8e3f)) (q (w 0x17c4313891d10ed 0x1d063138a0b0bda 0x2db23a1c3150701 0x1bcc183474d863a) (w 0x1d4e0d687408e9f 0x1d660b381611689 0x3ac0b180870e99 0x3ae24d86110272))) (q (q (w 0xe020b1c2490eb1 0xffc21b474d824a 0x63e2ca818e8eb3 0x33e34886af019d) (w 0x170c2e0858118c9 0x16063848cb907b2 0x3ee34b80fb12d5 0x33c357c01904dd)) (q (w 0x1d762008c1c8eb7 0x1d7e171818b10d5 0x298a3b5c90b0869 0x2c4c007476d8c46) (w 0x256420385f70eda 0x12f43c8476d94b6 0x1db407884370f7f 0x1db6070895907ee)))) (q (q (q (w 0x1dae3e4876b0ced 0x9123b6c76d0f11 0x38458347d391ce 0x101c217810e8fcb) (w 0xe023f4c0e112b2 0x138a3fbc395077e 0x1fdc21b849f02b2 0x1fa402980510a72)) (q (w 0x17a41fb85f3080a 0x1db4070895914b6 0x1f963f280f1091a 0x1b6a3f4c4051195) (w 0x8cc3ae82a90422 0x12e420080f71736 0x7bc124860113de 0x26ea154c807129a))) (q (q (w 0x92415480ff81fe 0x10c434e818c8553 0x335414682330322 0xaa416e8b8b1422) (w 0x180440389ef02ca 0x245c3bc418d8492 0x1db43f287670f5e 0x10c646d89768553)) (q (w 0x31c4bc476782ce 0x184427f87370edb 0x1cdc46a826c8fcb 0x1d6c4a6480982ce) (w 0x25da3adc2490c02 0x934181481b8492 0x1014211430384da 0x31ba40ec611090a))))) (q (q (q (q (w 0x2e22414c71d05c2 0x17dc14c48318492 0x1cc241cc4290bd2 0x784177476d8eda) (w 0xe7c212484383be 0x18dc30887e31212 0x215617987309093 0x27e2425c0fd1095)) (q (w 0xbc588485992f2 0x39c12b818714b6 0x6bc1a48538830f 0x157437a41af8b56) (w 0x184409587f48693 0x13241c745ab891a 0x33c6568a0e871f 0x1d7c66a875d0deb))) (q (q (w 0x1fd612480ff0952 0x109c08b840714e1 0xafc2ba843090b7 0x59c30886630fc6) (w 0x2a8c42d44318c6e 0x216c551872290b7 0x544308849b01c2 0x3340dd8b7890cf)) (q (w 0xb7413440cd8bfa 0x6ee12480ff0eba 0x9bc07f89fb0971 0x6ee124875d0376) (w 0x9a615f87670f15 0xde0e380370381 0x15d43a882690ec1 0x1e2a134c7690a42)))) (q (q (q (w 0x1d443b082bf0fca 0x1844134865f0bde 0x39c21242698a42 0x253c2cb80cc8ecf) (w 0x126c1698268819b 0x18443b684fe84d3 0x1f9631b8b6a8edb 0x1db43b080e710b1)) (q (w 0x199433185750bde 0x126c3c585fd0c22 0x9a629082690ea2 0x1ec1fb894106d1) (w 0x594067476d936a 0x9244a6826f01fe 0x13a242cc6010eba 0x2162274c61f1066))) (q (q (w 0x1dc43b082bf0166 0x2dc4225838109d2 0x2f0c26d80b30c82 0x162437c84dd07aa) (w 0x2b743c1444b8fc6 0x112e3c88a6d0896 0x112a169c2d30ec1 0x294c13487510956)) (q (w 0x13a63ae80ce8897 0x9bc07f81650956 0xafc0598249129a 0xf743c148598c02) (w 0x22d42ca85bb10ce 0x1be42af88590ee2 0x1e4416987e30aea 0x112e3a8844b0936)))))) (q (q (q (q (q (w 0x1e4422586110fc9 0x1be619e83808897 0x2a8c40e8369001e 0xc3c03d8ae10eda) (w 0x173c272476d8f06 0x1db43a244e591ca 0x13744438469079e 0x1db62548a6d09b6)) (q (w 0x6b43a0818f0a71 0xca43c684f30c46 0x3841ee8b910642 0x219c3c1849b04c2) (w 0x6ec3b884a90c22 0x1db415f84a90c02 0x9a422587510abe 0x9861fb8a6a831f))) (q (q (w 0x23920c7c18f05a5 0x1fd40c6474194aa 0x1804254855f0376 0x6ee11f85c2831b) (w 0x1d823b6c19318fd 0x1d4c3b8818d0d52 0x18ec47281e50f1a 0x1994331858b0c4e)) (q (w 0x12a430880b30c82 0x112c0c787510936 0x774376418d84d2 0x6360c68788831f) (w 0x1e24d80ed000d 0x3b64b580f501f5 0x216a07acbc708f9 0x1cda07dc42704c2)))) (q (q (q (w 0x7760b389770606 0x98602f82fd1305 0x2e9a134c4e913dd 0x2d9c55b4303835a) (w 0x9a43b8830310da 0xcac194878d04c2 0x1d841ee8b910642 0x3ec00387830ae6)) (q (w 0x18dc24d80e103b6 0x63430880b30d1a 0x12ac290875109a6 0xcbc3f740078f16) (w 0x2a8c14340fb8b32 0xc1a130c30f15ba 0xf74449835d00be 0x16940eb872884d3))) (q (q (w 0x1cb4134832906ae 0x2ebc36b86dd0de6 0x384212426987ba 0x982181c30f050f) (w 0xc3c279850d0cb2 0x14ec30885910b36 0x17c4b5872e84c3 0xbcc1c8898306ae)) (q (w 0xffc219842b04d2 0x2e44194832307ee 0x9a61ee84d908d2 0x145428884f30ae1) (w 0x71c179857502be 0x8fc03089350b86 0x2d42ec442b86a6 0xc1c379869109e2))))) (q (q (q (q (w 0x6c00e84f68897 0x3f43b786010896 0x260c1c580f5089e 0x11a45c8832b0646) (w 0x3c43de83dd09b2 0x19ac0708269086e 0xcae32080b30c22 0x218a225c0ed0e5d)) (q (w 0xb54166886d035a 0x112c1ab85750cce 0xcac02f80fd0ee2 0xc84191878d09e6) (w 0x9a45c887bd086e 0x19ac31b846901c2 0x19041ee868d09b2 0x134c0c686110166))) (q (q (w 0x12ac3a8800709ea 0xc3c24d828684d3 0x9a613480070f06 0x134c0c6854504c1) (w 0xb362af875084c3 0x1e003826104d1 0x2592130c7c90f79 0x1f44698b051812)) (q (w 0x46a134c7830ee2 0x2af43a3432b8e46 0xffc21b80f11562 0xf541f180e101ea) (w 0x3d626d8bc309ba 0x1c059864114da 0x92435782f68897 0x113e2fe80fd129a)))) (q (q (q (w 0x3c4391801105ed 0xc8c2278771022a 0x1e45c882bf05a6 0xf7424d80e101d6) (w 0x18440a9878b0e8a 0xd4c2258151000e 0x10dc1fb88ca81d7 0x3ac13482f781fa)) (q (w 0x3ae003844b02a2 0x16941ee871f09b1 0xc8c0ce86cf0e6a 0x10410883ff0652) (w 0x10dc3ee843b051a 0x190442580fd1646 0x3ac00384f50372 0xca40aa8770833b))) (q (q (w 0x11a40708b910642 0x3ac30883dd09b2 0xdc2075c007033a 0x556187807d0ad6) (w 0x1c059864101e9 0x54413440f581d6 0x1c07582f701ea 0x1a5420082b081d7)) (q (w 0xd8400b80630d4a 0x5e1948c8306ba 0x3aa07ac5ed0a71 0x17cc31740eb8956) (w 0x9a638086cc833b 0xdb2158c54501d5 0x1f4570830f0de2 0x15743cd42f78e1a))))))) (q (q (q (q (q (q (w 0x1e2c17b87828897 0x1e3429d85510aba 0x1e07580070562 0x1432075c55d0ee5) (w 0x26d2158c399072a 0xdb41dd8381033a 0x184403e8155103a 0x14ec3218349061e)) (q (w 0x6762a2878c82ab 0x1d0217bc5510f15 0x6341738395897a 0x1c3d580070f26) (w 0xeac2188790831b 0x1da4246878b0ec2 0x6343c685910f06 0x1fa41c044318ea2))) (q (q (w 0x2c342c4844f8b7e 0x1efc3a0447d891a 0x1e0c27bc47d0f22 0x10c60c684310f1a) (w 0x1e341cac3950f05 0x10c6003843105ce 0x1dc42ca82271169 0xeac5ff86c90f22)) (q (w 0x89c27b878a844f 0x12343a8878d0f06 0x19ca0c6c431031a 0x3c42e681891292) (w 0x1dc44708b8d0a56 0x1e0c2cb83290136 0x63417387510f1a 0x10b20c6c591000e)))) (q (q (q (w 0x16ac275422781ce 0x18dc3448849055a 0x1e22156c48d0c22 0x89c3b043ab800e) (w 0x10b4063878b09fe 0x1d82216c48d0a8a 0x61c50882a503ba 0x23cc5dc87711682)) (q (w 0x15e44aa853d1326 0x1e2c2cb80cd0af6 0x1c059842d05ce 0xeac3a8854506a6) (w 0x123418140cd831a 0x3341d5818d0607 0x2cdc37c86e2819b 0x296c39d84050612))) (q (q (w 0x6342b780e112b2 0xc0c00380cd0f56 0x1c0c680cd0f56 0x66c0b68bb4819b) (w 0x211c16f83310422 0x245c29e88f31772 0x13bc2fe8597097a 0x1e443c581b901f6)) (q (w 0x17dc179898681f7 0x3ec3b087f10ece 0x1e2c15685fd09de 0x190c1d5848d019a) (w 0xeac23e879081f7 0x3ee07d800705ce 0x16242468689089d 0xb9407d418d961a))))) (q (q (q (q (w 0x1dc43df84e48337 0x66e07d819b0cd6 0x3ec0cd84bd108d 0x3363c680cd02aa) (w 0x33400382ad0551 0x2ea417340fb8756 0x61c3b88007044e 0xeaa0aac3ab01f6)) (q (w 0x22e0aa80fb0116 0x9fa07dc0af019d 0xaa20aac6670a16 0x22c0668007031a) (w 0x3c0d782ca800f 0x101418c874302aa 0x17a42f785f7080e 0x184407387f114b6))) (q (q (w 0x334003848d09e6 0xdd2003c3ab0116 0xf142d8408b907a 0x154c17c8a34819b) (w 0x61e084880282ab 0x140a0c6c4c7087d 0x312414b419b85f2 0x89e03b8c84835f)) (q (w 0x19da154c403087d 0xa5c35b82d9093e 0xb9e2f0843e855b 0x33a181c18b18bd) (w 0x2f5a198c697197a 0x15542de43758ac2 0x1a244d443ab8aee 0x10b62408ac8880f)))) (q (q (q (w 0x1e1a218cac5069d 0x11f63c2844f800e 0x10b227bc0550541 0x176c61b44ff8982) (w 0x142e19c843e8a07 0x142a290c2f913e5 0x1654494450b898a 0x17cc29c453d8642)) (q (w 0x166e310843f0aab 0xe022d5c61d170d 0x176c3f645bd8776 0xb9e2ed82e68b7f) (w 0x63231dc2e50fbd 0x17944cc418d8c3a 0x16fc40f865e8bcb 0x172c04f45bf8bca))) (q (q (w 0x193c2e28652813f 0x111423084d08b97 0x167433b44618882 0x151c53d45e5895a) (w 0x169c1a28b2a8a8f 0x20141c984348c9f 0x1e0c53687888727 0x18742638c988ca7)) (q (w 0x199c31b868c8cb3 0xb0c336465f8cca 0x97c08580c48ccb 0x17dc21f40c58816) (w 0x2cc3ba466d8bd6 0xc3c346a98eee 0x10aa35bc47d0d5f 0x1cac2c3442b87c2)))))) (q (q (q (q (q (w 0x18ac1b345878db6 0x132c1c0462b8c5a 0xc2c2c946c9899a 0x9e1c580268617) (w 0x172a2d5c4c70b55 0x1112366c42508d2 0x18940848b1b14e6 0x13f436646cf8806)) (q (w 0x131c20344fd85e6 0x1b362498ad6880f 0x1274333858916cd 0x1bb60648c8c8dc7) (w 0x137a378c3fd0831 0xd3a0a4c4d90292 0x12bc26c46f98776 0xbd42be87c68e03))) (q (q (w 0x149c19985248e1b 0x1c7e2368a388667 0x1cb623985fb1135 0x300a397c4c71199) (w 0x15f4324473585ca 0x11de23b870c8e77 0x22ea386c6150851 0x15243b647418c52)) (q (w 0xb0c0b680a08e8f 0x15ca050c60b0d72 0x6a629c852f0352 0x14be1ee84a109b1) (w 0x2b12305c4c51589 0x173c21c47538982 0x10b6344842c8ecf 0xe640c2802306d5)))) (q (q (q (w 0xdae42e850d0402 0x25da073c0e71505 0xf9c3ae47699182 0x1fec20b4005800a) (w 0xc8c38243e78c12 0x67e017819e8edb 0xf0605683c10149 0x111422d83c30e85)) (q (w 0x1dbe31084031486 0xf261e283c90881 0x1efe24c84870701 0x1f1e310834511d5) (w 0x122c3eec47f0701 0x13cc413419f833e 0x2e405f812e8fc7 0x117e22f81268fcb))) (q (q (w 0xb0418147e98272 0x4c415c81388fdb 0xae61c283068263 0x2bf2183c3d30911) (w 0x121c21343858982 0x1fbe0708c7a8913 0xae01580bd001d 0x47c213802512e5)) (q (w 0x56424787ef14fa 0x1fd60818444804b 0x109a1fac3bd07e9 0x1fee20784690eca) (w 0x2aaa40ec3151585 0x24240fc37d0926 0x874434422f845e 0x1ac210ec07707d2))))) (q (q (q (q (w 0x7a4548482780c2 0x7a62fe857b129e 0xc0a2bdc34b151d 0xb8c4e4483d849e) (w 0x8ec2e1484985ba 0x118c2fc484b8ac2 0x2e605c80bd0886 0x11743b780c10bf1)) (q (w 0x100c05c84270852 0x2e627986210c2a 0x2e205ec55d0ec5 0x2bb41a740b98016) (w 0xf2c11740c1949a 0xc7630a831c845f 0x203a1a7c62514cd 0x1f54334445d85ca))) (q (q (w 0x2712231c3bf0776 0xc74213476389de 0x6c430476f884a 0x17dc14984488fab) (w 0x149619085248527 0x13cc2b282290a69 0x16bc2d98621067e 0x16ce03783688b5f)) (q (w 0x29c2407c33f0881 0xdec58c485980ee 0x216e17a88b286f7 0x19c4430c3b106b9) (w 0xd7a433c4ad07a2 0xe419b4869866e 0x136219bc35d06c6 0x2aba43ac4ad07a2)))) (q (q (q (w 0x42c14e48778696 0x256a43cc62504be 0x39463b488581ca 0x1d962078764910f) (w 0x20ea292c5250881 0x1884221483b81c2 0x223e2458380911b 0x119a282c1ef0a09)) (q (w 0x313a05dc4230176 0x18f451e48918bf6 0x2cec1168856912b 0x207a44dc6370d02) (w 0x207e0ac800b01ba 0x254c069817f163d 0xa41d0831a9157 0x15dc35086d08743))) (q (q (w 0x7e410f46a185f2 0x1004370421f856e 0x180c38f48b387fe 0x188c1a58bd48e3f) (w 0x21ee204887a916b 0x24e245cc4970ccd 0x230612b88bb820a 0x230646086a7001d)) (q (w 0x188c08088ab05e1 0xbc2455c8c10c2e 0x22a612b88a912c6 0x22ae45580d31181) (w 0x35e06b80e9001d 0x230629c867b0541 0x1e12465c7430a19 0x5dc38d46af8d5e)))))))) (q (q (q (q (q (q (q (w 0x232a0a6c567029a 0xbe4437471b8c2a 0x20b612e882c90df 0x8e20fac2a503e9) (w 0x2a4a11cc33504d2 0x187439742698c2a 0x173448c86868e5f 0x86440248cb8c4e)) (q (w 0x130c21648cd899e 0x130e0ab866e885b 0x318a317c60f0c5d 0x10243a9466f8c0e) (w 0x1fd620587f48ea7 0x118a386c4030e19 0x184445c4463899a 0x233e3028c429173))) (q (q (w 0x2982206c49d0819 0x182429048d18aae 0x199630386648a43 0x1b8a11cc0410471) (w 0xbe41f346e38c6e 0x6a631181a887cf 0x16023b4c6030ed1 0x6e421545618ac2)) (q (w 0x29c11080908857 0xb3400140a7815a 0x6722c0c8d3059b 0x3c179836d0686) (w 0x31c06880dd104a 0x1f4001853b0b02 0x1062166c159059a 0x20121a1c4170faa)))) (q (q (q (w 0x15743cc451b8a36 0x1c0c029814c8b03 0x1faa0a6c4f31666 0xd240a680eb0642) (w 0x10bc29d859112e2 0x82a3eac003059a 0x2f430b817b01ae 0x25c42c882470492)) (q (w 0x6240d581a516b2 0x53407587d50a6a 0x25c41a484f30c36 0xc29d842f0b22) (w 0x240407540bd859a 0x14ec2c8842f0e06 0x16041a4897109e6 0x17620a6c0030166))) (q (q (w 0x12f41c9420b8dee 0x1604225814d0356 0xfe405985910692 0x2f40a6c0030a76) (w 0x7c442f40bd859a 0xb362fd82c31122 0x1c541b384790d55 0x16c435943938dae)) (q (w 0x1e1a0f1c1e103c6 0x16063c28479817a 0x13622c8c9e10381 0xa322d8c8050b6a) (w 0x2002153c2a7054a 0x16d631084f30aca 0x176630e84c71589 0x1e7a17fc51d05fd))))) (q (q (q (q (w 0x16ea37bc0b3000e 0x131427147038b0e 0x1bdc3d243eb87d6 0xebc1d888048def) (w 0xe2e1c5873a875f 0x2a1a1d8c10d1611 0x14aa38ac3e302a6 0xb9a295c2110432)) (q (w 0xc6438644318862 0x15340c987ca8e1b 0x1e963668a368e77 0x123e5c60110bd) (w 0x2ca428e823910b6 0xfe407b8b9b0466 0x17dc47f40058006 0xc3c1b54233910a))) (q (q (w 0x8e630a84f30df6 0xdae202847f0fe1 0xca425488fb04c1 0x38c06983b284c3) (w 0x1774517451d84ae 0xfec1fe81bc8df7 0x2c0a3eac41d0832 0x95c42647eb820e)) (q (w 0x188419f85548fe3 0x2e8c00745559006 0x2512400ca590fd6 0x27ca401c1030816) (w 0x260229fc5fd0a7e 0xbe420e86d10722 0x17f61f18c0a8723 0x25ea1bbc7eb06ed)))) (q (q (q (w 0x325c21a46d18dae 0x15dc38f89968fd7 0xc5e18b8424904b 0x3092218c5e10861) (w 0x1932426c34100f6 0x18a42fd86ab03ea 0xd142628b4283eb 0x6a433d844890bf)) (q (w 0xf4c36b41a98c46 0x1a3a33dc8cf0b76 0xbcc3b148858c6e 0x13641c4864891a7) (w 0x28cc294438988ea 0x175c1fb85d3051e 0x23561ee8c0e8a53 0x8e246dc57f1095))) (q (q (w 0x123c55242398aca 0x22561bf889491bb 0x1642027c3c7009d 0x182c1c043c78316) (w 0xd2c43145918ea6 0x186c31e86808c17 0x17842f488a88ea7 0xd7448585c090c7)) (q (w 0x238e43b800e91c3 0x3a133c26711c9 0x256461688e581aa 0x122c18b48e78806) (w 0x21de0838876862f 0x44e30c81130465 0x2c42119c2511079 0x132c44a483d84ae)))))) (q (q (q (q (q (w 0x133c1c48b30912b 0x23a631482cd0c02 0x168c0cb820f0435 0x86a2d1c2e3042e) (w 0x49440548eb936e 0x1b0a092c63d0996 0x115a478c2c10c5a 0xa3c14682a70422)) (q (w 0x23de234876891eb 0x11a432388550849 0x3d607a868690ab 0x2bbc19f85b3001d) (w 0xa3c108843c8b67 0x45a21ec2490fbe 0x18ea28fc51f14e2 0x132c57e48f981e2))) (q (q (w 0x122c40948fb8c3a 0x186454d88d89027 0x23f61268c1691b3 0x240e086810b001d) (w 0xf3619c84c50799 0x241e3d380bd0f41 0xa5a484c2f315e1 0x16c2485c047008a)) (q (w 0x16c623986ab0962 0x20623f4c7e9025d 0x84007490d8cde 0x143c10282548043) (w 0xefc1f942058f8a 0x1c84063885484ab 0x952390c16712fe 0xfc427542558736)))) (q (q (q (w 0x1c8c49c800e8737 0x38e12b80e301a6 0x238a3e2c8f71011 0x21544bf48099206) (w 0x180c3e8485582ce 0xec3c747d18aee 0x12843ac403b8166 0x15dc30189e88eb3)) (q (w 0x14cc3fb836e91c7 0x1ae448647f786da 0x2436083800e91ef 0x8ce14682330521) (w 0x1d82489c90d1485 0xb0c3f648d991b2 0x244c0818a428fdb 0x24664c487609227))) (q (q (w 0x1f42244c4050911 0x13f62bb889d09fa 0x1f5a3e8c9231285 0x2cdc51d489d893a) (w 0x247612783669237 0x14602280510fed 0x2a920adc15b0735 0x2cc3c3439b87e2)) (q (w 0xafc49043f18f0a 0x182452f86a10d76 0x215a2a9c55305f2 0x3152350c5a7099a) (w 0x125c1c044a18942 0x1b5c3a747f7890a 0xb0c142864a8daf 0x27421842858c0e))))) (q (q (q (q (w 0x131c04ec5dd05ce 0x192e2bb878a8863 0x56a3a7c3f915f1 0x13041c0415b8926) (w 0x184405d84269243 0x108a05dc639090a 0xf1442b44858e86 0x18e630e84cd0cd2)) (q (w 0x19a616c89b90fbd 0x213a1dcc3250771 0x5143ef484f81c2 0x1364493c4df0292) (w 0x2a8a495c3dd1253 0x13ec1a1492f8f7e 0xd0e1fc8c750c92 0xd0c2e882ff051d))) (q (q (w 0xec0028b290036 0x17ec23980030e9e 0x17742f78428800b 0xd0e19c8af285ff) (w 0x13ee2cf89d90b81 0x22fc05280490df1 0x211a027c04f010a 0x2d743b045d1893e)) (q (w 0x37e06f87608df3 0x3061bf84cb0181 0xc5a12dc25b0ec1 0x275c2e0431781ca) (w 0x151427249358b3e 0xe4c1ee88da89cb 0xf641b143939032 0x2d421c49398716)))) (q (q (q (w 0x1a5c29588b30416 0x31c41d5835906b6 0x275c10689350ac2 0x18a42fd85630b3e) (w 0x2d602f805b076e 0x1b6c398870b11f9 0xf642cb884b1392 0xe4c34b838b18e2)) (q (w 0x2d41b388910ac2 0xedc31485fb0ac6 0x1b5205ac05f00b6 0x23341ac88db01da) (w 0x2d41ff84b3086a 0xb3c3b040b580be 0x5d60ba87608417 0x1d82106c2790ec1))) (q (q (w 0xa043b0427984fa 0x9ee13d876084fb 0x1d8213fc27f0ec1 0x3a43b0427784ee) (w 0x34e069876081d3 0x1d82077c0ef0ec1 0x18643b042818c26 0xd6630b8760859f)) (q (w 0x1d820bcc1790ec1 0x9643b0425784ae 0xb26164876084b3 0x1d820bdc17b0ec1) (w 0x9940c2417f82fe 0xb5e13282d6830b 0x30a1adc89f0ec1 0x24943b040c384ca))))))) (q (q (q (q (q (q (w 0xb4616887608717 0x1d82165c2cb0ec1 0x24b43b0439391fe 0x10e64988760876f) (w 0x1d82259c5370ec1 0x2c443b0453795ba 0x185e1328b4a8c27 0x1d8230cc8210ec1)) (q (w 0x36c3b047319746 0x208649f876081b7 0x1d82353c6a70ec1 0x31cc3b0484b9142) (w 0x5ce0b98760913f 0x1d82178c2f10ec1 0xb143b0408d811a 0xaae1558760858b))) (q (q (w 0x1d82363c6c70ec1 0x99409840e781ce 0x7f613281fc8263 0x1d82450c8a90ec1) (w 0x22ac3b040d781ae 0xdae1b587609153 0x1d823f8c7f10ec1 0x99411c46fb8df6)) (q (w 0x99628e87608473 0x1d8228ec83d0ec1 0x20043b040e381c6 0x20f643187609003) (w 0x1d82089c1130ec1 0x211435645538aa6 0x8fc0e343018602 0x1b141f241c78abe)))) (q (q (q (w 0x1f242ff85510116 0x167c2ce86750b9a 0x165c199408b8cee 0xa5447b433389de) (w 0x18a42bb8be7119e 0x258214ac5510b06 0xeb413643e598b2 0x14f428843ad8196)) (q (w 0x17041b085df0312 0x714179815f0aea 0x71c49b83e10856 0xd4c11f8061122a) (w 0x1a0a030c1b90aba 0x71e30d8687110a 0x17b42f98a130a65 0x133432785a7105e))) (q (q (w 0x16543594533868a 0x964164827e8a7b 0x100c30a84848593 0xcfc57485b2890b) (w 0x166c0d986868b07 0x110419d85a70ad2 0x188421f85f30bde 0x100c4d941b3867e)) (q (w 0x3940fe85148677 0x7f621184250be6 0x2a2a2cdcaa311c9 0x176c2cd8341147e) (w 0xfb41848813101a 0x1bf419943098806 0x12dc29f85790dba 0x1d8c3dd4333897e))))) (q (q (q (q (w 0x3c083881087db 0x14fe1848aa301aa 0x176c2c887390849 0xc24201853f084e) (w 0x2bf405f84668af3 0x142c2bc83810982 0x14fc21385db0bba 0x1ec2184c4030612)) (q (w 0x119e3db87b90e82 0xcce1728333108d 0x1dfa1f6c3ed0f69 0x111a29fc77b0ec6) (w 0x122c23f83810206 0x2ecc01045798612 0xc3c55a802186d2 0x108401045918806))) (q (q (w 0xccc22e87b28043 0x10bc321853f07da 0xbcc2c8833b06a6 0x119c20182e70852) (w 0x3c02583cd0b2a 0x164401084290622 0x1f1c28582e70c4a 0x28dc19d8447098a)) (q (w 0x11a42018381166e 0xc24245847f091a 0x124451b40218af2 0x2ea43ce404b8902) (w 0xa2c2ea89ac8613 0xcce059878e8517 0x20f21e6c5af0d45 0x29021f6c34f0212)))) (q (q (q (w 0x9e2210c3210a46 0xa2a214c5db0bd6 0x5a404d428b8326 0xf9a0b4c28b05b2) (w 0x4f4146445d8ab6 0x3e4147413b8276 0x58465b413d8322 0x119e08381168323)) (q (w 0xfcc053448b80de 0x20c3eb837f06fa 0x55c005800901ba 0xb4c06f827a87e7) (w 0x85410c886a891b 0x18b42bb84528a47 0x114e36186c10b96 0x157c11a85230b81))) (q (q (w 0x156e12d827a8a7f 0x2ad22bcc0df023d 0x251c08d459181c2 0x145410380308b37) (w 0x1acc2cd40318302 0x21943f787888303 0xc841fb87910f0e 0x18542f980310302)) (q (w 0xcf41e18967001e 0x21641878369078a 0xc62f7840315c2 0xd44029841f0235) (w 0xda41b885650806 0x2b840188859061e 0x1e42018c30f050e 0x25743fc85970cfa)))))) (q (q (q (q (q (w 0xd4c3fe878d0d1e 0xf3c2f785e909ea 0xef41f483bf166e 0x185418785f310ba) (w 0xe5c1c083bb0472 0x1cf20c0c031080a 0x5840b285d513aa 0x60a103c26d04e2)) (q (w 0x6041434183846a 0xe642de4181861e 0x18542b587ff06da 0x216420285f3061e) (w 0x16f211cc03115c2 0xa1e2f9836d0c5e 0x1fdc1cc81fd1171 0x10142f786150702))) (q (q (w 0x18540fe8666867b 0x1d220fec5ef0936 0x15d400387550376 0x14ec19e83e903fa) (w 0x100c1878181050e 0x101401883cf10b2 0x9d20c0c23915c2 0x1d5c3d587af12ba)) (q (w 0x6ec62887908377 0x6ee3c38469079e 0x19f43c380070d1d 0xef41b685650376) (w 0xe041df83e90776 0x8e40c08537072e 0x100c42c8031166e 0xc3c2f485ef080a)))) (q (q (q (w 0xfa44d8403195c2 0xc601885908303 0x28620ddc05309ed 0x17ec32441fd8bce) (w 0x1ae03581808473 0x166419788df0869 0x19e404a4181894e 0xcc63740958c6e)) (q (w 0x9d601c869e8067 0x1382143c5230ce5 0xfdc20d430f966e 0x20c0748138867b) (w 0xdc616c87de86a3 0x1c921cbcb53082d 0x19c23343bb87ba 0xef61fe8c5a80cf))) (q (q (w 0xfa617a83d706b9 0x101625b84bf06f1 0x1894205810b0891 0x21ac01e87de8217) (w 0xe40658c3a807b 0x10744c1833707fa 0x183417a885b07d2 0x1bb43ea433787ba)) (q (w 0xc4c57443e98c1a 0xf74183441f801e 0xc060658300860f 0x189c2e68a650ccd) (w 0x7ce0f98504886b 0x12233cc3107cd 0xec5d587c3094e 0x10b418740058666))))) (q (q (q (q (w 0x21ea187c4c70d12 0x1b7a216cae50186 0xf45e2449b877e 0x141616d87e089ef) (w 0xe8e33083a30cc5 0xcca143c2e3050d 0x2343a842b38566 0x81c4c68bca811b)) (q (w 0x1754125824d02ca 0x81e2a7827104da 0x148216bc2b705ad 0x4c13a45218a82) (w 0x14d2009c36306ba 0x8e213ac531069a 0x1dda1a6c3730b9e 0xdce3bc8775017a))) (q (q (w 0xbba29bc33f0319 0x7543a845418b52 0x153e2a987a883ab 0xda218fc31f0685) (w 0x9ea1a1c39f0732 0x1d422a9c5df0bea 0x17dc13d417b82f6 0x96c13c45918bc2)) (q (w 0x34c2ad459b81a6 0x167e08488208ab7 0x1a1a033c0df00cd 0x164422245b3949e) (w 0x1646083811b0092 0x95c1d9883d0891 0x16f60838009001a 0x9ea2e0c74f0665)))) (q (q (q (w 0xdca13dc5dd0be2 0x8c00743739202 0xa011ca7d023e 0x1b43a845df8abe) (w 0x179e12b88ba80db 0x1d42012c0e10049 0x2bbc00741d183a2 0xae421986e08bd3)) (q (w 0x14fc37988b707a6 0x59c0b186910fda 0x100412480ff02ca 0xd7a15cc2c107fe) (w 0x17c00d89390eda 0x201c1e380cf0db2 0xffc3ad82c10572 0x158c30085cf0802))) (q (q (w 0xae6124866501fe 0x1cda1e3c2a51421 0xbe42e3841308ce 0x2ec51b43ff9356) (w 0x2ee1a08403159a 0x3ee01e801901f5 0x82c04287e50fd1 0x35c09c420b83c2)) (q (w 0x1ddc00386a881af 0x10061be889c8683 0x1482219c62515f5 0x17ac14943918722) (w 0x119e0ab8a888527 0x315a2f5c61d1129 0x186c35045ed8c0e 0x30630e80c08bf7))))))))) (q (q (q (q (q (q (q (q (w 0x6ca1cdc4930735 0xa0424641b3899a 0x60e2a48182891b 0x21ba249c2cf0ff5) (w 0x183418045498aae 0x2762ed809c8603 0x9d2218c61d0861 0x181423b42758c36)) (q (w 0x10d62e2843488ef 0x1f120b1c16502c5 0x9043a841658e42 0x5d60ba87508483) (w 0x1d422abc5670ea1 0x15a43a845678ad6 0x1e603c87508ad3 0x1d4203ec07d0ea1))) (q (q (w 0x1a43a8407580ea 0x5e60bc875080d3 0x1d420e5c1cb0ea1 0x68c3a841a18342) (w 0x6960d287508347 0x1d420d5c1ab0ea1 0x5f43a8417782ee 0x7260e4875082fb)) (q (w 0x1d420d3c1a70ea1 0x7343a841cf839e 0x74e0e98750839b 0x6120dac1b90369) (w 0x6e42b941858372 0x15c60dc85708ad7 0x1fa2b7c1b90add 0x644448407f8372)))) (q (q (q (w 0x11b44ce41918586 0xd640bd85128373 0x143410081848ae7 0x1f41b645c58a26) (w 0x1e0c018878486db 0x148c1aa45db8f16 0x181612b80e686ab 0x9bc0ee85d703d9)) (q (w 0x18362ff86f083bb 0x189e03a8879001d 0x3002316c07d03a1 0x69c007462f8c4a) (w 0x1a860d38a288cc3 0x1b40e58aff001d 0x10c05441cb80ea 0x48c08e4043815a))) (q (q (w 0x2d436940a99812 0x17d43b540ad8002 0x3c414b829d05b2 0x2d631188c30e2e) (w 0x1aa6054806d001d 0x3b2356c4bd0169 0x1ae436a86cb015a 0x1adc3c78629119a)) (q (w 0x157421784bd05be 0x402f86d2815b 0x1ab216fc6cb01da 0x1dc2056c283015a) (w 0x19ac0a680ad122e 0x2b61ca878d0f06 0x1f020a6c01902e1 0xe5617287df117a))))) (q (q (q (q (w 0x14920b2c57702c9 0x1496078849f0b9a 0xb943ef88470ce6 0x43414b46ad8b2e) (w 0x2aec0d746c3834e 0x6be31284031516 0x308a362c0790239 0x42408e8119162e)) (q (w 0x1f4451d800e8da7 0x159427985af077e 0x159619f86210d46 0x24bc52684870249) (w 0x20dc09941258676 0x15640b245af857e 0x208c17681b48d47 0x3c577825f10f2))) (q (q (w 0x46c03b807d00de 0x230422046dd8212 0x61c19f85f70be6 0x18ba36fc1090c3a) (w 0xc5421246e19186 0x4240d743158932 0x126616c8a06835f 0x16542ea89f113a5)) (q (w 0x17560c9809b135a 0x3212378c1790a39 0x31c27e46f380ea 0x29d454546fd929a) (w 0x13cc0be88ac8e2f 0x624512417d8aae 0x165c4a582ad093e 0xc7618e8424855b)))) (q (q (q (w 0x4240c388c3107d 0x1a8640586a0830f 0xe2a390caef0ac9 0x305405447258632) (w 0xf0e1e18c488153 0x1ce6074817904ed 0x2a2a38bc4030e2d 0x189a022c0450092)) (q (w 0xb3c17847499186 0x96c0bd827885e3 0x74212dc2cf0966 0x74a0dbc1d5036e) (w 0xa7614b829d105a 0x97414b81a103c9 0x21c2259c9631066 0x85611a83ab042a))) (q (q (w 0x7600e801b100d 0x201c56582c102c5 0x1c4e16087128757 0x1d3e46d86e50b75) (w 0x2c42be80270471 0x230c2ab87e2804f 0xa7614e81d08473 0xa6614c821f039d)) (q (w 0x181c2c2816d0a01 0x23bc1e18bdc82db 0x1b403a8627001e 0x210c15b83a28787) (w 0x64c44c42b785de 0x102c02b841e8747 0x1244240838080af 0x99613283ec883f)))))) (q (q (q (q (q (w 0xe044b483991629 0x19641a784ff09c2 0x17ec20f889b0bc2 0xada1ccc4c70c3a) (w 0x8b431b8b5700ae 0x107c1e5863908c6 0x12c26382e70b56 0xe8a025c659061e)) (q (w 0x15e172828b0842 0xa2e39c855b001d 0x187426385d915ed 0x7940bb858c856f) (w 0x177431f83810b52 0x13cc34087530d06 0x109c55f87dc85cf 0x1cd43bf40db81b6))) (q (q (w 0x292187c7bb0f6e 0x1fe411880ab04aa 0x199a055c5951692 0x112212ac46910da) (w 0xfdc12083a3809e 0x136420c8745093e 0x1e0c12a83dd0bfa 0x77c31b861d0f0a)) (q (w 0x31c3c486010966 0x12cc0e581150b16 0x183c30e87710212 0xaaa0e5c68f0ada) (w 0x1a3c2b681cb02f6 0x19e40c4891e8397 0x17cc27686eb0c5e 0xf2e084861d0bea)))) (q (q (q (w 0x183c2c581770a1d 0x108603a800e87db 0x8040ea446380da 0x2cd41c841fb83f6) (w 0x29241968b2f02de 0x54c54f85fd106a 0x1d1444088a50a42 0x98c3c287830f16)) (q (w 0xd2408484b307da 0x134052416f8c02 0x7540e981ff0782 0x1e22052c0790482) (w 0x42425980a502de 0x1a3c1a483cb0396 0x2c72052c78d0ee2 0x54413184df05aa))) (q (q (w 0x18dc0ab858b0c1e 0x5be08484b30d1e 0x72e3c182551105 0x5be2b6816f0f11) (w 0x229424f85e11461 0x1e2c32981cb07ba 0x187431b87850f06 0xd241e583ed03be)) (q (w 0x42425981fb0d1e 0xf0c0a8816f0f12 0x1adc3b880a50f1a 0x2282052c68f0692) (w 0x1aa2069c10101a6 0x19820b7c2570726 0x34c450889f01d2 0x5e413c41cb8c3e))))) (q (q (q (q (w 0x414088800f03ff 0x187c069816f0396 0x294140877104ae 0x1a40e640a58d1e) (w 0x4343f84069834e 0xf14606410d834e 0x11a442b89a91136 0x187432984df093e)) (q (w 0xe020b7c78307ba 0x1e412080850782 0x5440a98745081a 0x7840ef85eb02de) (w 0x2943b881090966 0x13341e4885682df 0x77c0f0840d0702 0x5bc3bc81090966))) (q (q (w 0x1adc052861d0bd6 0x1a400740a58692 0x904233804f0216 0x54c5af8745093e) (w 0x1e2c26f817702a2 0x1e0c239815507ba 0x424259878f0f0a 0x13e3c480a50ee2)) (q (w 0x13e02783490d5d 0x1a63ba80030eed 0x4e06484150025 0x1a7c0de80151305) (w 0x23d407c80f3014b 0x29bc009894d100e 0x92426f89a31496 0x16641bc410b87ba)))) (q (q (q (w 0x11ac238801318d2 0x50c16d8149087a 0x253406483ad07ba 0x5de2cc83b882df) (w 0x51459a84d914de 0x5bc3ef803d0282 0x32220b7c3dd129a 0xb8437341cb83d6)) (q (w 0x29453741eb85b6 0x4c45340a588d6 0x5dc53781bd014a 0x51407984d908d6) (w 0x7ac3ef803d0282 0xf74085816f0396 0x1e143c687830283 0x5be1a4804f0c82))) (q (q (w 0x11cc1ee892716bd 0x1e140f5c783037b 0x13e027816f0f1e 0x541fd830706c5) (w 0x74403841d0836 0x1e2200ac6010196 0x1bec33e404f809e 0x5ec290878a82df)) (q (w 0xb4c33382ab0aea 0xa2a100c28108d2 0x5443a282d300ce 0xa0410084df0bfa) (w 0x5ba033c3dd0c6e 0x5ec03c80ab01be 0x1e2c24f81510e8a 0x212c5af84df0bfa))))))) (q (q (q (q (q (q (w 0x19c347878f08e6 0x1e0c30e83dd0f1a 0x13c1a487850d5e 0x293c21f404f8f12) (w 0x1a0434185ef15aa 0xf4438040678c3a 0x274655889a8403 0x1e3c263861d0d12)) (q (w 0x27602784d30b02 0x6641d4833108a5 0x22dc3ef83810422 0x45c00780f1103e) (w 0x253406380c917ca 0x92423183ad0f96 0x163c33d86be8483 0x11bc323801d02e2))) (q (q (w 0x31c20c841b100e 0x17fc4a2811707ee 0x11dc401846318ce 0x201a00ec2c10586) (w 0x1b5435f86ed02e2 0x8440cc80110d36 0x41c45b87df001e 0xb0c160801d01e2)) (q (w 0x2c043b881590482 0x200c0608c6708c6 0x2742c0878d098e 0x139a00ec349009e) (w 0x101c2d58495077e 0xba204ec4c70d12 0x743c14171831e 0x2f94210811e803b)))) (q (q (q (w 0x47e40180df02b2 0x1e1c02784c7003a 0x47a00ec04f017a 0x743c2404f898e) (w 0x47e20f889a803b 0x42400784631835 0x8462ca89d2831f 0x34406e86a1001d)) (q (w 0x1dc400e86dd0483 0x9e63fa800e84c7 0x17841c083430cbd 0x202c2208445099a) (w 0x374095812d11f6 0x4ae30e811101a2 0x274c40c859518d1 0x1f7c16c82e105b6))) (q (q (w 0x18dc095811b01e2 0x12bc1f184730f1e 0x26144d185fd093e 0x55c0a881db0e8a) (w 0x7403e812b86ee 0x98e0ce878904c6 0x12a145c3d51399 0xff405b404b8d12)) (q (w 0x202c0908011087a 0xe144768ae701e2 0x187455683810812 0xfdc28541218492) (w 0x48423484830832 0x18044a687130586 0x48626386cd0c3a 0x1b0465e8c971195))))) (q (q (q (q (w 0x10f437686b90afe 0x22dc16c82db0332 0x32c08c80f10fbe 0x92409080c70192) (w 0x1e3c0ac8b010ee2 0x131c30e819d0096 0x98c401807d0f1a 0x145a090c785003a)) (q (w 0x1514357419987fa 0x3a090c1210f1a 0xb4c36387390b22 0x98e3c7861d01be) (w 0x20042fe81570e89 0x743c4826308e6 0x1cb2131c6af0242 0x9945ab4307818e))) (q (q (w 0x15e2132c4c70c3a 0xd6a1a1c07d02b2 0x5ec04682990342 0x98a0d0c2570ace) (w 0x98e090801d0686 0xb140e881a3036d 0x190c0bd853b00fa 0xa6430f81a08533)) (q (w 0x98c090801d0c86 0x1540db401d8f0a 0x42c3c1405583a2 0xff407980b68243) (w 0x18c35286950192 0x260c09d81530072 0x1e2c00a83dd1146 0x92409087831102)))) (q (q (q (w 0x14ec2ab806383d6 0x8ba05bc7710f12 0x13429885350696 0x1d1403c88c6809b) (w 0x1e0c0de810b02a6 0x183c0d282548243 0x1e3c2ba85310c6e 0x6f449485c30b2a)) (q (w 0x8c43c183dd17ae 0x193c30d804d0242 0xcdc394412189e6 0x2dc09087708277) (w 0x15743c140b7803a 0x25c403140b7816e 0x18e3c48771016e 0x2de3c1855d0d5d))) (q (q (w 0x1d2414e406380c6 0x13cc45a88c30212 0x309c0d441218aae 0xa5c41f85f50f16) (w 0xf74084862f0242 0x230c30d87830f12 0xa72031c01d00c6 0x1f8c13a892300a6)) (q (w 0x230c30d84f30aae 0x18e03180b68343 0x214a0d4c6890731 0x244c401846302b2) (w 0x1604031801d098e 0xc4c2f4406380c6 0x6ac19f856906da 0x20ac1c041eb8b6a)))))) (q (q (q (q (q (w 0x15a403e8a4d0366 0x74031822f867e 0x7dc419844c84c7 0x15a403e862d03a6) (w 0x29e43b842999186 0x98c3c487870532 0x3a131c01d00c6 0x24cc48d840b00a2)) (q (w 0x16045db833f0a6e 0x74031856904c6 0x21ac0a1810a80a3 0x3a031c249051e) (w 0x9640ba81c90c16 0x1b1c15587390aa6 0x7416980df091a 0x16a45fd41c980a2))) (q (q (w 0x9640ba800f03ca 0x1b1c15587390aa6 0x186c16980df091a 0x14400e878f0392) (w 0x1dcc425877a82eb 0x95c37041c98ef2 0xe7c575827684c7 0xd642878513005a)) (q (w 0xb16279855702f6 0x72632082630392 0x98e3c181550f15 0x5d402881c90039) (w 0x15d4179834c8393 0x5ec1ac850f0a26 0x8bc0e4431389e6 0xbe447041c9803a)))) (q (q (q (w 0x96410642f987ba 0xc4e2ab8312841b 0xd0e23981550f16 0x741a1822f0f05) (w 0x1d4a1a1c17500a2 0x77c0f084cb05de 0x193c1cf85930702 0x5ec1ac850f0ae6)) (q (w 0x14400e84f30aae 0x5d4320868f0506 0x1443c9854f0392 0x74117834302ea) (w 0x5d4199878682eb 0xc4c4b780688393 0x2eac3ac8004845f 0x1e8c2e0803b0036))) (q (q (w 0xc1c0b940058bfe 0xc4c00284730aee 0xa64117835308e6 0x740e48473016e) (w 0x163c4817500a2 0x1a24140838f023d 0x13a00dc4c70c36 0x12027c00500a2)) (q (w 0x163c2804f08f2 0x1aca027c39f15d5 0x1460ef82ed09f2 0x208c4e980cd0525) (w 0x7dc1d140cd852e 0xc6c2e285110be6 0x20cc2c58667093a 0x18dc028886d019a))))) (q (q (q (q (w 0x9c2028c60f0c3a 0xa94395811f8026 0x5240b88cbb0496 0x1ad42dd8c690306) (w 0x1a1c3c1859507ba 0x18dc32085ff0cd6 0x47a0bac2d90abe 0x5c4537824b054a)) (q (w 0x51c0c1814902ee 0x17fc3c1865307ba 0x1bbc537411f8abe 0x75c0a4817705d2) (w 0x47c1ee814703b2 0x5d424f87830ca6 0x16ea08fc61d0cd6 0x18dc2ba858b0a7a))) (q (q (w 0x2ac20a8b74828f 0x77c15f86b304e2 0x17fc23482550cbe 0x2ae3c183dd0c6e) (w 0xad40af85cf072d 0x10720b8c24b04de 0x3320bac2731212 0x42430e86870b5a)) (q (w 0x117c0058050819b 0x3344198085025e 0x199c0a78175018e 0x136409f8171057e) (w 0xa8c12580ab09be 0x183c08485710c6e 0x1d140ab83dd028e 0x157c35a878b00c2)))) (q (q (q (w 0x1e0c30e85ff000a 0x2ae196854280a3 0x1b5437686e7040d 0xf740c180ab00a2) (w 0x19042ff87830ee2 0x31a2028c005023e 0x1441ee81e70a7a 0x157c31b87830ee2)) (q (w 0x1a641ae4051800a 0x4c20a80a50e56 0x92c103826f0192 0x29605583dd03b2) (w 0x29ba066c58f0e05 0x31a413685990026 0xafc05280cd02c2 0x11ac30785890cbe))) (q (q (w 0x53c0c184d90f16 0xe0c3c183dd0d6a 0x127c26684cb0702 0x157c32085ff00a2) (w 0x8a46644051800a 0x4dc16a886d0d66 0x49c0a78b250112 0x3c51b833903c6)) (q (w 0x11045ee830d0bee 0x42447d8637069e 0xfbc2b7836e8113 0x1d1403d884d0ca2) (w 0x127c2668a9f0702 0x1dc408488fb0112 0x1463c68051000a 0x157c3c686410281)))))))) (q (q (q (q (q (q (q (w 0x4ac03d87448113 0x157c0a58a9f014b 0x20c40448783000a 0x1e1c028878d1806) (w 0x1c22028c0050166 0x2ac10084a507d2 0x2262398b5f08ee 0x111406383f70609)) (q (w 0x2243c1884d10a2 0x4242fe874502ae 0x1dc43c7861d08e6 0x177c028878d0f0e) (w 0x5844034051800a 0x136c5378819166a 0x52c14589851346 0x20c416d82e10286))) (q (q (w 0x1e34124813d1806 0x1752028c051000a 0x110c22085ef0642 0x32430640898c3a) (w 0x14602887888167 0x12c218822d08a9 0x18743448b870cb2 0xe6c1c3404b898e)) (q (w 0x1843a58467019b 0x15c43cc86b50f66 0x202c40f8a36823f 0x17842f98409023e) (w 0x1dfc5ab834f0212 0x12c40184c70c3a 0x6d208fc051000a 0x6ec3438b6f0452)))) (q (q (q (w 0x3740668744826f 0x15c43c1820500c2 0x49c0ac878b0f4a 0x102409b82eb1066) (w 0x17bc2f085f70be6 0x1dc45ab834f0212 0x12c40184c70c3a 0x1408f8c4d00a2)) (q (w 0x33607880888097 0x144263804b1062 0x1e1c3c680050a9a 0x31b2025c051017a) (w 0x8d41b3862b0582 0x16c4498041038a 0x1c2439983e906ae 0x524252813f0e0a))) (q (q (w 0x137c5af84770402 0x1cda020c55f07ba 0x4ea028c78b1102 0x95426c8201094a) (w 0x15d41ee84f50c1e 0x62427682f8823f 0x1e2c0b388730336 0x1acc17681e7023e)) (q (w 0xdd42e18595038e 0xf7431b861b0a32 0x47c2dd41378f12 0x18dc28c85950b52) (w 0xcdc3f9413b87ba 0x136410085a5094a 0xbb408f82550b76 0x183c0a3813b038e))))) (q (q (q (q (w 0xf7431b85190cd6 0x134463411f8f12 0x14cc1b184ed00b2 0x15ac44081670336) (w 0x257411d811f0f16 0x186c09b8231046a 0x10bc002855f0096 0x1dc43c1878907ba)) (q (w 0x12c3b88109101e 0x9c40638400809b 0x291208fc24704be 0x6b414f413782ae) (w 0x13645c9809504aa 0xf74279860f0b12 0x127c31b878300a2 0x1b7c0d88b2480a3))) (q (q (w 0x21c08f805110a2 0x4240ed814f0e8a 0x13342658381093e 0x78412e8cc880a3) (w 0x2c9409a81b10cfe 0x1d1409b808701a2 0x76c0a78051057e 0x157c02585ff153e)) (q (w 0xe0424f8109000a 0x1343c484cd0996 0x102026c78f0ee2 0x203c3c1878908e6) (w 0x10608485190cd6 0xd82028c6ed0e79 0x47e1e9805b064e 0x1ec36f81b1014d)))) (q (q (q (w 0x5443c18745010e 0x136426d83cf07c6 0xe043c4847316be 0x10424f84cd0996) (w 0x140258771009a 0x9bc20a80808083 0x13612485ff129a 0x1d342e4834b001d)) (q (w 0x23c09b40818702 0x119c040837d010e 0xea407886370e8a 0xa9c07986970e12) (w 0xafc0e586e70546 0x11a42358471009a 0x5440a989290a7e 0x5408583dd00c6))) (q (q (w 0x9242af813d0096 0x4aa047c041000a 0x23c3c18aef10b2 0x104002855f0096) (w 0xe0431e8080811f 0x23e047878e8103 0x94a052c0a50f05 0x1a7c1ea83db104a)) (q (w 0x92409e81bd1252 0x42e23980b30132 0x23e0028041011e 0x104c36a870b0411) (w 0x17fc4a68051166a 0x1c1c0cc86968257 0x4ac16086450daa 0x8d417080928257)))))) (q (q (q (q (q (w 0x24e124818b0a46 0x2cc34b88f10da9 0x59c20a86ba826b 0x24c09a812b13de) (w 0x157c3328099027a 0x23c3c4412b8492 0x2aa4208835c811f 0x84a09dc70f0d32)) (q (w 0x22942b5819b0642 0x1c2409d84f502ce 0x1a4434b869d0e4e 0x72c37382a701e6) (w 0x24a40c4804d08d6 0x17fc1a983dd00c6 0x157c09e80990a32 0x294026c0930492))) (q (q (w 0x157c025861b153e 0xe0c24f8041000a 0x23c26684cb0702 0x1e2400280410216) (w 0x23ec40f83808083 0x4ac3b8885f0212 0x244c28c80050f1e 0x104263804b0352)) (q (w 0x10600285df0f0e 0x7940e0815f0591 0x1722025c189044a 0xe043a68351121a) (w 0x55c3718637029e 0x18e169828101be 0xa445ed82d90421 0x18dc066808f8326)))) (q (q (q (w 0x1b8a052c78d0abe 0xa0416980df03b6 0x294066c49f0d92 0x104002878f1446) (w 0x42407188a0814b 0x2ebc11a899e81c7 0x26144d188170e0a 0x28840a7410b8516)) (q (w 0x71c33388430096 0x2f5c2e185950aea 0xf7414086370c3a 0x11c42ca87028097) (w 0xb6416d814913a6 0x53c1a880808257 0x95426c408185a6 0x9fc1488509028a))) (q (q (w 0x14e42fb8189044a 0xd1432781c70892 0x8ec09580810b4e 0x1b8c085804b046a) (w 0x13cc215874502ae 0x157c31b866b09ea 0x38c3b88519000a 0xb4c30e8281014a)) (q (w 0x1e241ee80df0f1e 0x17cc32740818082 0xc843a2844900c6 0x15ac44088a507be) (w 0x1e3c30e80810f16 0xf7405280050abe 0x20602087890f06 0x8d411d812b0465))))) (q (q (q (q (w 0x18dc27a84f30096 0x38c3b880050abe 0xb4c30e8281014a 0x1e0c1ee80df0f1e) (w 0x4407880410f12 0x2040818107001e 0x71c15d8a508097 0x20c1bf85a7025e)) (q (w 0xc843a2806302ae 0x1e2c44088a507be 0x40c083800f0096 0x157c3c183dd0102) (w 0xb4c0528789000a 0x12e02080df0f1e 0x12c19f866d0919 0x12e05280410f1e))) (q (q (w 0x6cc52680730701 0x12a031c33f1226 0x12e020878f019a 0x3a040c48b014d) (w 0x1b745ee830d01d2 0x6d406f85bc814b 0x1dc42cf8109113e 0x2fac5cc40cd8c3a)) (q (w 0x16dc04f40e3973e 0xe45ed828f0d62 0xc1450280e3007e 0x3340c981690a52) (w 0x1874020878d0d1e 0x11cc32080050abe 0x52461540398096 0x1ec040403f89b2)))) (q (q (q (w 0x2d7c26c8783079e 0x54c3a280df010e 0x136c0a8849f08e6 0xe424f84cd0d92) (w 0xe602584730082 0x20645480a504c5 0xf8c3c180630e89 0x12c23984df07ba)) (q (w 0x16e41f240638072 0xf74239872d083a 0x2043b840a58abe 0xc141fd80a48103) (w 0x247432440a587aa 0x12bc4af828d175a 0x514252803f0292 0x17fc2af861d09b2))) (q (q (w 0xa405340cd88e6 0x1ec24589130366 0x1e0c3a280c70b06 0xf3c1ee83e3014a) (w 0x1043478081019a 0xe40258641000a 0x27a031c06302a2 0x2eb4146824f06ce)) (q (w 0x52425284af028a 0x17a201fc4d9007e 0x1d1419f848b00e6 0xf8c05280c70f06) (w 0x28540a88b5f09b2 0x18c364849f08e6 0x1e2402580050072 0x281c2a0867c8073))))))) (q (q (q (q (q (w 0x1dc2025c5f104b2 0x18e020803904ca 0x169c31f82bb13a5 0x35c097848308be) (w 0x1ce0418009098e 0x17bc31e87c70701 0x16a411589d28103 0x1c4041807306b6)) (q (w 0x2040748803098e 0x6cc1c04073903e 0x6c04e409f976e 0x1e3441387828037) (w 0x884121409d847e 0x82c5df83c11192 0x1d1404480710106 0x3041c0809d0f1a))) (q (q (w 0x2f94007881f0abe 0x1c640184c701be 0x23c19085ef0319 0x3c43c684c70e76) (w 0x37c2af80710a3e 0x18432540719006 0x1d1404f8783126e 0x1874038807312ba)) (q (w 0x6c3c7800500c6 0x37c5f2800f103e 0xe440184c70082 0xb200dc03902b2) (w 0x6c3c3402d876e 0x163c280050bbe 0xcd44948647192d 0xae437f89970f96)))) (q (q (q (w 0x10dc36a86db02c6 0x1d644188c210eba 0x3f425580930a0a 0x92433280ff0abe) (w 0xe6084827c8037 0x772020c2490cc9 0x164446c406382ce 0x1c630c87650cba)) (q (w 0x18741548ac50b65 0xafc45c40738806 0x108c063839f129a 0x20e3088497157e) (w 0x110c03980f106e1 0x100c30e80830d92 0x1dc40388637000a 0x1c6002861d0d1e))) (q (q (w 0x100c30e866900cd 0x40c3eb4067800a 0x1ce0708087022e 0x5443a280790f7e) (w 0x194c3c48783167e 0x19c24f86c9099a 0x1dc403880050182 0xf14501816e810f)) (q (w 0x1b241c082a9158a 0x18643b2839d04b6 0x30403880870716 0x1c600284030c3a) (w 0x2b3436480bb0551 0x307c40540878c3a 0x17ac42783808113 0x1c419d80870d1e))))) (q (q (q (q (w 0x4245694071800a 0x1c430e80050d9e 0x23e58d8004810f 0x1f411380890889) (w 0x1c404384030212 0x1e2a038c61d000a 0xbfc17983190ec6 0x1dc43ef82d913a6)) (q (w 0x1b3c4018967001e 0x3c42ec878d0f1e 0xadc1e28b870e5e 0x187400282a90806) (w 0x22637c8004810f 0x24e481825703fd 0x22603880870111 0x224002802100e1))) (q (q (w 0x2b043fb8a948113 0x27630884031226 0x281a04fc0050112 0x225c16c82f305fe) (w 0x1e0c00287710fbe 0xc8407280f10f12 0x187415489130886 0x1404489dd0806)) (q (w 0x162438d409f813e 0x9a406188410702 0x29627986370fee 0x100c3ef80f10fcd) (w 0x1a3c17382d9000a 0x25c4279864f014a 0x187404f853b01d6 0x1404489dd0806)))) (w 0xb640c480f4813f 0x112407887df116e 0x100c30e85a7068a 0xa5800a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,2089172),(3,16980287575),(9,1012666387638228292889693560853),(10,37480537713666940194955269),(11,257522661221307970811783872528),(13,37782510923166812123602985),(14,140203169316904),(16,123709488275657),(17,90720447922322),(18,16376406229),(19,170161456296998403262341201720192081969196),(21,98417364869254),(22,4949482416688061493138746183426100),(24,15369674953),(25,40805009809018841502908455),(26,76775866388575340004229286),(27,727940178934492593807220351012),(28,1108003718585311284),(29,53332153114644),(30,34088551882759),(31,37782769222624240055279649),(32,562980193548214313),(33,7674638256168252833927),(34,1108003720128438407),(37,42540468503562376370022581149801799732),(38,40878446414043055957848768089306865705),(39,138554371514557),(40,8052403840430714881346622436982788),(42,70126183936238790938525736),(43,67103315660577948496748585),(48,1108011407313805329),(49,19275915559570245102448044143702089769),(50,391858251249393671),(51,633902377621617324592831324213),(52,963886880704495670),(53,932355636938809479),(54,9195020328),(56,1148544363850817576),(57,544759511675795649372053708936),(58,9195003944),(60,9731907624),(62,13490004008),(63,7379346223155702169641),(64,9408970008107035582668),(65,76473782422044333184573493),(67,77077507516138492660351029),(68,1148544363716599848),(69,314467298823825115768303337525),(70,1031427681042202664),(71,140202632470711),(73,73752407920685829633507368),(74,77078356151934826311049399),(75,69827377356839),(76,382836208453361669),(77,4058752127206894788649),(78,9408979015306088997077),(79,77077286141694958757126184),(80,68726255165485),(82,77077544396111992368586805),(83,62871743399174749788635270),(84,117110270591112),(85,463924092832391175),(86,109959686316085),(88,27203708975712865108738092),(89,50583239565331),(90,8523219990610918957096),(91,14363033800),(92,8523427206779434082451),(93,9335052418626105188551),(94,15100207189),(98,968374535534575763),(103,378313914779222020),(105,1108019661033857076),(108,117111747322003),(109,73752776990707732131659828),(111,1220660),(115,117110606282804),(117,109963377451062),(118,1787980734951661572),(119,117107988668468),(125,25389729855899471699959829),(127,391843407506776071),(134,968374534258720808),(137,959349742952816692),(143,468417796855111687),(144,9076838541687533264936),(145,100615448576132),(146,1148538315932868809),(152,76170443977821176980406325),(154,309512818251381413798393987076),(155,990904630581035153),(158,30239925542919),(160,307040565614550463615691317301),(166,10773348923201055662101),(170,563005485268770889),(173,140752589529233),(177,215419098289421144135301373970),(178,7858875982535073374249),(182,4612154448320548741165),(185,666601471106318388),(188,90718635196456),(189,125905154768936),(190,1040457422299242536),(191,125905692565556),(192,468430992605634639),(193,56630217924649),(194,774709854475821097),(195,1040449724912951336),(199,7932924198397645209640),(200,38388006927186405009727496),(206,1884265),(207,1013427027972497541),(208,77077544427636639535652904),(209,96218475716648),(210,127005338427432),(211,100616522227752),(213,127004801294376),(215,8486470664937690087607),(219,70126183859667699789512744),(220,68725987041312),(229,57179973853229),(230,792724804889280552),(231,1044931881714614312),(232,1044926384022028328),(233,1044931881714384936),(234,1044931881580167208),(244,69825901404205),(245,1040457422434017320),(246,3837314625581896466439),(249,4280113054991763611693),(250,4686035995257410584622),(253,1067480666646577192),(254,1148548762098712766),(262,1098981675722113076),(263,468430989786751023),(266,4612154448317528793129),(267,30239925592079),(270,932355636938809477),(271,12819341489),(273,8560329707621518287023),(284,1040457421293019176),(288,968384433085390888),(290,105015240130704),(299,12282388532),(301,7859213776699468972072),(304,55313042188794999574552649),(307,572014334193680454),(310,32988905898004),(314,631419546256495281921452195974),(315,103365100077108),(316,1108003719121780868),(317,138001326964788),(320,16980549684),(322,563017027187785773),(323,572024226576769071),(330,572025878931480629),(331,104465886920854),(334,74357498019799896817729576),(340,1108007568553976006),(341,16979886132),(342,7932924192898811756647),(344,9003056068993060839629),(345,4685909891720541708343),(350,9335097462319832735908),(354,76170850062924568141922344),(357,139100905914420),(358,572025875844210733),(359,16443416628),(360,1153060604707446836),(361,16980090932),(363,1135012122142801973),(367,8052374135008961297316442509058089),(376,76775866302980553704636468),(379,1867881),(384,55531041890309),(385,17531453724441157293981700),(388,963886877013344311),(389,9298226492168872698028),(391,76776087740470080383131689),(394,125908377247892),(395,123709353992325),(398,74054823978167353392398468),(399,564565645499289536211532701828),(405,100615247167620),(408,37782363308647188701167620),(409,8322211925),(413,1148536116775346377),(414,950323298754396180),(416,139102583701558),(419,123709488226439),(420,15436677225),(426,3837386691972967079983),(428,16443547700),(437,123709756710964),(438,1044945627757707304),(441,64685353588594873255854167),(442,495449290224042025),(443,118210990178440),(444,224306412503116),(445,139653010940109),(450,1108009218089869462),(452,4612235521360111845453),(453,118211795779636),(458,74356870952077138476851253),(464,116561655931021),(469,309511305987302251089151295506),(470,46733271146501),(471,69827377619015),(472,7932955736241568268423),(473,9076694401208206639236),(475,124807187562548),(477,60480388079689),(478,4501528025423680036883),(481,8486470657789723222056),(483,69826370838587),(486,9371986446866886279369),(495,3837359656632179826705),(499,3837377681477190885412),(501,8302025743298712567953),(504,16980295892),(505,8265132246900795310213),(506,1008928926104912016),(511,633901768509583003671746486313),(514,224308895670348),(530,120960574849172),(532,135800693096500),(533,9003042489464432959505),(534,5132058769976014962597928430387253),(537,7932924208294592167999),(538,626471412470813048267707555908),(540,124805576818740),(544,122060220711062),(547,1013428127551529110),(549,139651399532649),(551,16980295893),(552,82473305383048),(555,558479892791279653),(558,3726656680789190975524),(560,76775866352537745550262422),(561,9799016488),(563,10067517573),(571,68725181620297),(572,15101247573),(573,3837359656632313847816),(574,16980295764),(577,15101305038),(578,8449599697538193727694),(580,134155117174932),(585,117112081981492),(588,77078319285472674971369535),(589,9076843046387410673871),(592,563003285842878544),(604,314454301432251563378183651334),(609,120958896709765),(615,69827377741886),(626,824228557710147671),(628,28412966872745217745797124),(632,213861857525859),(635,2068959300762027352157247196250116),(637,572014333589585967),(638,7858979576871576707132),(641,134702926586022),(642,47832715681845),(645,9076811512392852299977),(651,4501446953483360460853),(653,38388006931717495716503634),(654,117110270623796),(657,61026586763311),(658,64984301198781591218544663),(661,468430990793498671),(663,436899747497435209),(675,463918595744276548),(676,486444291267928137),(682,8781690628810659381398),(683,128108608659496),(688,119688342020209862838272041),(690,9371986446866886238354),(691,128108474212392),(692,128108608430120),(693,128108407095337),(695,128108541542441),(696,128108541313065),(697,8560320698773867495464),(701,1040449725718257799),(707,37480722248663321169739820),(717,134151425646644),(721,4685941425712012869679),(727,990876590349746237),(728,69827377766485),(735,77380587570808036982833302),(739,3726625148993387438100),(741,68726725247036),(744,122604070166590),(748,1148541614467727495),(749,6711574600),(751,5839167529),(753,125359358812256),(754,69825498570814),(755,127005875036212),(756,1040449724912550020),(758,68723436593188),(770,117110606323764),(777,117109935079476),(779,138551150108725),(780,120960709206068),(790,1044945625609961512),(791,118209782366374),(793,1143967637505220663),(794,6912925781),(797,69822679785494),(801,15436906601),(823,68726724976693),(834,9298185943824139460677),(841,572010484829167686),(843,218254266122244),(847,224851335888900),(849,959335446885081129),(851,125906363392052),(853,69827377856604),(854,7932671966029300555829),(855,14363033704),(858,3800484189480675614761),(860,68727664451629),(862,8523620369),(864,563000534513369133),(865,968378385771323432),(866,87970997739560),(867,16979746868),(869,3252519),(872,27203930345656096844718084),(873,118209782218884),(874,217707194990636),(875,30226466282644251840389124),(876,222105241501740),(877,224854020571180),(882,38085258954455229361668140),(884,3350845),(888,959367334869762088),(889,117108055777320),(890,20605143513257340662455609901011058694),(891,139103657705574),(892,123709488275508),(894,64379912048927321551724597),(895,3252551),(898,222657145061452),(899,218259904036963),(900,217709342736460),(902,1031442526463230085),(904,1026935627428962436),(905,563013729055580180),(906,6510272529),(907,74357424376964631934189702),(908,454892702778335252),(910,423386197420032007),(911,563009333828001883),(912,1144041314314805449),(913,12282159236),(914,1031442526463107124),(916,37480722248671019093557292),(919,1148541614467752086),(920,118208238608436),(922,572013781216305193),(923,3837377668281373466665),(924,103363018915880),(925,463909248217456662),(927,563005482785480745),(928,69827377799260),(929,1031444175731146949),(931,572013783833567273),(932,8523364136588206456872),(935,171523084306344884449166919560154700955689),(940,53332421566486),(942,51682885427219),(943,571987392802971689),(946,14295408692),(947,67625804152854),(948,4612140932571314167849),(951,66498779337648090234650756),(990,463922444504809545),(992,69827377741879),(995,1040455223410835663),(996,69825297276990),(997,32989040255012),(998,463922444504735766),(999,69827377766455),(1001,139650795970704),(1003,8117549265121833009292),(1004,67624126308374),(1005,69825297047574),(1007,34088551882774),(1008,47832917008437),(1013,3984965145965395329103),(1015,15101239492),(1016,968374536339898420),(1024,118210990178356),(1025,140202833797267),(1026,69827377872990),(1027,30240126828564),(1028,8523364151434700537988),(1029,968384434159108228),(1031,1040453574143320214),(1034,9335178535359059820653),(1036,3320765255823988736044),(1037,454896551404675113),(1038,1031448024021835924),(1044,16949563708181030193928527322701692967),(1045,1044947826982305928),(1049,140200551833772),(1051,1319008),(1052,73752334192277772777603220),(1053,123709353541768),(1060,4685756755037546512428),(1062,968384434159141009),(1063,14295867593),(1064,905311496099233937),(1066,4320519713612351100969108315217961),(1071,1040455223410811063),(1072,4095645602710534299716),(1075,38387896246746154290192452),(1076,6612323053149397508778612607746054),(1077,34088551882790),(1078,16980091054),(1082,572010485164662857),(1083,127008023134343),(1084,118209782268051),(1086,69827176415287),(1087,3726683695789549985833),(1088,125357748035653),(1091,120960574365829),(1092,454914145604223049),(1093,8412616117598292582454),(1094,1040453574143393942),(1095,1013431426824708302),(1096,69827377856572),(1097,436889300727308296),(1099,468427692459999300),(1108,127008962437172),(1111,887272903971323924),(1112,69825297104947),(1115,30240126844950),(1119,7674638263316085088398),(1121,127005875298344),(1122,127004800630824),(1128,454910296508121096),(1129,108310284787813),(1130,69825498677321),(1131,8302025743298712887456),(1133,562993938785738793),(1134,1013431976244936849),(1137,563007134804705348),(1139,1139534415213011078),(1140,314474552489441285133971152949),(1141,38387453335714109019439118),(1143,118210789040275),(1145,495453140528439334),(1148,83021651173429),(1152,69827377684535),(1154,9445872500153832251552),(1155,1144038014773264510),(1157,104465886683271),(1159,10738647173),(1160,117107921231941),(1161,127008492937348),(1163,69824827285557),(1164,56823350899569048402034740),(1168,1013432526134952140),(1172,436899746758975541),(1173,436899746289213493),(1175,117111814430853),(1178,572024229865324591),(1179,59378527240209),(1189,6752183940747769995358),(1190,32989040254996),(1195,626471412470813050467133530206),(1196,1139534415078768788),(1201,1148518522240204950),(1203,14295408774),(1208,15302459497),(1211,454896551270432809),(1216,3136320334185749331972),(1222,31131979875570177766735876),(1224,69825498677280),(1226,69825498669118),(1227,224306882363473),(1234,522470889196527684),(1239,69826371133495),(1247,8523620411),(1248,486445941139210276),(1251,69827377799228),(1255,125357748953229),(1259,69827176046639),(1262,1040453574143418569),(1275,4280113054993441464356),(1281,108312969494662),(1282,468396903785209861),(1284,1040449725718405270),(1286,118203875909655),(1288,69826370846779),(1293,968389382095954055),(1297,8321941556),(1299,8560329699926614810760),(1300,118210789040294),(1301,4612176964119393968160),(1307,981902929958609095),(1313,1040453574142902404),(1334,53332622778400),(1335,1837521980522930254),(1339,56631426146377),(1342,10738630791),(1346,53332622934089),(1349,1108003720128938134),(1355,8449631216137508806790),(1360,43985364631620),(1361,120960574890117),(1372,990895282853167237),(1373,1108003719927685270),(1375,1098995421161300116),(1376,1148544913002610895),(1378,1108007568553951367),(1383,16980304085),(1384,14295416968),(1388,1031448024156020871),(1389,69827377815614),(1398,1108007568822427783),(1399,127008023060627),(1402,905311496099233927),(1421,122060220833975),(1425,423386197419933718),(1430,589329584920792348176835461254),(1432,38386715538020300621275180),(1434,1842018980395655174),(1435,123709689569481),(1436,423386197889835030),(1439,53332622778385),(1441,122060220711095),(1465,1103499020117516429),(1467,1031448024021876884),(1470,463926291520200745),(1478,4058752127208774099017),(1480,40545916528959928319303275651009159238),(1492,8523538487),(1494,57179973738535),(1496,122060220457095),(1499,1040455223679312073),(1501,572017629976780822),(1502,30830486416546749686530052),(1503,123709689569425),(1505,53332622811168),(1508,1144037465621504206),(1511,27203967239144242988359686),(1518,122060220588179),(1522,999917325514866823),(1523,572024230133956687),(1529,9076870068535266394151),(1531,572025878663061566),(1532,963883583378350217),(1537,463904850171043881),(1545,572013781216206870),(1552,51682885550135),(1556,572008833883758630),(1564,31131795439656287464644612),(1570,1004372540053184550),(1574,563006585048571945),(1580,468412297619251205),(1582,14646962515047495122948),(1588,60480119504941),(1596,15100706952),(1600,51682885427238),(1601,468430991934283783),(1605,9335115478367811158180),(1621,16980353120),(1635,69825297080375),(1642,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x624343852d03a1 0x1dc43ef88b705b2 0x118c18b819f0102 0x187415488031226) (w 0x3c404484030f8e 0x2c6c002809f0e5e 0x5e43094081800a 0x1a3c30e89130096)) (q (w 0x140408089013a 0x3c07780928097 0x230c08688790fe2 0x1f1c06d4093859e) (w 0x12c16784030bb2 0x1404480810126 0x202c06c8a368097 0x20619d892f024a))) (q (q (w 0xb640c481fd1659 0x110c078828d116e 0x2774201861d10ee 0x2260528249000a) (w 0x1e3a049c081087d 0x296002809f959e 0x19043b8868f00cd 0x18741548081014a)) (q (w 0x24444944067800a 0x1e643bf83dd112e 0x5943bd40818abe 0x6fc44940c18abe) (w 0x1654351879506ea 0x20406088b70112 0x3c41548321013a 0x15ac30e84030886)))) (q (q (q (w 0x12c48980e50e1a 0x206002806713ba 0x2043d486a30f59 0x27448980e50e1a) (w 0x2c6c033804b000a 0xbcc44b4067800a 0x14154838b0642 0x19c02585630c3a)) (q (w 0x2ec3c740818f06 0x100c30e8081087e 0x18f424c4081800a 0xd141288381051a) (w 0x6e41bc878d0d3e 0x1d941678abf0c82 0x4404080f10e76 0x110c0818ac5001e))) (q (q (w 0xd741eb83d10806 0xe2c179835f00b6 0x14154832100ce 0x20602585630c3a) (w 0x1d140a88345014d 0xa41e780810f1a 0xd7439d83df0226 0xbcc0788103001e)) (q (w 0xe2c2218ac50642 0x14201861d0552 0x1dc4025856300ce 0x187404940298f06) (w 0x2c6c01440818806 0x1eaa014c0050102 0x3c439d83811582 0x110c55f8321090e))))) (q (q (q (q (w 0x187415486190eca 0x19c167804b0806 0x23c0148779000a 0x11fc4438c788053) (w 0x39404387c70702 0x84401800f062e 0x1401484030bb2 0xa601480050df2)) (q (w 0x1e3c00286370105 0xe0400284030ee2 0x12e01484cd0996 0x4240d788c3052d) (w 0x143088497012a 0xa426684cb0702 0x12e025878f06a6 0x132c1c084970c31))) (q (q (w 0x1e3c0028029099a 0x1e4039404b8096 0x5440a984690e8a 0x15741ee8a6d007e) (w 0xe0424f80050f12 0x12c3b884cd0996 0x202201fc029098e 0x42446186f310f2)) (q (w 0x131c002840300e2 0x2afa01fc03f0052 0x12e16784030eca 0x59407083150f15) (w 0x132c1c08005014a 0xfc2b18029099a 0x132c1c080050096 0x1e0a01fc029099a)))) (q (q (q (w 0x132c1c08005109e 0xa601f8029099a 0xa453684b10f21 0x1e840a087b8807f) (w 0x1c6014879080cf 0x253201fc03f0f05 0x63a039c80708ae 0x1894361829b04be)) (q (w 0x1e34090878a8103 0x424312894b0116 0xb6423586750c62 0x13540a881090102) (w 0x206038803f0ee2 0xb1a041c2e50bc9 0x4c4a6880703de 0x20c53740878dd2))) (q (q (w 0x11cc26a8cc7010e 0x148c33b408389ae 0x20c040408785c6 0x1c201fc03f00e2) (w 0xf45e7408191aa 0x16c41728073132a 0x1e0c01f80808107 0x4844b8403f8f0a)) (q (w 0xfc07586250692 0x226014844a8103 0xb942ca8bf31851 0x188427984b1135e) (w 0x22429d834912e2 0x106a01fc081007e 0x26041bc84170026 0xd8c1c1832500be)))))) (q (q (q (q (q (w 0xbcc18d89a506ba 0xbe287850d005e 0xabc251846b08b1 0x1ca44c086311422) (w 0xd8c17a82fb0b0e 0x13b453b8527037e 0xeec6348575005e 0x2ac2cb818306ea)) (q (w 0x1e341ee84f50c02 0xfc2b8860f007e 0x16c43c7878300e2 0x1ad43da402f80e2) (w 0x2df2040c79b0f72 0x2263be877b1116 0x23e08484b11295 0x23c3d8868d07fd))) (q (q (w 0x1eca047c02909a6 0x23c2d887b70d6a 0x3241e3898c811f 0x23cc61c871904de) (w 0x165c0b381e90602 0x22404787970f2a 0xfc300802f0102 0x255c1dd402f8052)) (q (w 0x8ec0b080368103 0x16742b088190d96 0x11a423584710102 0x12c44df84d909f6) (w 0x10cc458403787ba 0x47c0284081848e 0x9bc0b086d51032 0x11c41d681ad0102)))) (q (q (q (w 0x13ec15f886d08d6 0x12c44df803709b2 0x4241ee85190c02 0xfc038860f0ee2) (w 0x16c43c7402f805e 0xbe038802f006f 0x14620c83f71575 0x29ba017c02f0f05)) (q (w 0x117400985cd10ce 0x4e0b385c710fe 0xa434683ff0f15 0x22601f802f09a6) (w 0x16c43d986850025 0x1c401f83dd0112 0x70a009c783005e 0x132017c05b032a))) (q (q (w 0xfc00980670c42 0x13623884730052 0x20c20a83d110c1 0x11cc4d789bf00e6) (w 0xfc026875f08e2 0x136009892b0026 0x26bc4df859d0105 0x1e6c3af847100b7)) (q (w 0xf6c02d40678052 0x1e6c033875f1252 0xfc009804d0052 0x1362ab850e8027) (w 0xdda02dc15710a1 0x574362406780fa 0x1e24239878e8107 0x131424240898f0a))))) (q (q (q (q (w 0x2eb4475408f8982 0x1b52049c2e3042e 0x118a04ac2c10586 0xac0e6409d81aa) (w 0x118c3e9834b0236 0x3e407986968057 0x1314447808e814b 0x3c0838aba811f)) (q (w 0x2ae4268444814f 0x13627986150099 0x13cc46185570a61 0x3061eb8b308177) (w 0x242061c10108c5 0x7e404288bf0086 0x10e09c81310c2e 0x2160ae80790151))) (q (q (w 0x24612485230125 0x11d42368be70e09 0xb043a085770db2 0x12b433840938c52) (w 0x188c05d40cd8b3a 0x35637b87b68177 0xe0206bc46d0a5d 0x155c21682b10936)) (q (w 0x71206cc60f09e6 0x25e31489d7012e 0x36e3c880290f0d 0x100c2128b73084d) (w 0x3961a0877e81c7 0x201a074c47d0f1d 0xa32075c94d03de 0x92416e85ed01f6)))) (q (q (q (w 0x2e341da87bc81df 0x5ac2e685cf0662 0x1f2c07b86c1050a 0x152c1248c8301d6) (w 0xe342e540eb8586 0x3d61eb847506ba 0x92407587670509 0x5344a640eb8652)) (q (w 0x13dc43540f78f96 0x3ee59b8a2681f3 0x13cc645410b976e 0x143d041138aae) (w 0x1cfc10a8092823f 0x24e31486b90abe 0x18043b489f700c5 0x146a031c55902ce))) (q (q (w 0x20a43f0412187f2 0x49612484ab1902 0xf342b2840b0a15 0x283404d412b8c42) (w 0x244c260808e8137 0x1f4085412f82fa 0x14ec4b885e30f46 0x7ac3c1410b8aa2)) (q (w 0x6742ae810b0f0e 0x1f42b480fa8217 0x28a4015829681f7 0x42443c80830c5e) (w 0x3ea015c0291186 0xac3b84083976e 0xa54201878481f7 0x188407d878b072a))))))) (q (q (q (q (q (q (w 0x100c43b88e681f7 0x2441ec84048263 0x3cc07c869f010e 0x54172803d0fbe) (w 0x1e0c3c781310f0a 0x3ec01587710106 0x36c3c687870216 0x185401240158f12)) (q (w 0x1afc04a80f68107 0xfdc28b84f10e0e 0xa1c16683950f0a 0xac3b886210c52) (w 0xbcc19e87c68123 0x57c15e85130702 0x183c2798601100e 0x127c04380f8812b))) (q (q (w 0x56465584e305ca 0x10b404a80c90196 0x155c3c7860f01b2 0xac3b884f30c42) (w 0x4bc27a80910f0a 0x36c3c680150f0e 0x140c41c40158f12 0x44412283110057)) (q (w 0xa740e981f70e46 0x230c042862d0152 0x21e2b4807d0c46 0x245c3c480ad0ee2) (w 0x2f43c28091802a 0x3b204ac0150f12 0xc8c25d8aa105fa 0x19bc2dd86d50dca)))) (q (q (q (w 0xf8449b8237047a 0x1e3c3a287830aee 0xbdc04280870f16 0x25405e811f000e) (w 0x2163b880150f12 0x22dc1708033021d 0x4cc07887e1017e 0x56424780e11076)) (q (w 0x1bf4050866f057e 0x10bc3c5878f0aee 0x541418789000e 0x273c09c403380fa) (w 0x123c3f780e1010f 0x1e3c37e82bf02b2 0x21417b80330f16 0x2f404a811f000e))) (q (q (w 0x74a019c0150f12 0xd41e28bf90446 0x188c46180bb0472 0xd60d084f30aae) (w 0x21608c809d0239 0x14e0d580530a69 0xcc01880350ee1 0x9d201ac015085e)) (q (w 0x3c402988b70312 0x1e4430d80e10232 0x56401884f30aae 0x1e242178091006a) (w 0x2f43c28033002a 0x352019c0150f12 0xd63be842f1202 0x46a019c0330f19))))) (q (q (q (q (w 0x15ec4b381090e92 0x246201888c80a7 0x9bc00c871d09d1 0x12ac300824904e2) (w 0x49401940198066 0x103c00c82c10586 0x146406d80070f1e 0x4541f987228033)) (q (w 0x1e426c80e108d2 0x1c54536874502a2 0x1e0c3b883dd0956 0x1464019801909a6) (w 0x20cc501802a812b 0x7dc08081050222 0x74c0e880a9053a 0x1e4446287710c36))) (q (q (w 0x6404a856900fa 0xae5d4801981b6 0x12a404ac0b50ee1 0xac28c80330032) (w 0x14643e780328057 0x2b3c3c340198032 0x6600c802b0f1e 0x643c380530ee1)) (q (w 0xacc3c140198056 0x6405b402b8f0a 0x276002879080a7 0x2cc03280cb1779) (w 0x1e1c1fc86930076 0x18a406687850112 0xee2698641013a 0xd4c01d83f10f1d)))) (q (q (q (w 0x6428c803300a6 0x14e00c809c8077 0xb9425889bf0115 0x18043c2878b134a) (w 0xcfc1b682f300a6 0xec01f81eb0ad2 0xee00c85190066 0x146401984a9012a)) (q (w 0x1dc2029c78700a6 0xec029803f030e 0x6628c80330032 0x11ec3a2403b8f1a) (w 0x1e0a029c05900f2 0xec25580fd0f9a 0x148c295821a80cb 0x9240cb8217041e))) (q (q (w 0x12d43b3802680f3 0x3ac07e87e10976 0xca4610832900f2 0xcc00c83490f06) (w 0x9e03280070f1e 0x1e1a032c4ab1841 0x173c1c44027804e 0x10dc3ac832f06f2)) (q (w 0x12ac07e80650db6 0x13bc1aa816d0a0a 0x103c30086430bb6 0xec00c803106a6) (w 0x176c46987ee80cb 0x1e2401d8353081e 0x1c3c7802700ca 0x11443a240278f0e)))))) (q (q (q (q (q (w 0x12ac3e68b3f01e2 0x14c00c878d01c2 0xee00c878d0652 0x20dc05480c30109) (w 0xd243b887830076 0xcaa01dc0270032 0x136c23480e11546 0x20dc05481510956)) (q (w 0x1f401387710152 0x1e22013c7870076 0x1e8448387810c66 0xee00c8027003a) (w 0xd601d80190069 0x2ea43ba812100d1 0xec01384a9006a 0xd601d802706e6))) (q (q (w 0xec01a8ba901c9 0x1e8431a87b8806b 0x7600c8027003a 0x98201dc5b10f3d) (w 0xec01940538a96 0xce00e80270032 0x7401a84bd09c9 0xccc3c2401d8066)) (q (w 0x763c38027003a 0x1dc43e7802780e2 0x1dc2019c01d013e 0x10bc01980150d5a) (w 0x2f0a019c027003a 0x2cd408c837902a2 0x168403980f1018e 0x26fc146803d132a)))) (q (q (q (w 0x1e1417284b1135e 0x1e4412485a30066 0x7401487710f1a 0x1e143c885b10032) (w 0xce019801d0052 0x7421786ad0029 0x10bc06d80330ee2 0x640ce4033803a)) (q (w 0x2dda019c033006b 0x46a01dc40301c2 0xf6084807d0482 0xca032c1090559) (w 0xcaa01ec01d007a 0xfc37983c301c2 0x7401981090032 0x5403280328033))) (q (q (w 0xf400c801d085e 0x15ba00ac035004e 0xdbc1b485bf0a0e 0x137423983cf061e) (w 0x202c220849f09b6 0x4b406880dd0f0a 0x4740a8811b0052 0xa43468ad1002a)) (q (w 0x17a4390831e8033 0xa406e846106f6 0xcfc50486210236 0x1dc200cc019101e) (w 0x6407880db0c76 0x1cd43b84019885e 0x2bbc00ec0150f1a 0x6403b806f001e))))) (q (q (q (q (w 0x663c4842f01b6 0x54426d891106bd 0x46424f832100b2 0x18840488a8b0236) (w 0x23e4201887712ce 0x6400e87710f06 0x4e0098784803b 0x10bc06d8019003a)) (q (w 0x31440540198f12 0x13445e484651546 0xa450d89671636 0x762018abb1516) (w 0x9e070831d0911 0x6408486250039 0x13445e48026803b 0xa438b800906f6))) (q (q (w 0x189408484031576 0x2600e80191636 0x2cfc3b784670e89 0x1e0c24f837b1792) (w 0x74004857b12ce 0xa42018b1b1576 0x2600c81090c4a 0xfdc00788af00d5)) (q (w 0x119c06380d108c2 0x1d1402d884d0156 0x42431280290d7a 0x243c286010032) (w 0x36c3c480090026 0x10c03f4009885e 0x2aec07188870e22 0x123c3f78959008a)))) (q (q (q (w 0x5420180210076 0xe02009c159022e 0x660ac83eb026e 0x102c2628a970bf1) (w 0x18944778bdd04be 0x127c66a84b8803b 0x31c521894d100e 0x3cc3c68119121e)) (q (w 0x4f41468c0301e2 0x1e443b8824905ca 0xa82010c0150052 0x4cc2fb81270576) (w 0x1240238483088a 0x18941c2800d068e 0x4242698837022e 0x120c2348050804f))) (q (q (w 0x134c41b86011572 0xce08486250012 0x2cdc241868b09d5 0xa400a807f088e) (w 0x42408b8625070a 0xbc04b8134806b 0x11a442f826b0f1a 0x2ae424180330f06)) (q (w 0x134c41b801100ee 0x1640c881090012 0xafc00a80290f22 0x6426284828023) (w 0x44007803517ba 0x45c1c282bf004e 0x189408480130f0a 0x2426988370042)))))))) (q (q (q (q (q (q (q (w 0xb5c1d840118f1e 0x1f5c22282030bee 0x340248047004e 0x42408b8625070a) (w 0x2426988370042 0x18a4008864d08d2 0x180401487910f1e 0x2c00f87d6805f)) (q (w 0xfac09480428017 0xd40628bbf0032 0x11a4017800b001e 0x1e3c31480110c9a) (w 0xe1430080290f22 0x843128109022e 0x4600484d3106e 0xc8424f82670f19))) (q (q (w 0x1fc4778bdd15de 0x1e440138019001e 0x125400580150052 0x18941c281170022) (w 0x134c41b80210212 0x14543c540198012 0xe942f085f312ee 0x127c22280810742)) (q (w 0x12402387d70702 0x341a38af517ca 0xafc00980290f22 0x5400c82d5030a) (w 0x45c00884950016 0x840848625070a 0x3600484d3106e 0x24141b2865b074d)))) (q (q (q (w 0x743c5401f966e 0x56c46886570caa 0xe0400f807f0f06 0x31419088d70252) (w 0x64006800f11de 0x1e1400884950016 0x5408b801300b2 0x840848625070a)) (q (w 0x2e00484d3106e 0x8400580dd0da5 0x2600484d3106e 0x26004855f0029) (w 0x3a2005c9211225 0x201a006c40f0012 0x1d740b187cb0dea 0x92407f84a9198e))) (q (q (w 0x1e1a008c0150ebe 0x5400d80138012 0x33a00cc40f001a 0x175c12682fd03da) (w 0x59c4bb873704da 0x643b8401b802a 0x2fc2d7881a8033 0x29f430a810f0f16)) (q (w 0x56424780250232 0x3840048789002a 0x1c4a00cc7710032 0x23a200ec60101de) (w 0xa243ac843b075e 0x1b541d58697140a 0x2fdc254801d0eba 0x92407f80410ebe))))) (q (q (q (q (w 0xb7c384401d802a 0x11d45c883290646 0x1f2a00fca8508d2 0x12e418189970396) (w 0x265403980af166a 0xb944df886b0fbe 0x2643c48249027a 0x143d3875f0f3a)) (q (w 0x54004801900d2 0x143ce87a70b62 0x8600480190f12 0x177c3d0801d0021) (w 0x1400a87890042 0x46004801900d2 0x241c03489170025 0x6400480050022))) (q (q (w 0xc4410e892e8023 0xa0c255801e8033 0x4c00a84a10022 0x7e0188782803b) (w 0x32010c0070f1d 0x185400f83dd003a 0x2152006c0e10f12 0x1d1403181531456)) (q (w 0x12ac00a80030bb6 0x64391401d8026 0x3843c1807b022e 0x38400e401982ae) (w 0x6400980070f1e 0x129c3f540118022 0x17b4280874f0ba6 0x24c2bb8215189a)))) (q (q (q (w 0x4c00a860102ce 0x443c7878b07ba 0x4c3c48007001a 0xc35185da801b) (w 0x4c003878f002a 0x6c15f8086800f 0x4c1a980030f16 0x1fbc24780070106)) (q (w 0x1abc006815901c2 0x1e00a855f0012 0x5ec12d8429014d 0x1c9420180310eca) (w 0xd1413c4009800e 0xbc2006c62110ee 0x113c3c740118212 0x116c5764013813e))) (q (q (w 0x10a42cd8381001e 0x1d9400486190e4a 0x12c003817b06b2 0x2ea43c38009800e) (w 0x6e1db850e802b 0x1d0a00ec7cf0025 0x21dc00780b9001a 0x1c392838b0806)) (q (w 0x23c02b878c801b 0x1e242b1800d06d6 0x13d400e85db0f0e 0x2ea40038015081e) (w 0x1340278512801b 0x4c32083590aae 0x1b5a00ac00702f6 0x5c07a836100ba)))))) (q (q (q (q (q (w 0xf7419481810a8e 0xd2400f80d70f1a 0x1e1c018840f09ea 0x240418789057e) (w 0x10e413b8013002a 0x26003876502f6 0x2c200acbbf11b9 0x2ce40c584750646)) (q (w 0x12ac5918a850876 0xf7446d80d701fa 0x2406d8013003e 0x543a24013801a) (w 0x158c3c884c90856 0xdac40e8381003e 0x341ac80130f12 0x2600380090eca))) (q (q (w 0x1c31287650021 0x243c380290ee2 0x260048770801b 0x48a008c0530f19) (w 0x1e4430f896301a6 0x1474353817f0022 0x1c12b88a906b2 0x340048789003e)) (q (w 0x260038359004a 0x73c0e8821f1215 0x1d40db400d834e 0x28c1fa4011801e) (w 0xb2c10681e48027 0x7540e882d10346 0xb2a00ac00700da 0x1d439c81d1034a)))) (q (q (q (w 0x166c00a800f0022 0x20ac0094015800e 0x74402a8bb106de 0x1f4400801103aa) (w 0xd642cd81eb0ace 0x2b6a009c00702f6 0x18a43c6893503ea 0x134c3c78089058a)) (q (w 0x1e0c004855d07ba 0x5ec00982ab000e 0x304a009c00709a6 0x1e342cb87470136) (w 0x240028721002f 0xdc3c2401d8abe 0x37c13d401f81b6 0xd6423482d30cc6))) (q (q (w 0x134c00480050d1a 0x1e0c00f88d5000e 0x36c3b88013003a 0x6a009c7870012) (w 0x7541ac81f903f6 0x143c185800702f6 0x13cc0bd807d0ae6 0x14ec015819d0bbe)) (q (w 0x1e141f886af0f22 0x24002842f06b2 0x4e3b88013000e 0x241ac802d04ed) (w 0x37c011401b800e 0x9da00ec0070556 0x1c3b2401f800e 0x9e0038280804b))))) (q (q (q (q (w 0xd62015c007059d 0x1c12b402d800e 0xc600382d2805f 0x2462019c0070715) (w 0x1c30c4035800e 0xf600387308077 0x288a01fc0070d4d 0x1c0b94041800e)) (q (w 0x11600382aa8087 0x39a023c0070d8d 0x1c4244049800e 0x13600384928097) (w 0x37a027c0071151 0x1c0bd4051800e 0x156003827a80a7 0x5e202cc0070bcd))) (q (q (w 0x1c2cd405b800e 0x18e003808c80bb 0x34a032c0070c09 0x1c0864069800e) (w 0x1b600386f080d7 0xe2037c0070589 0x2b640084007800e 0x14c016805d0ace)) (q (w 0xe662280568023 0x155c00a865b0035 0x5601680530226 0x14426181370015) (w 0x24037400b87d6 0xe60c980388037 0x5202bc0130f11 0x4402b40158256)))) (q (q (q (w 0x19cc2928bba8023 0xd242cb82e50cee 0x54008c78d0022 0x5602b878f0cd6) (w 0x1904008812b0035 0x4602b866b002a 0x56008855f002d 0x5740188cab0015)) (q (w 0xa441de8c5c8017 0x17fc38380a50fb2 0x1e3c0058744802f 0x1e0c310801100c2) (w 0x15c33580150256 0x4ac3c1400b8026 0x6e02b866b002a 0x21a2030c0090f09))) (q (q (w 0x5c000805f05f6 0x12fc25b87090dfe 0x18423b82e50f82 0x157c00a85190036) (w 0x2c008842f09ea 0x11e400483088003 0x1eba000c00100ae 0x36a005c005017a)) (q (w 0x47c009800b0002 0x63b880090002 0xb401f805d001d 0x1ac005c00100a6) (w 0x3400540118002 0x18c02980030a76 0x18400887870002 0xfc1d98b428007))))))) (q (q (q (q (q (w 0x17440008625005e 0x1c034878d05b2 0x4312804f005a 0x153435740078f0e) (w 0x13c004842f0f1a 0x36c000c0030002 0x27a000c001000e 0xec234878b11c6)) (q (w 0xbdc000803305e6 0xe3c287870002 0x57c23488151381 0xc4022803500aa) (w 0x1e3c7802700a2 0x16c02280891321 0x5440838103001e 0x1e2403e80670236))) (q (q (w 0x554003400980a2 0x244b887831102 0x43c58789081e 0x1e340c48554800f) (w 0x30a401c859501e2 0x156417289af0fb6 0x1e22004c0010f16 0x10d443e400b806e)) (q (w 0x1f22006c02708d2 0x21d41f381f10182 0x342a4888909b2 0x22044d2800b0062) (w 0x18243c480090f06 0x43c580070ab2 0xc3c487710962 0xa0c2d88040800f)))) (q (q (q (w 0x1e1c00380030f12 0x1e000878a8007 0x3a004c9010005 0x164311806d00d2) (w 0x401587b10ef6 0x1e1401080028017 0x24006c0030666 0x2c272877a8013)) (q (w 0x1d12005c0010952 0x1c543b883dd0032 0x33541c488190396 0x201410c89c70e3e) (w 0x12a42a88be7099e 0x3e2bb86030c52 0x2400680030016 0xf7462c86d08013))) (q (q (w 0x11d411d81cb03e6 0x1aac5f3804b08da 0x18a425484cf1122 0xc3c585770c06) (w 0x242af840f001a 0x3c00340098002 0x2600680030012 0x2400385510d5d)) (q (w 0x1dc2001c003085e 0xc3c440099202 0xc0ac801c8007 0x7a005c78f008e) (w 0x564028803d0046 0x15dc44882bf0006 0x1e1c000800b0f16 0x260058009001b))))) (q (q (w 0x271c15f80650f09 0x2f4004800b000e 0x1e44001c00d0006 0xafc2fb8048800f) (w 0x9402184fd009a 0x84000878b05ee 0x1c014811f0f0e 0x103c00240018006)) (w 0x70002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h56 h59 h60 h64 h76 h78 h92 h96 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1109 85),(R u57 Z2080 57),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R (R Z272 u5 5) u14 14),(R Z1340 u92 92),Z2358,Z3260⟩,⟨(R u76 Z541 76),Z1732,(R Z2563 u178 178),Z3649⟩,⟨Z928,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2769 56),Z4064⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1158 85),Z2161,(R u121 Z3039 121)⟩,⟨(R Z377 u136 136),Z1393,Z2383,Z3328⟩,⟨Z618,Z1765,Z2610,Z3769⟩,⟨Z967,(R u101 Z1938 101),Z2823,Z4123⟩⟩,⟨⟨(R u1 Z104 1),Z1220,(R Z2218 u108 108),Z3158⟩,⟨(R u65 Z446 65),Z1507,Z2409,Z3491⟩,⟨(R u15 Z729 15),Z1800,Z2650,Z3872⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1988 101),(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z160,(R u121 Z1280 121),(R u101 Z2313 101),Z3206⟩,⟨(R u78 (R u76 Z498 76) 78),(R u15 Z1570 15),(R Z2482 u108 108),Z3598⟩,⟨Z894,(R (R Z1843 u44 44) u164 164),(R u56 Z2666 56),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u85 Z1062 85),(R u56 Z2030 56),(R u121 Z2933 121),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1130 21),(R u121 Z2102 121),(R u57 Z2954 57)⟩,⟨(R u78 Z291 78),Z1358,(R u78 Z2365 78),Z3293⟩,⟨(R u76 Z548 76),Z1749,Z2580,Z3665⟩,⟨Z936,(R u37 Z1908 37),Z2796,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1168 85),(R Z2167 u108 108),(R u57 Z3106 57)⟩,⟨Z403,(R u21 Z1455 21),Z2388,Z3375⟩,⟨(R u78 Z705 78),Z1773,(R (R Z2618 u59 59) u179 179),Z3816⟩,⟨Z971,Z1958,Z2850,Z4133⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1239 57),Z2222,(R (R Z3179 u64 64) u190 190)⟩,⟨Z469,(R u78 Z1532 78),Z2416,Z3500⟩,⟨(R u15 Z734 15),Z1810,(R u56 Z2654 56),Z3908⟩,⟨Z1019,(R u101 Z1998 101),(R u57 Z2917 57),Z1019⟩⟩,⟨⟨Z173,Z1296,Z2329,Z3210⟩,⟨(R u78 Z502 78),(R Z1575 u32 32),(R Z2486 u108 108),Z3604⟩,⟨Z899,(R Z1866 u108 108),Z2683,Z4042⟩,⟨(R u21 Z1077 21),Z2044,(R u121 Z2937 121),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1140 21),Z2122,(R u121 Z2978 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2369,Z3317⟩,⟨(R u76 Z592 76),Z1753,Z2590,Z3689⟩,⟨Z944,(R u37 Z1913 37),(R (R Z2802 u117 117) u120 120),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z87,Z1182,Z2183,(R u57 Z3118 57)⟩,⟨(R u1 Z411 1),(R u21 Z1462 21),(R u15 Z2392 15),Z3415⟩,⟨(R u78 Z719 78),Z1785,Z2642,Z3823⟩,⟨Z982,(R u37 Z1970 37),(R (R Z2855 u117 117) u120 120),Z4141⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1251 57),(R u37 Z2285 37),(R Z3183 u190 190)⟩,⟨(R u78 (R u76 Z486 76) 78),Z1544,(R Z2432 u79 79),Z3517⟩,⟨Z777,(R Z1817 u97 97),(R u60 (R u56 Z2658 56) 60),(R (R Z4019 u32 32) u96 96)⟩,⟨(R Z1039 u92 92),Z2016,(R u57 Z2925 57),(R Z1039 u92 92)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1311 u28 28) u154 154),Z2340,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,(R (R Z1603 u79 79) u96 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3613⟩,⟨(R Z906 u17 17),(R Z1870 u108 108),(R (R Z2698 u120 120) u124 124),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u21 Z1083 21),Z2052,(R u121 Z2941 121),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1144 21),(R (R Z2140 u44 44) u170 170),(R u121 Z2982 121)⟩,⟨Z370,(R Z1389 u92 92),(R u78 Z2373 78),Z3322⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1758,Z2594,Z3749⟩,⟨Z956,(R u101 Z1934 101),(R u56 Z2812 56),Z4112⟩⟩,⟨⟨(R u1 Z92 1),Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),Z2399,Z3449⟩,⟨(R u78 Z723 78),Z1796,Z2646,Z3866⟩,⟨Z989,(R Z1983 u167 167),(R u56 Z2875 56),Z4153⟩⟩,⟨⟨Z141,(R u121 Z1268 121),(R Z2299 u173 173),Z3198⟩,⟨(R u78 Z492 78),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u78 (R u76 Z816 76) 78),Z1825,(R u60 Z2662 60),Z4026⟩,⟨(R u21 Z1046 21),(R u56 Z2023 56),(R (R (R u57 Z2929 57) u59 59) u185 185),(R u21 Z1046 21)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1336 u92 92),(R Z2351 u14 14),Z3247⟩,⟨(R u15 Z529 15),Z1726,Z2551,Z3639⟩,⟨Z923,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2765 56),Z4056⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),(R u121 Z2945 121),(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1110 85),(R u121 Z2093 121),(R u57 Z2951 57)⟩,⟨(R u78 Z284 78),Z1341,(R u78 Z2359 78),Z3261⟩,⟨(R u76 Z542 76),(R Z1734 u33 33),(R Z2565 u178 178),Z3651⟩,⟨Z929,Z1905,Z2770,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1159 85),(R Z2164 u108 108),(R u121 Z3040 121)⟩,⟨Z399,Z1447,Z2385,Z3351⟩,⟨(R (R Z643 u5 5) u14 14),Z1770,Z2613,Z3773⟩,⟨Z968,(R u101 Z1939 101),Z2824,Z4125⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1230 u96 96) u120 120),(R Z2219 u108 108),Z3166⟩,⟨(R u65 Z449 65),Z1518,Z2411,Z3493⟩,⟨(R u15 Z730 15),Z1801,Z2651,Z3902⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1995 101),(R (R (R u56 Z2885 56) u64 64) u184 184),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R Z162 u12 12),(R Z1282 u81 81),(R u101 Z2316 101),Z3207⟩,⟨(R u76 Z499 76),Z1571,(R Z2483 u108 108),Z3599⟩,⟨Z896,(R (R Z1844 u44 44) u164 164),(R u60 Z2667 60),Z4038⟩,⟨(R u85 Z1066 85),(R u56 Z2031 56),(R u121 Z2934 121),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1131 21),(R u121 Z2106 121),(R u57 Z2955 57)⟩,⟨(R Z296 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2366,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨Z554,Z1750,Z2586,Z3666⟩,⟨Z941,(R u37 Z1910 37),Z2797,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1169 85),Z2168,(R u57 Z3111 57)⟩,⟨Z404,(R u21 Z1456 21),(R u15 Z2389 15),Z3385⟩,⟨(R u78 Z709 78),Z1774,(R (R Z2619 u59 59) u179 179),Z3817⟩,⟨Z972,(R u37 Z1959 37),Z2851,Z4134⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1242 57),Z2276,(R (R Z3180 u64 64) u190 190)⟩,⟨Z479,Z1533,Z2420,Z3501⟩,⟨(R u15 Z743 15),Z1811,(R u60 Z2655 60),Z3916⟩,⟨Z1025,(R u101 Z2000 101),(R u57 Z2918 57),Z1025⟩⟩,⟨⟨Z174,Z1305,Z2330,Z3211⟩,⟨(R u78 Z503 78),Z1592,(R Z2487 u108 108),Z3609⟩,⟨Z900,Z1867,Z2689,Z4043⟩,⟨(R u21 Z1078 21),Z2046,(R u121 Z2938 121),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1141 21),Z2124,(R u121 Z2979 121)⟩,⟨Z359,Z1381,(R u78 Z2370 78),Z3318⟩,⟨(R u76 Z596 76),Z1754,Z2591,Z3696⟩,⟨Z945,(R u37 Z1914 37),(R (R Z2803 u117 117) u120 120),Z4105⟩⟩,⟨⟨Z88,Z1188,Z2185,(R u57 Z3124 57)⟩,⟨(R u1 Z414 1),(R u21 Z1467 21),Z2394,Z3417⟩,⟨(R u78 Z720 78),(R Z1787 u33 33),Z2643,Z3824⟩,⟨(R Z983 u81 81),(R u37 Z1971 37),(R (R Z2856 u117 117) u120 120),Z4146⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1254 57),(R u37 Z2287 37),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u76 Z488 76),(R u78 Z1545 78),Z2435,Z3519⟩,⟨(R u15 Z786 15),Z1818,(R u56 Z2659 56),Z4022⟩,⟨(R Z1040 u92 92),(R u56 Z2017 56),(R u57 Z2926 57),(R Z1040 u92 92)⟩⟩,⟨⟨Z180,(R (R Z1312 u28 28) u154 154),Z2341,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z524 15),Z1712,(R u121 Z2516 121),Z3632⟩,⟨(R Z908 u17 17),(R u37 Z1873 37),(R (R Z2699 u120 120) u124 124),Z4053⟩,⟨(R u21 Z1085 21),(R Z2058 u120 120),(R u121 Z2942 121),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1154 u151 151),(R (R Z2141 u44 44) u170 170),(R u121 Z3036 121)⟩,⟨Z371,(R Z1390 u92 92),(R u78 Z2374 78),Z3323⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z1760 u97 97),Z2600,Z3756⟩,⟨(R Z957 u17 17),(R u101 Z1935 101),(R u56 Z2813 56),Z4113⟩⟩,⟨⟨(R u1 Z101 1),(R u56 Z1195 56),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R u65 Z437 65),(R u85 Z1487 85),(R u15 Z2400 15),Z3471⟩,⟨(R u15 Z725 15),Z1797,Z2647,Z3868⟩,⟨Z990,(R u101 Z1985 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4167⟩⟩,⟨⟨Z151,(R u121 Z1271 121),(R u101 Z2304 101),Z3199⟩,⟨Z495,(R u15 Z1565 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u78 Z818 78),Z1831,Z2663,Z4027⟩,⟨(R u21 Z1050 21),(R u56 Z2025 56),(R u121 Z2930 121),(R u21 Z1050 21)⟩⟩,⟨⟨(R u76 Z185 76),(R Z1337 u92 92),(R Z2353 u14 14),Z3257⟩,⟨(R u15 Z530 15),Z1727,Z2553,Z3641⟩,⟨Z924,(R u101 Z1889 101),(R u56 Z2766 56),Z4057⟩,⟨(R u85 Z1106 85),(R u57 Z2070 57),(R u60 (R u57 Z2947 57) 60),(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1111 85),(R u121 Z2096 121),(R u57 Z2952 57)⟩,⟨(R u78 Z287 78),Z1353,Z2361,Z3262⟩,⟨(R u76 Z546 76),(R Z1735 u33 33),(R Z2567 u178 178),Z3661⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),Z2771,(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),(R Z2165 u108 108),(R u121 Z3041 121)⟩,⟨Z400,(R u21 Z1449 21),(R u15 Z2386 15),Z3352⟩,⟨(R u78 Z651 78),Z1771,(R (R Z2615 u59 59) u179 179),Z3774⟩,⟨Z969,(R u101 Z1941 101),(R Z2832 u53 53),Z4126⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1232 u96 96) u120 120),(R Z2220 u108 108),Z3168⟩,⟨Z455,(R (R Z1521 u14 14) u32 32),Z2413,Z3495⟩,⟨(R u15 Z731 15),Z1808,(R u60 (R u56 Z2652 56) 60),(R (R Z3903 u32 32) u96 96)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1996 101),(R u57 Z2915 57),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R Z163 u12 12),Z1288,(R u101 Z2317 101),Z3208⟩,⟨(R u76 Z500 76),(R u15 Z1572 15),(R Z2484 u108 108),Z3601⟩,⟨Z897,Z1848,Z2676,Z4039⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2033,(R u121 Z2935 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1132 21),(R u121 Z2109 121),(R u57 Z2956 57)⟩,⟨(R u15 Z308 15),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2367,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨Z558,Z1751,Z2588,Z3668⟩,⟨Z942,(R u37 Z1911 37),Z2798,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1170 85),(R Z2169 u108 108),(R u57 Z3112 57)⟩,⟨Z405,(R u21 Z1458 21),Z2390,Z3390⟩,⟨(R u78 Z710 78),Z1775,Z2626,Z3820⟩,⟨Z980,(R u37 Z1960 37),Z2852,Z4139⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),(R u37 Z2278 37),(R (R Z3181 u64 64) u190 190)⟩,⟨(R (R Z480 u12 12) u14 14),(R u78 Z1536 78),Z2425,Z3505⟩,⟨(R (R u15 Z745 15) u143 143),(R Z1813 u97 97),(R u60 Z2656 60),Z4017⟩,⟨(R Z1036 u92 92),Z2009,(R u57 Z2923 57),(R Z1036 u92 92)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1309 u28 28) u154 154),Z2332,Z3225⟩,⟨(R u78 Z504 78),Z1597,Z2488,Z3610⟩,⟨Z901,(R Z1868 u108 108),(R (R Z2694 u120 120) u124 124),Z4048⟩,⟨(R u21 Z1080 21),Z2048,(R u121 Z2939 121),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1142 21),Z2135,(R u121 Z2980 121)⟩,⟨Z360,Z1384,(R u78 Z2371 78),Z3319⟩,⟨(R (R u76 Z612 76) u92 92),Z1755,Z2592,Z3742⟩,⟨Z946,(R u101 Z1932 101),Z2806,Z4106⟩⟩,⟨⟨(R u1 Z90 1),(R u56 Z1189 56),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨(R u1 Z420 1),(R Z1470 u157 157),(R u15 Z2395 15),Z3418⟩,⟨(R u78 Z721 78),(R Z1788 u33 33),Z2644,Z3825⟩,⟨(R Z985 u81 81),(R u37 Z1972 37),(R u56 Z2862 56),Z4147⟩⟩,⟨⟨(R u65 Z130 65),(R Z1256 u17 17),(R u37 Z2290 37),Z3188⟩,⟨(R u76 Z489 76),(R u78 Z1546 78),Z2439,Z3521⟩,⟨(R (R (R Z803 u12 12) u14 14) u32 32),Z1819,(R u56 Z2660 56),Z4024⟩,⟨(R Z1041 u92 92),(R u56 Z2019 56),(R u57 Z2927 57),(R Z1041 u92 92)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1314 u28 28) u154 154),Z2343,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z525 15),Z1723,Z2541,Z3635⟩,⟨Z920,(R u37 Z1875 37),Z2753,Z4054⟩,⟨(R Z1102 u150 150),(R Z2061 u120 120),(R u121 Z2943 121),(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1156 85),(R (R Z2143 u44 44) u170 170),(R u121 Z3037 121)⟩,⟨Z373,(R Z1391 u92 92),(R u78 Z2375 78),Z3325⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z1761 u97 97),Z2604,Z3765⟩,⟨(R Z959 u17 17),(R u101 Z1936 101),(R u56 Z2814 56),Z4114⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z1198 56),Z2209,(R u121 Z3143 121)⟩,⟨(R u65 Z440 65),(R u85 Z1490 85),(R u15 Z2401 15),Z3475⟩,⟨(R u15 Z727 15),Z1798,(R u56 Z2648 56),Z3870⟩,⟨Z992,(R u101 Z1986 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z992⟩⟩,⟨⟨Z154,(R u121 Z1274 121),(R u101 Z2310 101),Z3200⟩,⟨(R u78 (R u76 Z496 76) 78),Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3560⟩,⟨(R u76 Z821 76),(R (R Z1839 u44 44) u164 164),(R u60 (R u56 Z2664 56) 60),Z4032⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u56 Z2028 56),(R u121 Z2931 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u76 Z187 76),(R Z1338 u92 92),(R Z2354 u14 14),Z3258⟩,⟨(R u15 Z531 15),Z1728,Z2560,Z3644⟩,⟨Z925,(R u101 Z1891 101),(R u56 Z2767 56),Z4058⟩,⟨(R u85 Z1107 85),(R u57 Z2074 57),(R u60 (R u57 Z2948 57) 60),(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1112 85),(R u121 Z2100 121),(R u57 Z2953 57)⟩,⟨(R u78 Z288 78),Z1355,(R u78 Z2362 78),Z3263⟩,⟨(R u76 Z547 76),(R Z1737 u33 33),Z2579,Z3663⟩,⟨(R Z932 u81 81),(R u37 Z1907 37),(R Z2778 u53 53),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1167 85),(R Z2166 u108 108),Z3105⟩,⟨Z401,(R u21 Z1452 21),Z2387,Z3359⟩,⟨(R (R Z670 u69 69) u79 79),Z1772,(R (R Z2616 u59 59) u179 179),Z3810⟩,⟨Z970,Z1957,Z2849,Z4132⟩⟩,⟨⟨(R u65 Z117 65),Z1235,(R Z2221 u108 108),Z3178⟩,⟨Z459,(R (R Z1524 u14 14) u32 32),Z2414,Z3496⟩,⟨(R u15 Z732 15),Z1809,(R u56 Z2653 56),Z3906⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1997 101),(R u57 Z2916 57),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z172 76),Z1294,Z2325,Z3209⟩,⟨(R u76 Z501 76),(R u15 Z1573 15),Z2485,Z3602⟩,⟨Z898,(R Z1865 u108 108),Z2677,Z4041⟩,⟨Z1076,Z2042,(R u121 Z2936 121),Z1076⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1133 21),Z2117,(R u121 Z2977 121)⟩,⟨(R Z323 u5 5),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2368 78),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R Z564 u79 79),Z1752,Z2589,Z3670⟩,⟨Z943,(R u37 Z1912 37),Z2799,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1171 85),Z2170,(R u57 Z3117 57)⟩,⟨(R u1 Z408 1),(R u21 Z1461 21),(R u15 Z2391 15),Z3412⟩,⟨(R u78 Z718 78),Z1782,Z2641,Z3821⟩,⟨Z981,(R u37 Z1969 37),(R (R Z2853 u117 117) u120 120),Z4140⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1248 57),(R u37 Z2284 37),(R (R Z3182 u64 64) u190 190)⟩,⟨(R (R Z481 u12 12) u14 14),(R u78 Z1543 78),(R Z2430 u79 79),Z3506⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1814 u97 97),Z2657,Z4018⟩,⟨(R Z1037 u92 92),Z2011,(R u57 Z2924 57),(R Z1037 u92 92)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1310 u28 28) u154 154),Z2335,Z3227⟩,⟨Z505,(R (R Z1600 u79 79) u96 96),(R u57 Z2490 57),Z3612⟩,⟨Z903,(R Z1869 u108 108),(R (R Z2695 u120 120) u124 124),Z4049⟩,⟨(R u21 Z1081 21),Z2050,(R u121 Z2940 121),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1143 21),(R (R Z2138 u44 44) u170 170),(R u121 Z2981 121)⟩,⟨Z363,(R Z1388 u92 92),Z2372,Z3321⟩,⟨(R (R u76 Z613 76) u108 108),Z1756,Z2593,Z3746⟩,⟨Z954,(R u101 Z1933 101),(R u56 Z2811 56),Z4107⟩⟩,⟨⟨(R u1 Z91 1),(R u56 Z1192 56),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R Z429 u137 137),(R u85 Z1475 85),(R u15 Z2398 15),Z3445⟩,⟨(R u78 Z722 78),(R Z1791 u33 33),Z2645,Z3854⟩,⟨(R Z988 u81 81),(R u37 Z1974 37),(R u56 Z2863 56),Z4152⟩⟩,⟨⟨Z139,(R u121 Z1265 121),(R u37 Z2296 37),Z3197⟩,⟨(R u78 Z491 78),(R Z1548 u96 96),Z2450,Z3522⟩,⟨(R u78 (R u76 Z814 76) 78),Z1822,(R u60 Z2661 60),Z4025⟩,⟨(R u21 Z1044 21),Z2022,(R u57 Z2928 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R u76 Z182 76),(R Z1335 u92 92),Z2346,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1724,Z2547,Z3637⟩,⟨Z922,(R u37 Z1879 37),(R u56 Z2764 56),Z4055⟩,⟨(R u85 Z1103 85),Z2064,(R u121 Z2944 121),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1157 85),Z2150,(R u121 Z3038 121)⟩,⟨(R Z376 u136 136),(R Z1392 u92 92),Z2382,Z3327⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z1763 u97 97),Z2606,Z3767⟩,⟨(R Z962 u17 17),(R u101 Z1937 101),(R u56 Z2815 56),Z4117⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1201 56),(R Z2217 u108 108),(R u121 Z3144 121)⟩,⟨(R u65 Z443 65),Z1500,(R u15 Z2402 15),Z3488⟩,⟨(R u15 Z728 15),Z1799,(R u60 Z2649 60),Z3871⟩,⟨Z995,(R u101 Z1987 101),(R (R u56 Z2882 56) u184 184),Z995⟩⟩,⟨⟨Z157,(R u121 Z1277 121),(R u101 Z2311 101),Z3205⟩,⟨(R u78 (R u76 Z497 76) 78),(R u15 Z1569 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3561⟩,⟨Z883,(R (R Z1842 u44 44) u164 164),(R u60 (R u56 Z2665 56) 60),Z4034⟩,⟨(R u85 Z1060 85),Z2029,(R u121 Z2932 121),(R u85 Z1060 85)⟩⟩,⟨⟨Z190,Z1339,Z2356,Z3259⟩,⟨Z532,Z1729,(R Z2562 u178 178),Z3645⟩,⟨Z927,(R u101 Z1895 101),(R u56 Z2768 56),Z4063⟩,⟨(R u85 Z1108 85),(R u57 Z2076 57),(R u60 (R u57 Z2949 57) 60),(R u85 Z1108 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
