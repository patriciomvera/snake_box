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
private def s2518309 : Store4 := (node (node (node (node (node (lf 155655) (lf 522464291522641940) (lf 17249050849) (lf 155655)) (node (lf 7315267629) (lf 140202833862875) (lf 3309947) (lf 7315267629)) (node (lf 1423205656064114732) (lf 7047028777) (lf 125358553464916) (lf 1423205656064114732)) (node (lf 57179973951556) (lf 958517) (lf 57179973951556) (lf 57179973951556))) (node (node (lf 14631256219) (lf 8255152219) (lf 3178789) (lf 14631256219)) (node (lf 12819243183) (lf 123709958095056) (lf 589864) (lf 12819243183)) (node (lf 8523341883) (lf 8389500973) (lf 15772418144) (lf 8523341883)) (node (lf 7315497029) (lf 16577781975) (lf 7315497029) (lf 7315497029))) (node (node (lf 55528894341157) (lf 15101305051) (lf 3277117) (lf 55528894341157)) (node (lf 3691405331) (lf 129757943210210) (lf 125356405981236) (lf 3691405331)) (node (lf 140750240579760) (lf 1076488969238724782) (lf 140750240579760) (lf 140750240579760)) (node (lf 14966972615) (lf 2072701) (lf 14966972615) (lf 14966972615))) (node (node (lf 15436464295) (lf 53332690034775) (lf 3178833) (lf 15436464295)) (node (lf 16376045746) (lf 9076870067985174806694) (lf 589891) (lf 16376045746)) (node (lf 47834058006599) (lf 549502932790951986) (lf 47834058006599) (lf 47834058006599)) (node (lf 14027440332) (lf 9445872510601273245884) (lf 14027440332) (lf 14027440332)))) (node (node (node (lf 9961593105863934074886) (lf 134155184283858) (lf 3195139) (lf 9961593105863934074886)) (node (lf 15906250925) (lf 140202699612375) (lf 12214255632) (lf 15906250925)) (node (lf 12685058221) (lf 1925227) (lf 138552693194836) (lf 12685058221)) (node (lf 1695949) (lf 7852564565) (lf 1695949) (lf 1695949))) (node (node (lf 6375612443) (lf 14967087323) (lf 3227943) (lf 6375612443)) (node (lf 1450033) (lf 6913040483) (lf 15301640232) (lf 1450033)) (node (lf 8523341871) (lf 139104127590605) (lf 15301697636) (lf 8523341871)) (node (lf 15906611405) (lf 8523849851) (lf 15906611405) (lf 15906611405))) (node (node (lf 1368103) (lf 123709890928845) (lf 3227973) (lf 1368103)) (node (lf 12550856883) (lf 1892455) (lf 138550545711156) (lf 12550856883)) (node (lf 17181409456) (lf 60480388137008) (lf 17181409456) (lf 17181409456)) (node (lf 53331750412361) (lf 68726792364093) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 57177826205734) (lf 69825498701911) (lf 3318163) (lf 57177826205734)) (node (lf 4161200178) (lf 860263) (lf 1925187) (lf 4161200178)) (node (lf 56629748359175) (lf 2007251) (lf 56629748359175) (lf 56629748359175)) (node (lf 5704933395) (lf 69827176546366) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 3422724115) (lf 1761367) (lf 3326211) (lf 3422724115)) (node (lf 7449485359) (lf 1843297) (lf 15033171984) (lf 7449485359)) (node (lf 16980091053) (lf 1007723) (lf 126458199326806) (lf 16980091053)) (node (lf 1925327) (lf 16980549845) (lf 1925327) (lf 1925327))) (node (node (lf 158336117121040) (lf 68725718605909) (lf 3244331) (lf 158336117121040)) (node (lf 3288703017) (lf 59930162520133) (lf 16912449576) (lf 3288703017)) (node (lf 17114325167) (lf 1957999) (lf 15772467302) (lf 17114325167)) (node (lf 7449731143) (lf 8523833403) (lf 7449731143) (lf 7449731143))) (node (node (lf 30239321546759) (lf 15101305037) (lf 3227975) (lf 30239321546759)) (node (lf 29140480991253) (lf 495453140528414758) (lf 117659958689846) (lf 29140480991253)) (node (lf 811075) (lf 958563) (lf 811075) (lf 811075)) (node (lf 5436448841) (lf 563017030879117372) (lf 5436448841) (lf 5436448841))) (node (node (lf 10994736881380318609442) (lf 8523620447) (lf 3309923) (lf 10994736881380318609442)) (node (lf 4228358203) (lf 860261) (lf 15301640264) (lf 4228358203)) (node (lf 98531217785703672605851654) (lf 2023635) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14698586323) (lf 9445881521099734106302) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 151738241949714) (lf 6308945990) (lf 3227925) (lf 151738241949714)) (node (lf 4228243471) (lf 53332622934048) (lf 327715) (lf 4228243471)) (node (lf 16980091053) (lf 2056427) (lf 139652339056726) (lf 16980091053)) (node (lf 5436448837) (lf 16443416757) (lf 5436448837) (lf 5436448837))) (node (node (lf 811043) (lf 68725718556749) (lf 3326259) (lf 811043)) (node (lf 3691421747) (lf 4280131071041755430948) (lf 12080185396) (lf 3691421747)) (node (lf 12819341489) (lf 8523735087) (lf 16913358972) (lf 12819341489)) (node (lf 4058707078566841466894) (lf 16980599003) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 88859811084653856798556166) (lf 16980353237) (lf 3244363) (lf 88859811084653856798556166)) (node (lf 522446697188851732) (lf 128108608413863) (lf 12214689846) (lf 522446697188851732)) (node (lf 11953868503918762827842) (lf 1007667) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 5436416017) (lf 9445872513900345131196) (lf 5436416017) (lf 5436416017))) (node (node (lf 128655344124076) (lf 69825364418639) (lf 3342703) (lf 128655344124076)) (node (lf 1548349) (lf 7047258153) (lf 16912449608) (lf 1548349)) (node (lf 44535120453701) (lf 1728691) (lf 44535120453701) (lf 44535120453701)) (node (lf 51132995624981) (lf 9408965512754617893054) (lf 51132995624981) (lf 51132995624981))))) (node (node (node (node (lf 1161964990027153414) (lf 522468140014665748) (lf 141304291885280) (lf 1161964990027153414)) (node (lf 4094009381) (lf 123710025162959) (lf 3342715) (lf 4094009381)) (node (lf 12685107381) (lf 7047028777) (lf 126458065109076) (lf 12685107381)) (node (lf 647245) (lf 8389566565) (lf 647245) (lf 647245))) (node (node (lf 1540250) (lf 6376087635) (lf 3227941) (lf 1540250)) (node (lf 16040468655) (lf 140752589668572) (lf 14227767336) (lf 16040468655)) (node (lf 4228309039) (lf 7315497005) (lf 138553498501216) (lf 4228309039)) (node (lf 7315628109) (lf 16577781943) (lf 7315628109) (lf 7315628109))) (node (node (lf 10773132750418941878306) (lf 139103053766869) (lf 3326269) (lf 10773132750418941878306)) (node (lf 3959840787) (lf 134155989721314) (lf 126455917625396) (lf 3959840787)) (node (lf 17181425852) (lf 7449976913) (lf 17181425852) (lf 17181425852)) (node (lf 16040714439) (lf 68727732019293) (lf 16040714439) (lf 16040714439))) (node (node (lf 26940786663461) (lf 69825498701915) (lf 3178845) (lf 26940786663461)) (node (lf 16376103093) (lf 1908841) (lf 14227767363) (lf 16376103093)) (node (lf 43435608825863) (lf 2023669) (lf 43435608825863) (lf 43435608825863)) (node (lf 1728595) (lf 2089087) (lf 1728595) (lf 1728595)))) (node (node (node (lf 44533509398543) (lf 16376307922) (lf 3227907) (lf 44533509398543)) (node (lf 1433647) (lf 140202699579599) (lf 589840) (lf 1433647)) (node (lf 1548469) (lf 893035) (lf 139652204838996) (lf 1548469)) (node (lf 1794253) (lf 7852564533) (lf 1794253) (lf 1794253))) (node (node (lf 6375858209) (lf 1810525) (lf 3309863) (lf 6375858209)) (node (lf 26941189333009) (lf 106993846205060452603936802) (lf 15435874344) (lf 26941189333009)) (node (lf 17114325179) (lf 139104127590573) (lf 15772450916) (lf 17114325179)) (node (lf 5436465223) (lf 8389615707) (lf 5436465223) (lf 5436465223))) (node (node (lf 30239724216359) (lf 139103322218709) (lf 3260741) (lf 30239724216359)) (node (lf 1482805) (lf 56631493189671) (lf 139650057355316) (lf 1482805)) (node (lf 565315) (lf 60480119504944) (lf 565315) (lf 565315)) (node (lf 5436465225) (lf 563017031416119388) (lf 5436465225) (lf 5436465225))) (node (node (lf 57177826205732) (lf 6510338135) (lf 3162467) (lf 57177826205732)) (node (lf 3691397158) (lf 7047274537) (lf 14227767368) (lf 3691397158)) (node (lf 56630687948871) (lf 2007219) (lf 56630687948871) (lf 56630687948871)) (node (lf 6107619411) (lf 69827176415294) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 5570207763) (lf 51682885648454) (lf 3350935) (lf 5570207763)) (node (lf 4228243495) (lf 53332690051105) (lf 15301640208) (lf 4228243495)) (node (lf 2072765) (lf 1941739) (lf 14362173526) (lf 2072765)) (node (lf 1925339) (lf 16980549813) (lf 1925339) (lf 1925339))) (node (node (lf 303139) (lf 53332555767885) (lf 3260715) (lf 303139)) (node (lf 3288670225) (lf 55531981545509) (lf 17046683688) (lf 3288670225)) (node (lf 140200551866551) (lf 8523735143) (lf 138553901154406) (lf 140200551866551)) (node (lf 5302181903) (lf 8255135803) (lf 5302181903) (lf 5302181903))) (node (node (lf 56628540153895) (lf 16980386013) (lf 3342663) (lf 56628540153895)) (node (lf 33538661720085) (lf 468430992672604198) (lf 123157516910646) (lf 33538661720085)) (node (lf 46734412161093) (lf 958515) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223437) (lf 4612235521360850026556) (lf 6510223437) (lf 6510223437))) (node (node (lf 1925293) (lf 69825364451415) (lf 3342691) (lf 1925293)) (node (lf 4094124083) (lf 7047258185) (lf 15435874376) (lf 4094124083)) (node (lf 127008023109831) (lf 2056403) (lf 127008023109831) (lf 127008023109831)) (node (lf 14698602707) (lf 9445881521099733975230) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 1761463) (lf 14967038151) (lf 3293461) (lf 1761463)) (node (lf 7449600047) (lf 53332622835744) (lf 12080021544) (lf 7449600047)) (node (lf 1564735) (lf 1941613) (lf 125359358771296) (lf 1564735)) (node (lf 6241787981) (lf 17114783975) (lf 6241787981) (lf 6241787981))) (node (node (lf 29140078370853) (lf 12839492374438441861196) (lf 3178813) (lf 29140078370853)) (node (lf 3959857203) (lf 4280113054993776934948) (lf 116560312827956) (lf 3959857203)) (node (lf 17248542909) (lf 110621361574202983892762670) (lf 17046683755) (lf 17248542909)) (node (lf 14027448519) (lf 16980598971) (lf 14027448519) (lf 14027448519))) (node (node (lf 88859811120685952352403462) (lf 16980353229) (lf 3260747) (lf 88859811120685952352403462)) (node (lf 12617949362) (lf 9076870068535266394310) (lf 15772074038) (lf 12617949362)) (node (lf 11953940561512800755778) (lf 811091) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6510223377) (lf 9445872513900345000124) (lf 6510223377) (lf 6510223377))) (node (node (lf 1417261) (lf 6376054863) (lf 3252619) (lf 1417261)) (node (lf 68723570860085) (lf 57731139051561) (lf 17046683720) (lf 68723570860085)) (node (lf 468418346611163204) (lf 9224480056518695862450) (lf 468418346611163204) (lf 468418346611163204)) (node (lf 51132995510293) (lf 141304359002337) (lf 51132995510293) (lf 51132995510293))))) (node (node (node (node (lf 4764852231) (lf 134155184283858) (lf 3162371) (lf 4764852231)) (node (lf 7315234853) (lf 140202833862871) (lf 327696) (lf 7315234853)) (node (lf 1548475) (lf 1908966) (lf 14227955796) (lf 1548475)) (node (lf 745551) (lf 8389566549) (lf 745551) (lf 745551))) (node (node (lf 1802428) (lf 8255168603) (lf 3309861) (lf 1802428)) (node (lf 16040452263) (lf 140752589668560) (lf 14362001448) (lf 16040452263)) (node (lf 69823216672815) (lf 68726792429645) (lf 139653010145376) (lf 69823216672815)) (node (lf 14832771277) (lf 16577650871) (lf 14832771277) (lf 14832771277))) (node (node (lf 10773348923201055662114) (lf 14832853205) (lf 3350935) (lf 10773348923201055662114)) (node (lf 92484965266054652776169490) (lf 134156258156770) (lf 12080472116) (lf 92484965266054652776169490)) (node (lf 140750240579760) (lf 7449976881) (lf 140750240579760) (lf 140750240579760)) (node (lf 16040845519) (lf 68727732019261) (lf 16040845519) (lf 16040845519))) (node (node (lf 468400752277372964) (lf 6510338139) (lf 3277149) (lf 468400752277372964)) (node (lf 1499191) (lf 7047274597) (lf 14362001475) (lf 1499191)) (node (lf 56630687899719) (lf 2056437) (lf 56630687899719) (lf 56630687899719)) (node (lf 5839167571) (lf 69826438225983) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 44533509529617) (lf 134155184283858) (lf 3252619) (lf 44533509529617)) (node (lf 3288719399) (lf 1008928926708973774) (lf 14227767312) (lf 3288719399)) (node (lf 16980091061) (lf 909419) (lf 123159664394326) (lf 16980091061)) (node (lf 1925325) (lf 7852433461) (lf 1925325) (lf 1925325))) (node (node (lf 34087008157710) (lf 53332555817045) (lf 3326247) (lf 34087008157710)) (node (lf 3288719401) (lf 15504023779) (lf 876584) (lf 3288719401)) (node (lf 12819292335) (lf 130307497500845) (lf 138553766936676) (lf 12819292335)) (node (lf 6376005711) (lf 8389615675) (lf 6376005711) (lf 6376005711))) (node (node (lf 25841275035655) (lf 15101305045) (lf 3342661) (lf 25841275035655)) (node (lf 33538661834789) (lf 61029808136231) (lf 12214403126) (lf 33538661834789)) (node (lf 581699) (lf 59380607877168) (lf 581699) (lf 581699)) (node (lf 6510223439) (lf 563017031416119356) (lf 6510223439) (lf 6510223439))) (node (node (lf 385069) (lf 69825498701903) (lf 3195235) (lf 385069)) (node (lf 4161200166) (lf 7047274569) (lf 14362001480) (lf 4161200166)) (node (lf 56630687883271) (lf 2056439) (lf 56630687883271) (lf 56630687883271)) (node (lf 5839151123) (lf 69826371108926) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 46732801122323) (lf 6308946002) (lf 3326223) (lf 46732801122323)) (node (lf 3154436111) (lf 53332555735073) (lf 16912449552) (lf 3154436111)) (node (lf 12685058221) (lf 1958123) (lf 15772336214) (lf 12685058221)) (node (lf 128657491869900) (lf 16443547861) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 319523) (lf 68725987057749) (lf 3309867) (lf 319523)) (node (lf 11879694508) (lf 59930162274341) (lf 100067638165556) (lf 11879694508)) (node (lf 140200551833775) (lf 7449927727) (lf 139653412798566) (lf 140200551833775)) (node (lf 7449862223) (lf 114248139091603012690067514) (lf 7449862223) (lf 7449862223))) (node (node (lf 56627600613383) (lf 139103053717709) (lf 3162443) (lf 56627600613383)) (node (lf 522450545680990244) (lf 495453140528185382) (lf 125356540198966) (lf 522450545680990244)) (node (lf 55531042054213) (lf 1007715) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510223433) (lf 563013732344234044) (lf 6510223433) (lf 6510223433))) (node (node (lf 1925295) (lf 6376087639) (lf 3285391) (lf 1925295)) (node (lf 8254890043) (lf 7047258153) (lf 876616) (lf 8254890043)) (node (lf 14362984647) (lf 2056371) (lf 14362984647) (lf 14362984647)) (node (lf 1744981) (lf 9445881521099197104318) (lf 1744981) (lf 1744981)))) (node (node (node (lf 1753270) (lf 1108007568553951430) (lf 3326235) (lf 1753270)) (node (lf 4058562945784431820814) (lf 53332488618016) (lf 12214255656) (lf 4058562945784431820814)) (node (lf 4228341815) (lf 8389501029) (lf 126458870415456) (lf 4228341815)) (node (lf 7315529805) (lf 17114783959) (lf 7315529805) (lf 7315529805))) (node (node (lf 55528357437477) (lf 123709890978005) (lf 3195197) (lf 55528357437477)) (node (lf 3557187603) (lf 4280131071041755185188) (lf 117659824472116) (lf 3557187603)) (node (lf 17248526513) (lf 140203773452495) (lf 17047576702) (lf 17248526513)) (node (lf 14966989007) (lf 17114816731) (lf 14966989007) (lf 14966989007))) (node (node (lf 127005875364007) (lf 9298167940976811344076) (lf 3293515) (lf 127005875364007)) (node (lf 134153036538034) (lf 9076870068535266394278) (lf 138550679928886) (lf 134153036538034)) (node (lf 11953940565911115702338) (lf 811059) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 101553310987325458780586000) (lf 9445872513899808129212) (lf 101553310987325458780586000) (lf 101553310987325458780586000))) (node (node (lf 3288703013) (lf 8523604055) (lf 3187075) (lf 3288703013)) (node (lf 68723570810925) (lf 860233) (lf 117661971955796) (lf 68723570810925)) (node (lf 57179504164932) (lf 1024117) (lf 57179504164932) (lf 57179504164932)) (node (lf 522468140014780484) (lf 17249067261) (lf 522468140014780484) (lf 522468140014780484))))) (node (node (node (node (lf 4765048839) (lf 14765695186) (lf 3187075) (lf 4765048839)) (node (lf 7315365933) (lf 140202833862863) (lf 12080021520) (lf 7315365933)) (node (lf 16980091067) (lf 1908964) (lf 15772319828) (lf 16980091067)) (node (lf 12175328519692063703106) (lf 8389566517) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 4228128795) (lf 4501428942933745877018) (lf 3211559) (lf 4228128795)) (node (lf 16040583343) (lf 140752589652176) (lf 15033172008) (lf 16040583343)) (node (lf 8523341879) (lf 68726792429613) (lf 126459138850916) (lf 8523341879)) (node (lf 15906513101) (lf 2056315) (lf 15906513101) (lf 15906513101))) (node (node (lf 10773348927599370608674) (lf 16980353243) (lf 3178821) (lf 10773348927599370608674)) (node (lf 12282405043) (lf 134156258181349) (lf 15772057652) (lf 12282405043)) (node (lf 17181425840) (lf 60480388137040) (lf 17181425840) (lf 17181425840)) (node (lf 1712209) (lf 68727731888189) (lf 1712209) (lf 1712209))) (node (node (lf 57177356419108) (lf 53332690001999) (lf 3342685) (lf 57177356419108)) (node (lf 34088551858214) (lf 57731273498665) (lf 15033172035) (lf 34088551858214)) (node (lf 47833655336967) (lf 2007267) (lf 47833655336967) (lf 47833655336967)) (node (lf 6107603027) (lf 69827176546398) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1812111379) (lf 16376365269) (lf 3293443) (lf 1812111379)) (node (lf 4228259887) (lf 1144036915530088654) (lf 14362001424) (lf 4228259887)) (node (lf 1548461) (lf 876643) (lf 125358687682646) (lf 1548461)) (node (lf 1794255) (lf 16980549861) (lf 1794255) (lf 1794255))) (node (node (lf 6509830161) (lf 68725987057755) (lf 3162411) (lf 6509830161)) (node (lf 3288719377) (lf 1876069) (lf 1925160) (lf 3288719377)) (node (lf 17114325175) (lf 139104127393965) (lf 139653278580836) (lf 17114325175)) (node (lf 6375989319) (lf 8523833435) (lf 6375989319) (lf 6375989319))) (node (node (lf 56628003282983) (lf 139103322218701) (lf 3211591) (lf 56628003282983)) (node (lf 33538661834773) (lf 495453140528414790) (lf 116560447045686) (lf 33538661834773)) (node (lf 680003) (lf 1007733) (lf 680003) (lf 680003)) (node (lf 53331750395977) (lf 563017031415988284) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 483375) (lf 6510338127) (lf 3228003) (lf 483375)) (node (lf 1107989974220161190) (lf 7047274537) (lf 15033172040) (lf 1107989974220161190)) (node (lf 98530627489893313900199942) (lf 2023651) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14430150867) (lf 9445881521099734106334) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 151736094466066) (lf 5839142982) (lf 3178773) (lf 151736094466066)) (node (lf 7449468967) (lf 53332622934096) (lf 17046683664) (lf 7449468967)) (node (lf 16980091061) (lf 1925347) (lf 138552827412566) (lf 16980091061)) (node (lf 1679437) (lf 16443547829) (lf 1679437) (lf 1679437))) (node (node (lf 417827) (lf 68725987057741) (lf 3326251) (lf 417827)) (node (lf 1466419) (lf 4280131071041755430980) (lf 12080144436) (lf 1466419)) (node (lf 1144019321196298414) (lf 8523735119) (lf 16912449643) (lf 1144019321196298414)) (node (lf 7449731087) (lf 17114833147) (lf 7449731087) (lf 7449731087))) (node (node (lf 56628540203047) (lf 14832804045) (lf 3195211) (lf 56628540203047)) (node (lf 522450545680990228) (lf 131407277777063) (lf 126456051843126) (lf 522450545680990228)) (node (lf 55531042086981) (lf 1007699) (lf 55531042086981) (lf 55531042086981)) (node (lf 53331750363153) (lf 9445872513900345131228) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 1925307) (lf 8523604059) (lf 3309935) (lf 1925307)) (node (lf 4501284810151336230938) (lf 7047258185) (lf 1925192) (lf 4501284810151336230938)) (node (lf 15436726471) (lf 1859795) (lf 15436726471) (lf 15436726471)) (node (lf 51132995625029) (lf 9445881518900173848766) (lf 51132995625029) (lf 51132995625029)))) (node (node (node (lf 1270064576834265106) (lf 6376104027) (lf 3326241) (lf 1270064576834265106)) (node (lf 11879702695) (lf 141302345474257) (lf 548904) (lf 11879702695)) (node (lf 69823216705591) (lf 8389501005) (lf 15033262176) (lf 69823216705591)) (node (lf 6241755205) (lf 17114783927) (lf 6241755205) (lf 6241755205))) (node (node (lf 55528894308389) (lf 139103322218715) (lf 3244349) (lf 55528894308389)) (node (lf 3959873587) (lf 1099008067021611234) (lf 123157382692916) (lf 3959873587)) (node (lf 12752224432) (lf 140203773452463) (lf 139654889193596) (lf 12752224432)) (node (lf 16040730831) (lf 17114816699) (lf 16040730831) (lf 16040730831))) (node (node (lf 12215238823) (lf 1826911) (lf 3342667) (lf 12215238823)) (node (lf 134153036538034) (lf 9076843046387410583718) (lf 139650191573046) (lf 134153036538034)) (node (lf 1630279) (lf 679987) (lf 1630279) (lf 1630279)) (node (lf 123159329751244) (lf 9335178535360133824700) (lf 123159329751244) (lf 123159329751244))) (node (node (lf 4094042157) (lf 8523604047) (lf 3219847) (lf 4094042157)) (node (lf 1423171021246464044) (lf 860201) (lf 123159530176596) (lf 1423171021246464044)) (node (lf 57179973951558) (lf 958549) (lf 57179973951558) (lf 57179973951558)) (node (lf 522468140014780436) (lf 17249067233) (lf 522468140014780436) (lf 522468140014780436))))))
set_option maxRecDepth 65536 in
private def p2518309 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84a1dac3110769 0xdac071454182ca 0xea41f540db81b6 0x8522a1c12706d7) (w 0xd5c0fe454583ca 0x4c403c45478796 0xd5c1f5412b8256 0x152e1ff82a68a93)) (q (w 0xf761f0836507b9 0x8721f0c10b01bd 0x3aa2a6c39d0516 0x8622a7c2d306ba) (w 0x9c42a1455182ca 0xb041b382c68aa7 0xdc41b983ee8583 0xdc61ac80e8858f))) (q (q (w 0xd7c10a455587d6 0x83c1b482068aaf 0x83e05c80e8840f 0xf3a1b4c1e503fd) (w 0xff41ed45598752 0xedc1ed455b876e 0x4341c9855a8abb 0x15861ff82a28abf)) (q (w 0xaea2b1c2e90695 0xea41f3456586b6 0x15a605c80d88acf 0x15ae109835707cd) (w 0xfa2101c37f0405 0xedc1ec456d8752 0x15761fd855c8adf 0x39a2b4c3810ad1)))) (q (q (q (w 0x117204ac099012a 0x1c40c3843508d2 0x6cc0db856a8133 0x6de08683da8367) (w 0x104c21b456b8726 0xd7415d443780e2 0xeee1dd80788ae3 0x1e22b9c11701bd)) (q (w 0xc6c1ee41338266 0xd7e1af82008aeb 0xa9a21ac43500e1 0xccc16745778456) (w 0x15ee2a482148af3 0x15ce06383930ae5 0xfba2bec1130291 0x11ec205457f876e))) (q (q (w 0x160e00184310b03 0x61c001858108b1 0x161605c80d48b03 0x84a2c3c47b08b1) (w 0x3e406f458984d2 0x162e05c80e681bf 0x41e083811900f1 0x104208cc2710535)) (q (w 0xd6c15b44118826 0xdea2c6c1fd0827 0xfc03240c98192 0x163e1d483ca86f7) (w 0x164601f82fb0575 0x1e22c9c1d50539 0x76c14d43bf877e 0x165e0aa81fc8b2b))))) (q (q (q (q (w 0x102e206840b0005 0x372206c1a10795 0xc040bf4599818e 0x160c038459b83aa) (w 0x10c621880708b07 0x61a2cec355056d 0x40c03c445988b2 0x76c2454103822a)) (q (w 0xd641f5411583aa 0x168611981fc8b3f 0x101620384050005 0xefa203c12f07e1) (w 0xedc1f843bf8632 0x169605c80ea8b47 0x169e1c1831d0795 0xf32104c2590411))) (q (q (w 0xf9a2d4c32101fa 0xc6c15f45ab8672 0x3641ae82b8857f 0x85c1ad82ce8b5b) (w 0x3761ba80dc8b5f 0x1e22d8c33307cd 0x14e408145b3867e 0x43c03c45b5821a)) (q (w 0xe241004105820a 0x16e615482d08b6f 0x150a2ddc35b05a5 0xd5416745bd84fa) (w 0x15de0e38576859f 0x186077809f00c1 0xb822dfc31d0799 0xaf22e0c33102be)))) (q (q (q (w 0x9f429f45c3863a 0x8ac10345c58a2e 0x17260ec81808b8f 0x156204fc09f028d) (w 0x16ec10b455986fa 0x172e13e836a8b77 0x173618182ef09e5 0x85a2e7c3330a05)) (q (w 0xccc2b345d182ca 0x175617083048ba7 0xfc22ebc27d0a89 0x176609581470146) (w 0xa0d3c1a7054d 0x7641a644118822 0x4b404f80ee8bb7 0x6c2eb8514813f))) (q (q (w 0x172e08d85ca825b 0x4ca2ebc16505a9 0xe5c0704133826a 0x4d6199834881c3) (w 0xb4a2eec0f901b5 0xe9c1ef45df8552 0x2cc24a45e18636 0x179605984928bc7)) (q (w 0x179e08380a30b45 0x56c0c385870891 0x38e08680e28b0f 0xdb61fa836d07ed) (w 0x16a1a0c3150681 0xd402c405b806a 0xde01b80c480b3 0x56a062c14b02b9)))))) (q (q (q (q (q (w 0x5340b7415b8296 0x5be0a6817082bb 0x562021c0330085 0xc3419d41598296) (w 0xaae18782aa82e3 0x11a022c0330089 0xe5416140478066 0xcee1cc820a8587)) (q (w 0x6ca1ccc38b0b21 0x4f42f341b384f2 0xfd62078002827b 0x1c2001c4090005) (w 0x10cc03843f7885e 0xde21c803680e3 0x61a204c455030d 0x116c0c3440f88ae))) (q (q (w 0x10ce22e8186885f 0xaaa0c3c45f030d 0x11cc155443988de 0x115e23682aa88ab) (w 0xaaa22dc4710555 0x120c1da42ab88d6 0xed624083b488bb 0x10221fbc47d07ed)) (q (w 0x11f4155440988fa 0x10f623f843c8557 0x103a001c47f0005 0x11fc22b440f88fe) (w 0x106623d841888af 0x10a2211c47b0845 0x11ec224442988f6 0x114623d84508893)))) (q (q (q (w 0x112a21cc47b0871 0x11d4038444b88ea 0x10be23a842e80e3 0xfd220dc4690835) (w 0x11a421943f588d2 0x105622284148867 0x10b220ec4450839 0x1114221442d888a)) (q (w 0x107e222841e8887 0x115201bc445006d 0xe422d44458072 0xaae01c82aa88ab) (w 0x10e222bc03908ad 0x4e409e40398072 0x4f61ae80d88273 0xb1221cc03f0b59))) (q (q (w 0xfc15e445b8636 0xfc2b880d488bf 0x2f405d858288d3 0x11a61c5846888d7) (w 0x16fa236c3870b7d 0x49c107446f8706 0x11ce05c80d688e3 0x8640f681670815)) (q (w 0x9d42194475842a 0xccc261447b84f6 0xbc417e84f088fb 0x1206178850088ff) (w 0x352241c2fd0bb5 0x51a2b8c03f0716 0x50c08381390262 0x11b41ac85708273))))) (q (q (q (q (w 0xae41aa83ca88db 0x79c2c045918706 0x7540c0458183d2 0xd7e1af80d68b5b) (w 0xf741ed80890775 0x13c02a85828113 0x160e1db83f28777 0xf6a071c39301c5)) (q (w 0x46c09f40dd81ba 0x176e09380e88b7f 0x179e0e681d3030d 0x3a22f4c1e703fd) (w 0x16c03245eb8182 0x17be1ce85828bdb 0xb4a2bac22b0ae9 0x9c41f645f180a6))) (q (q (w 0x6a41ed45f3824e 0xd1c2f083e68353 0x17d602880ea8bc3 0x160a2fbc53d0329) (w 0x4841f545f987fa 0xc2c18683468bf7 0x17fe19983468bfb 0x14da300c31d056d)) (q (w 0x180e1858311079a 0x3fa302c3a908dd 0x3d41fb843b8876 0x4fc09784028c0f) (w 0x9bc14d46098292 0x1836204843a8c17 0x181a307c12f07f1 0x181e1ea83cb0622)))) (q (q (q (w 0xd82308c3110795 0xeb41e74613817e 0x185e1ce83f88c2b 0x1866047809107d1) (w 0xd8230dc30f0571 0xc2c308461d81e6 0x187e15483608c23 0xce01a803300cd)) (q (w 0x163201ac07f07a9 0xf2a310c32502ae 0x2342dc46238b3a 0x4342b740918122) (w 0x68c15e46258726 0xc341f34627833e 0xec41f546298622 0x14dc2af853a87d7))) (q (q (w 0x3761c980dc8c57 0x186a316c3270579 0x16741e6461b8616 0x18be0fc83608b3b) (w 0x142a01ac0810069 0x6742a3408184e2 0xeac1e746318332 0x18d60f381fc8c67)) (q (w 0x11622ccc10b0b31 0xd32131c26d04c6 0x6ec0ef4637863a 0xc641f7853c8c73) (w 0x8d426e463b862a 0x8d418e858c8c7b 0xeac1e5463f8712 0xb6c052805e8c83))))))) (q (q (q (q (q (q (w 0x29c1a040a585be 0xb7e0e4860a814f 0x5da321c2890439 0x42406d41c38386) (w 0x4e2322c12b0213 0x167209cc12f073e 0x191e18e859d8706 0xff409c464982aa)) (q (w 0x192e1fe85a28273 0xd32326c1d50535 0x1764082464f83b6 0x9ac2a2410f821e) (w 0x128417684aa8bb3 0x1014223815a8ca3 0x4d617481348ca7 0xa5a32ac2710c99))) (q (q (w 0x75414b465784d6 0x196e135829a8cb3 0x156a2cbc3890b2d 0xf9a32ec11304b2) (w 0x6cc0dc465f866e 0x18020d9c33702c2 0x88c0ff41b98706 0x2e41b04223843e)) (q (w 0x165601785948c03 0x5340be8303093d 0xa1c1b6417d8296 0x198e08580da8cc3) (w 0xf620bec17d09c1 0x13861c783b70222 0x1382332c11b01d1 0x5cc2a6432b8656)))) (q (q (q (w 0xfbc05383f289c3 0x7bc1c88208814f 0x69e0d383dc8413 0x15b21f7c4010545) (w 0x10040db46678666 0x19761c8865c836f 0x15e60a8814d0af1 0x16a334c0c701c1)) (q (w 0x155c075466b8852 0x19be28381948cdb 0x61a338c3a301dd 0x3220d1c1a3043e) (w 0x49404c40c98746 0xd4c0744673823e 0x19d600a841086a7 0x190a235c46b01ad))) (q (q (w 0xa6a0f9c39d03e6 0xb120ebc1d7005e 0x17d4022432d865a 0x10d421883f50846) (w 0x35404283d48c87 0xdd404f467781fa 0xffc0a18105021e 0x85a04fc39f025e)) (q (w 0x862087c0eb000e 0xc742c8467982be 0xfe412f82148cf7 0x19fe17f84988cfb) (w 0x15521b4c37f06d1 0x8d432c4555824e 0x1a0e0de82a68d03 0x15d2172c2e50bbd))))) (q (q (q (q (w 0x93c0d3457581f2 0x19fc0198498834f 0x11560a884548067 0x111201cc1510071) (w 0x544155444582a2 0x5460a884568557 0x6da195c3fd0655 0xc2c0d141b78726)) (q (w 0x115e1c5845e8347 0x16321afc38d06bd 0xe14310445f8712 0x6e617881b88933) (w 0x18c221cc38b0871 0x9e40d9458d870a 0x11ce1c084728367 0x163224cc2390931))) (q (q (w 0x72c0d9458d8472 0x177e01f85688367 0x18861168233030d 0xaa401f838b0575) (w 0x17362e686508577 0x11a42cb857508ad 0x244032445785ee 0x15d601986528123)) (q (w 0x3aa318c3fb0afd 0x91c2b5465180a6 0x78c106456b8772 0xd4409e46538426) (w 0x61c11881fc827b 0xd4601984110aea 0x7f233fc0c101d5 0x5c2206c239081a)))) (q (q (q (w 0x105c00b4685812e 0x11a343c033080a 0x9ac28c468980fa 0xbc2c9468b84e2) (w 0x9f4093857a8b27 0xb8418a85b28af7 0x1a0c15145b38736 0x1a3612983de8d07)) (q (w 0x1a3e04680970695 0x3b232fc3570cbd 0xdc41f44691824e 0x1a56229816e8d27) (w 0x1a5e1b383770419 0x1a6614d819b0531 0x10121ddc0330775 0xcc00144058066))) (q (q (w 0x160601985808007 0x102a208c0330821 0xcc1fa440b8066 0x10d6019843487eb) (w 0x10c221bc033086d 0xcc1fb44318066 0x1c6019807087ef 0x181a23ac03308e9)) (q (w 0xcc04c46078066 0x19ce01986728133 0x19d2235c03308d5 0xcc32146758066) (w 0x190e0e480988067 0x1a6e02283f50849 0x65234ec1d50695 0x10440c3469f8a42)))))) (q (q (q (q (q (w 0x3ac1ae82d08d43 0x1a6c06a46a380a6 0xf9c0d683468d37 0x34c15e46a5866e) (w 0xe040aa82f70402 0x59c33a844485ef 0x98422c46a782ca 0xe7431d46a984ce)) (q (w 0x1a822fbc1950bee 0x12416e463b82a6 0x14f4345836a85bb 0x1a2e108811b025e) (w 0x1a2c355c20f09b5 0xfc03546ad8236 0x1164228816e8d5f 0xc641c983d88d63))) (q (q (w 0x14c07343d98626 0x2e433246b38172 0x1ad6017829c8ccb 0x2d235bc271052d) (w 0x26205ac07500e6 0xff41ec43218642 0xf6603a85390b6a 0x150a2dac4110d29)) (q (w 0xe54162469584be 0x1aee1cd864a8d73 0x80a2cfc59f01cd 0x21c15c46bd81a6) (w 0x55415d46bf8106 0x16ee0b685ba8577 0x1b061d582310795 0xf3223cc43708f1)))) (q (q (q (w 0x9a414b46c38752 0xe7c20346c583aa 0xa5a203c3150632 0x2ec06a46c7845e) (w 0x55411886348d93 0x1540b682e48c6b 0xe4c08b868c80ab 0x102a08bc3130632)) (q (w 0xf7a172c43100a2 0x19b21c9c113071e 0x87c1e5468d80a6 0x3ec1e646cb8756) (w 0xce421846cd875a 0x101e1ff84068d9f 0x6e615481550371 0xd1a07bc0bb01ed))) (q (q (w 0x1b4618f83cb0336 0x183a0a0c10b0281 0x183e18a8319073e 0x103208bc1170a71) (w 0x384295440d83ca 0x172c09f80f908de 0x11be06383a9016a 0x11bc369c01b0a29)) (q (w 0x1b56085813e88df 0x1d408b846f026e 0x45e1f180b500ee 0x11be20080b50af9) (w 0x8ac09682070a0d 0x172c09f80f9079e 0x11bc29c83a9016a 0x1b4c08b84c70702))))) (q (q (q (q (w 0x4b423884da825b 0x45e2908117098e 0x522096c24d040d 0x148405a83ff0216) (w 0x51a237c1170a7a 0x101c1ff84db0cca 0x148405a846f098e 0x14e208bc1170a7a)) (q (w 0x1a2c0a0440786d6 0x2d42b985390806 0x136a0a0c1170522 0x50629e81410af6) (w 0xccc2d8835505a1 0x51c089840286ab 0x45c14880b5027e 0xc1c11583928807))) (q (q (w 0x45c18983190d8a 0x14c41d182db09ee 0x16240af84f70a82 0x46c35685490a72) (w 0xc5423884db0806 0x45c29e8269062e 0xb820a0c141098e 0xa3430742db86c6)) (q (w 0x84414881930322 0x16ca146c141022e 0x1dc03980490cf2 0x19b40298531062e) (w 0xa3426d811704d6 0x1b4c039c4af0282 0xa3605a86d48283 0xfe4298821b05c1)))) (q (q (q (w 0x3ac29e8053073a 0xc5418c805f0bb6 0x136c257831700ea 0x136c14684c70172) (w 0x1cc28a811b0282 0x15cc203853c80bf 0x506146805f025e 0xf3429583270869)) (q (w 0x1441ec80e107ea 0x2dc05f80c10096 0x3a41b880ed026e 0xc2403b807506a6) (w 0x136c146805f09d2 0x1aaa03ac4af0282 0x17c03985150036 0xe6202fc075098e))) (q (q (w 0x1d601f8155027a 0xd3209bc5dd00bd 0xfc033413d810e 0x2d42df80e88283) (w 0x136c05c805f01f2 0x131c03985150036 0x5542b2405f826e 0xc5418c8616816b)) (q (w 0x17c12f80730a2a 0x4dc09d8022826f 0x84138853d0bee 0x1cc28a805f04be) (w 0x64c0c8818d00ee 0x1c0344021822e 0x6b41a5402382de 0xc7c1a6405f836a)))))))) (q (q (q (q (q (q (q (w 0x119411d40738b1a 0x61411d4077885e 0xdfc1188632822f 0x61c31a816e826f) (w 0x55c0fe413b88a6 0x1ac046805a830b 0x1c033418d80ce 0x43420080dc8323)) (q (w 0xf7c1d383e681bb 0x64e1d683cc821b 0x11c034806d00b5 0x512023c18d0d12) (w 0xed41b041ad8152 0x19c34480688437 0x2b401a8606851b 0x1c42204307869a))) (q (q (w 0x10340c340718202 0xc2613982790752 0x772189c1610d41 0x2dc1f041dd8166) (w 0x13142948361072e 0x26218ac311061e 0x10c218bc16b009e 0x3d41b043198cd6)) (q (w 0xc44187836086a7 0x6ac0d88346861f 0x6c60a981868357 0x115a1c9c3b10bf5) (w 0x47c1f543b182aa 0x112c0b0815a876b 0x8ec23184650812 0x10cc22a43d9833e)))) (q (q (q (w 0xf9e0b0816507c3 0x161c223816b0555 0xf1c1b083e702b6 0x86a0b5c19f07b2) (w 0x86e0b083e70866 0xaae05880ad0861 0xfae11c823108b1 0x147c26c809f0a75)) (q (w 0x27c28d44038042 0x19a203c02109aa 0x5f42058431011a 0x23607d86c880cf) (w 0x1bc07a861f00b5 0x45e0c18116881b 0x5f41dd806700c9 0x61c216805a80cb))) (q (q (w 0x27202dc16102ca 0x66c0c04067812a 0x119c0fd82210476 0x162c0478068812b) (w 0x61c1d980330096 0xec04a81fd02a6 0x2560b080b903ca 0x3d4080807f00d5)) (q (w 0x25605c809501aa 0xfac1d581b103f9 0xc3c3538361012a 0x58421f81e50172) (w 0x2760d083d4812b 0x149425f855f0a45 0x60e31584c481eb 0x2f410d835301ad))))) (q (q (q (q (w 0x59c0f283e70626 0x54c0b383128363 0x540f282170437 0x64410b422184ea) (w 0x9d40c386750323 0x55c189c1e504f6 0xe7c09785f886a7 0xe3c1ed43b389aa)) (q (w 0x14921d9c3b70766 0x4bc2c143bb8802 0x94c26943e7873e 0xece1f381130766) (w 0xecc29282530545 0x27c29143b384be 0x10be010853f09ba 0xeea203c4070a5d))) (q (q (w 0x10bc1d983bb87fa 0x151413e854504d6 0x68c05e84108767 0xfc0ff843901b2) (w 0x3660be81e504f6 0xdfc06c861b06a5 0x79401f819102fa 0x87c354823a8347)) (q (w 0x119c0d181fd0c4e 0x36400a86750816 0xecc01f861b0322 0x15140be81e506fe) (w 0xd4e1ec82168347 0x9a42c381b1042d 0x88c0cf835304ce 0xdfc18781ff0402)))) (q (q (q (w 0x16d20d8c1e50172 0x85c075826980a6 0x2e40f2827b0442 0x2e41878353802a) (w 0x9a21ecc17d03ca 0x79410b80eb012a 0x5420586750172 0xdfc1ec81fd022e)) (q (w 0x15140d8867508ce 0x68c0f280b9021e 0x2562a2826b02fa 0x45e313821f0475) (w 0x79408b83d903f9 0x5f433a8467007e 0x1aa43108184822f 0x19d4205811704ce))) (q (q (w 0x25401f8569002a 0x68c05c830f021e 0x15140be81e506fe 0x45e13e8402812b) (w 0x45c0c2c27b030d 0x2f60be80bd0822 0x35c08bc16b042d 0x8d405e816b861e)) (q (w 0x80411181ff0472 0x2f61bf81e502fa 0x26402680ad00d1 0x68e1e08602809b) (w 0x1340d8c1af042d 0x5f405d80cd0346 0x2f40b581910076 0x88c0ff8239046a)))))) (q (q (q (q (q (w 0xdfc0f2817d0402 0xc2c0d08312809b 0x33c1ac81fb07a6 0xc4a05ec17d01a2) (w 0x180c066c23902fa 0x34406780bd03fa 0x1340f283c106fe 0xc3c0be8220817b)) (q (w 0x4bc1f940d183ca 0x34c1ea416b873e 0x3f4032818c8347 0x109c0d180d501f6) (w 0x56c0d0817d0006 0x5f433a844d01a2 0x79405e830f002a 0x19602681fb06fe))) (q (q (w 0x5f40d882210b0d 0x4dc04e81e5061e 0x7ec032819101a6 0x1341bf81e5017a) (w 0x612032c545012a 0xb204ec17d0cea 0x7c055808f0062 0xe41b083ad0132)) (q (w 0x1c0b6800500d2 0x61c20f841d042e 0x5f41f5830f02fa 0x8d41bf81e5061e) (w 0x27413d8239043e 0x87c11c80cd0076 0x2f4187806503fa 0x15141bf804d002a)))) (q (q (q (w 0x362002c1e5012a 0x126430d81910626 0x7941bf8005007e 0x1604a854502fa) (w 0x88c06b8235022d 0xdfc18781ff0402 0xb5200fc1e50172 0x9ec1f5404d80a6)) (q (w 0x102c1bf830f00cb 0x2e4087801f002a 0x7f204ec17d03ca 0x5f400f809d06a6) (w 0xdfc18780950a8a 0x140f280b9021e 0xdec047858a803f 0x3f41fa84350096))) (q (q (w 0x15a406a801501f6 0xc3c087801f007e 0xdfc04a80050172 0x11a002c17d03ca) (w 0x59c10b401f8ba2 0x1a8404ac1b10b0e 0x7a04ec27504f6 0x2542c384250856)) (q (w 0x7e13a827b08f6 0x38c26583e70969 0x19a429440958776 0x9ec0c180768157) (w 0x67c115822304fa 0x7941bf81ff0402 0x86c2da40bd82fa 0x12fc12983ee819b))))) (q (q (q (q (w 0x84322814281a3 0x97c07180d081a7 0xffc08580d281a3 0x34426485230b8a) (w 0x8409540d18422 0x1e6010807881b3 0x40a083c021020d 0x8408241038042)) (q (w 0x45e0108132820b 0x222095c0210329 0x8432240898042 0x4e601081388267) (w 0x5a010c021013d 0x20c2f6409f8cfe 0x10b407f806d006a 0x5bc2278453087a))) (q (q (w 0x2ac26c4035842e 0x106c00b406d898a 0x85c003828d084a 0xd41ea40ab8002) (w 0x113c0a88361075a 0x85c066816f0022 0x7c0a981a10156 0x7ec036827b04ea)) (q (w 0x15140be837f03ca 0x102200fc0050766 0x5c03684170362 0xd3201ac17d0002) (w 0x1b61a38171015a 0xfac2118429008d 0xd413e827b0806 0x7c0fe821f0472)))) (q (q (q (w 0x141bf81e50766 0x7e2ec854502fa 0x40a01ac0b10695 0xffc06981470146) (w 0xd421a404786da 0x5e4342804b023a 0x161c23b867f0bd6 0x9f40be847b013a)) (q (w 0x85c2a2827504f6 0x37a01ac1e5003e 0x14a41e980b7072e 0xc2c18884c5061e) (w 0x6840cc8306813b 0x1764068809d006a 0xdfc00281fb0a8a 0x2c41a4403583ca))) (q (q (w 0xd8408e83c3086a 0x184a04ec0110bd6 0x27400b40a3875a 0x11dc04f86850096) (w 0xfac23d84190072 0x9f413d80d10472 0x7f42ec817d000a 0xdfc0f2801f006a)) (q (w 0xdfc0f283150a8a 0x166426f401f800a 0x2762cc84d2806b 0x11e1ff8133008d) (w 0x101c1cb8035013a 0x51c1ba8060806b 0xffc1cf812f02d6 0xd425f84b50996))))))) (q (q (q (q (q (q (w 0x151412f800504fa 0xd62ec801f0592 0x14c33f85bb0d0d 0x7c0be8005006a) (w 0xd611a8368803f 0x198c25f85610995 0x79401a81ff0456 0x151412f800506fe)) (q (w 0x9ac05e4035803e 0x7c0028545006a 0xf5200fc54504fa 0x3fa01ac31d0bba) (w 0x24404c40618d7e 0xc5c048409d862e 0x6bc04e86b08123 0xad41938191042e))) (q (q (w 0x4dc1e783d5075a 0x165c24c817d0a8a 0x7c1bf81e503fa 0xd841d68060813b) (w 0x400886b10552 0x10642218217002e 0x27e0be8459030e 0x6441b080110d0d)) (q (w 0x89436582b50562 0x9ec04f401182fa 0x1514002809d0022 0x7940fe85970932) (w 0x461b4801f06fe 0x440fd8647003d 0xc4004802c813b 0x2c006802c8013)))) (q (q (q (w 0x1034004818100d2 0x107c07f806f01e2 0x1ac420a842d0886 0x3c10b81af0276) (w 0x87c0be81e50002 0xaa41ae82390a8a 0xf2415e803d056e 0x14008823503f6)) (q (w 0x1022004c01f06fe 0x2400b841704f6 0x151410f817d013a 0x2600880050472) (w 0xd8406180910869 0xaa415c83c3064e 0x13c19a85b88017 0xeb430e8192801b))) (q (q (w 0xf415a800d0132 0x85c35882a90016 0x410f817d0866 0x3e1fb843a801b) (w 0x8e42a2827b0019 0x794004820102aa 0x3600f837f0022 0x85c01181dd00d9)) (q (w 0x118402a8191056a 0x1024228840b08ee 0x5f40f284590866 0x3413d801f02aa) (w 0x80411c8545043e 0x4411a81e50012 0xad4005400d86fe 0x30c0308217079a))))) (q (q (q (q (w 0x85a005c2a906c2 0xea4000800b0d62 0xda005c17d0866 0xad41b083cd01e6) (w 0x2c20881910566 0x9e41d483090886 0x241008155001a 0x794008821f0472)) (q (w 0x5f4002854506fe 0x198c2624009803e 0x2600280090017 0x262006c2750d61) (w 0xf43164017823a 0x6bc3588155002e 0x17ac10b804b00a6 0xdfc0f280010cfe))) (q (q (w 0x7c004849902fa 0x192016c545043e 0x7940c880318816 0x44016854502fa) (w 0x15140be8030806f 0x5a016c011005a 0x85c07681af0246 0xdc01e802d00a2)) (q (w 0x2424c817d03ca 0x1514008821f003e 0x10ba004c0050016 0x14135827d012a) (w 0x2e004854504be 0x85c02981af0019 0x5f40f280010cfe 0x9ec13a84588003)))) (q (q (q (w 0x5a006c15702fa 0x6bc011808f04ea 0x15410b80ed007a 0x114420580510322) (w 0x55c0be8001001a 0x7941bf859703fa 0x62a2800b003e 0x97c06e85610a7d)) (q (w 0x8ac2ec80f50a8a 0x2e00280090002 0x97c00583ef0991 0x8ac2ec80f50a8a) (w 0x9f400280090002 0xfec15140018a8a 0x1407184c48017 0x600480010a6e))) (q (q (w 0x43a002c047094d 0x3633a80098172 0x12008c0010965 0xdfc01a40058002) (w 0x7c0238522803f 0x84004849c803f 0x12640ff81870cea 0x79425884a70936)) (q (w 0x7c0be800106fe 0x9ac13d827504be 0x9ac00240118022 0x15c16a400584be) (w 0xf140bc836108aa 0x1cc1a583490aea 0xdb40a283310152 0x10d433280f907ea)))))) (q (q (q (q (q (w 0x19dc1fa869b01f6 0x8424e80b90012 0x5413584a707fe 0x7fc0fe80050936) (w 0xdfc0f284b30962 0x5f4008825f0002 0x7942cb84a0800b 0x94c2ad40118002)) (q (w 0x12a4253838f0226 0x14008826b0002 0x32002c0010966 0xd6406a400d83ca) (w 0x7e16580588023 0x72011c33106d9 0x4253401d8422 0x174255402d84d6))) (q (q (w 0x12a406d81030372 0x42408b80ef01c2 0xe7c06380010942 0x2c258401d803a) (w 0x97c016801d0002 0x126a005c0050456 0x5a005c00b0002 0x83c239812301fa)) (q (w 0x127200ec187001a 0xc601680010042 0x5f410f827b0039 0x2c01880050472) (w 0x109c00f8360803b 0x54006800308ba 0x48c08e819f0402 0x83c03b80eb042e)))) (q (q (q (w 0x87c000801d04f6 0x240168291000a 0xc40be80b903ca 0x4259800b06fe) (w 0xe3c2ae40038a8a 0x2617b859c800b 0xe2a2827d0005 0x352005c33907d1)) (q (w 0xce41a4400d810a 0x7e2148458803b 0xa016c19b02f5 0xb3a000c001095a) (w 0x186400e40038666 0xcd402b82d0803b 0xd618f83208063 0xde19e839b0c61))) (q (q (w 0x11e11f824f0255 0x15611c82310131 0x22202bc08300e1 0xcac06c40618142) (w 0x156a037c3f300cb 0x7142c140738226 0x18ea03bc3b707e2 0xe3430040858296)) (q (w 0x23e17f84a08113 0x1aea048c2ff0965 0xbfc24d4095867e 0xbf40478000813b) (w 0xba4000409f8002 0x44406c80948143 0x96c1eb4095820e 0xec06a40ab8652))))) (q (q (q (q (w 0x30e1be858e817b 0x1602055c38f0155 0xbec15d40c7829e 0x3461c385a8819b) (w 0x165206ac3830b85 0xffc06940dd84e2 0xd6185803481a7 0x16a06fc37d079d)) (q (w 0x31c1a8405b82ce 0x16e0a6805a818f 0x16da063c385018d 0x6a42b740f582aa) (w 0x41e23c817081ff 0x130a047c2fd011d 0x93c337410985d2 0x1840a4410f847e))) (q (q (w 0x2ec06b40618286 0x3ac003821881af 0xfc01d8032822f 0x44c20080608067) (w 0x5f405c80328077 0x1860f582148067 0x105c00c413384e6 0x1b3a00cc17d080a)) (q (w 0x7441a6834b0646 0x85209dc4590556 0x2cc034414783da 0x52e00c84728293) (w 0x15c20a8c2590049 0x2e432841578172 0x1a340b284a082b7 0x92c34141678432)))) (q (q (q (w 0xde143803682d7 0x5420a0c0530281 0x53c10941518226 0x78c10a414d829a) (w 0x5b60298354829f 0x14ea0b7c3330d45 0xab418241718c52 0xd3418d82c50582)) (q (w 0xbf426641838166 0x63612f8218830b 0x64617981550c7d 0x64e294803f0c35) (w 0x37a0cac1d50bf9 0x7bc10e4199846a 0x144c00d84d88337 0x68e02582e48343))) (q (q (w 0xd220d4c3010d39 0x7820d7c31d05ea 0xf720c5c18b031e 0x27c25e41118222) (w 0x62c15341b18976 0x17520c5c401047e 0x2a0dcc15f0662 0x6c14741c58252)) (q (w 0x62c20082a30d06 0xb820c5c2530272 0x7461d0821d06ee 0x5da0eec39d0c61) (w 0x176c29a41e58376 0x1a4a100c0b902b6 0x12cc2558333024e 0x2cc2b142138402))))))))) (q (q (q (q (q (q (q (q (w 0x135c24e84890666 0x130a109c21309be 0x12d4265849b02de 0x71c0c585cd0426) (w 0xd020b7c401054a 0x17bc0ee8131037e 0x1004152816f0802 0x5bc141812a82df)) (q (w 0x12220b7c23f049e 0x132a0a4c49d0292 0xb8c0a485a50d22 0xddc0e880a50092) (w 0xdc152821d037e 0xe84023828302e6 0xde0c5840102de 0x1a0c08981a703c1))) (q (q (w 0xdc20082a70802 0xe0425d403781c6 0xd3c1ea404786fe 0xcdc1f640a587a2) (w 0x3f405e414984da 0x134404f84ce817b 0x5ce0ec818282df 0x60e1d683ab0069)) (q (w 0x77604f815109fd 0x84e14582890255 0xb20d8c1510361 0x54205402d833e) (w 0x86e0f481fe833f 0x87e14b802b0539 0x8861ce83fd0afd 0xa92111c26f052d)))) (q (q (q (w 0x151a112c3ff050a 0x1902118c153063e 0x116c1e5423b845e 0x93e09386b2847f) (w 0x82a118c2390461 0xea42d34239872a 0x5b6175816c84b3 0x34407e80410021)) (q (w 0x55400440118716 0x58400f80588013 0x1061ab8216803f 0x1661c480b503f9) (w 0x2d60e782370539 0x4aa0acc44902b1 0x68a0e7c257048a 0x69409541fd81f6))) (q (q (w 0x1520dec229037a 0xebc2d84217866e 0x113c228840f04c6 0x1560908054848b) (w 0x3a131c0bf0345 0xd3208fc11f024a 0x12fa058c3010162 0x5dc0f94125844a)) (q (w 0x12f400084ba83e7 0x8ac0e386b684cf 0x132a134c253097e 0x6c40df82690442) (w 0x91c0954221837a 0x12f2110c221034a 0x90409542698036 0x5ca139c1a504db))))) (q (q (q (q (w 0xad426082ad05b6 0x1ac2e4834d0092 0x121c24d80b300d2 0x71c13981bf0376) (w 0x195a139c4b9013a 0x12fc1158279838e 0xe840cd428384e6 0x63c12e8283097a)) (q (w 0x6f413981df0c72 0x15b2139c221034a 0x15b2141c12708fa 0xb1c2a6428d824e) (w 0xd2c08d81ac851f 0x156423e866701f2 0x7940df828f0996 0x71c14f82410256))) (q (q (w 0x2740d281bd0456 0x88426482730986 0x12d4043811e83cb 0xe942ac85ff0cce) (w 0x7bc2a6821d0996 0x77c31c818f04ba 0x8ac0e384c503ca 0x130c04e81a5037a)) (q (w 0x47e11084c904e6 0x8ac08f82790979 0x6f412684be837b 0x47c25e80010976) (w 0x6ec147411f813a 0x44c1ef41bb837e 0xe740328076837b 0xff41ce806e80cb)))) (q (q (q (w 0x6fe01b81b080df 0x84a0efc3fd00c9 0xff41db806f0156 0xcc40d6834880df) (w 0x54c2d041e58c96 0x84e2de84b482a7 0x876152811f0545 0x8ac24385930971)) (q (w 0x4b425f4221840e 0x872110c2210483 0x99404c425d87fe 0x926124812a84e7) (w 0x29a13cc37d0d85 0x8f412440a7877a 0xc7420980f4847b 0xdd407740f582aa))) (q (q (w 0x8ea077c39f07f2 0x27c252423b8706 0x55422f42498946 0xa7e2bd850a851f) (w 0x190a088c32f0221 0x1a6414c829b045e 0xdac04d85668533 0x43e125810e8537)) (q (w 0x8e2125c3870d99 0xa2c0dd423983de 0xa9e1c286c08377 0x2f201dc2530075) (w 0xbbc02640bd870e 0x1660aa80588557 0x5020a6c14d08e9 0xc0409d414185ce)))))) (q (q (q (q (q (w 0xac617f84b08277 0x2e219800b0869 0xace18783e106c1 0xad626686690971) (w 0xc0c24e86690935 0x1fc13c42b5856a 0xea41c083ce856f 0x27c28042bb81f2)) (q (w 0x159c1a18296857b 0x3cc07880e8858b 0x27c0a8850281e7 0xbc32d42c78a22) (w 0xc7c30642cb83b6 0xf3c1e580f3010e 0x12c40a884a2810f 0xa8c0d282a4859f))) (q (q (w 0xb5617d86ae85a3 0x161216dc0530a9d 0xac400042e58702 0x79c0f480848563) (w 0x1ad2042c20303fe 0x75425c41db83b6 0x97425f41ff869a 0x97611084ba8407)) (q (w 0x12fa0dfc1bf0991 0x12e40aa81bf0b5a 0x30a12ec25d05ea 0x7fc12042e78456) (w 0xc7417a821104ce 0xf403541ff84ba 0xdac2d580f1001e 0x49426583a90c0a)))) (q (q (q (w 0x12ec17a84c5046a 0x9740ff84bd0442 0x3c14784b8801f 0x12ec12e831d05ea) (w 0x12e2007c1c70442 0xf611084bb0322 0xa8411582590995 0x97c01e84bf024a)) (q (w 0x12f41a681c7001e 0x97418e82f503fe 0x3c0598486801f 0xc7411d85e6801f) (w 0x3c600784c0807b 0xe5413e814f0415 0x6c25e809f0976 0x3c624d80f10996))) (q (q (w 0x4aa092c00f0935 0x3220a7c395065a 0xb0a03cc079077e 0x39415a8267055a) (w 0xb640e080ee8193 0x3c409284c10192 0x53c1df40c982ea 0x78c33e4175877a)) (q (w 0xe5425e814f00f2 0x324170805d02ea 0x39415a82670746 0x3c409284c1055a) (w 0x7c4114820c80f3 0x3c40ba83f900f2 0x39415a8267072a 0xe8c06482e100ba))))) (q (q (q (q (w 0x17609284c1055a 0xa1c25f81d7090d 0x8ac11f407984be 0xfe41b983a7041a) (w 0x1741ca837d00f2 0x6c426480f10746 0xad413384b9055a 0x17609284c101ca)) (q (w 0xde416182d70ce1 0x130415a8267055a 0x82c02e80e5024a 0x130415a8267072a) (w 0x4bc00d80e5024a 0x6741e5405d81e2 0x12e203cc237052e 0x9ac02e84c30aa2))) (q (q (w 0x8425f40c984d2 0x9fc02a40f18192 0x26415b834880ab 0x9fc0908129006a) (w 0x11f433386d104ee 0x130c25b84c50752 0x4240c584c906fa 0x42606484bf00ba)) (q (w 0x424078c0f10995 0x4242e980f08213 0x1740c584c90986 0x12d202ec0c9097e) (w 0x32625f805d0aa6 0x2c2078c1d50d6d 0xcdc156809908b6 0xed42f084c30672)))) (q (q (q (w 0x8cc116829302da 0xe3c08980f10456 0x12dc26280c90992 0x3c26084bb096a) (w 0x126c0ea805d013a 0x12e425f8655097e 0x8d413282968163 0xdc404340c983aa)) (q (w 0x12d425b84c5043e 0xa5c064826f00ba 0x1bc26481d5046a 0x130405884cb0972) (w 0x11c04e800f04ce 0x88424d84bf0976 0x27c10384ba801f 0x3c2a5811f097a))) (q (q (w 0x8f41438202808f 0x27c25d8291008e 0x11e265800f097a 0x132c02382850439) (w 0x132c00783ff001e 0x1be0c780a6808f 0x1a42043c1bf001d 0x17425a81d10092)) (q (w 0x12d434a8331008e 0x29e043804700ba 0x11c043805d0425 0x11a053c0a7097a) (w 0x12d40538087051a 0x17425a828300ba 0xa82043c047010e 0x5fc0e3834305ce))))))) (q (q (q (q (q (q (w 0x11c1b5825f001e 0x49c25c808702be 0x274023805d096a 0x11c02e84b5051a) (w 0x40c007c00f037e 0xfdc05f80e8808f 0xae403e80430842 0xef41f940438552)) (q (w 0x54415e405d8736 0xfa40da800a810f 0x197c339400b86d6 0x17041a5409d8a92) (w 0xc2d840a782f6 0x2c606082628007 0x2fe28b82b10a11 0x37a037c28900dd))) (q (q (w 0xa8a060c0fb075a 0x24c02b40c9849a 0x15e07580e901e6 0x24e28c809f0a15) (w 0x8d406182710589 0x3ce12580988187 0x40e09081290131 0x143a084c1dd0a19)) (q (w 0xa0402e4087810e 0xfc2e3859080bb 0x4961308060823f 0x53e18e83830c45) (w 0x3ca0b6c1cf040d 0x7e400440f381a2 0xbcc18e814f01ea 0x3a405880ec8013)))) (q (q (q (w 0xcf433040b182fa 0x5f407e81fc81db 0x12840aa84a281eb 0x5d6128826c829f) (w 0x5ee17985dd0c91 0x64619e828b0afd 0x4aa0cec2610d8d 0x4aa0d8c24704b6)) (q (w 0xf320dfc24304aa 0x361c380fd001a 0x3a0e0c1e70131 0x6ec0ba410b8216) (w 0xc40218348838f 0x12a42bf82a90662 0xa2c25585cd0236 0x4ac0c8807700ca))) (q (q (w 0x157c2b5831b04b6 0xff425680cb0c4a 0x9241ce84a306fe 0x76c24240318cba) (w 0x17e2032c22b0087 0x792065c39d0cca 0xa24095811101b2 0xe7417880cb0516)) (q (w 0x1974018800f0492 0x44c1fe83dd0636 0x194039838f0952 0x19610f820e8063) (w 0x3c250807383aa 0x7bc103833b0456 0x128c11a80428223 0x12cc01884b10222))))) (q (q (q (q (w 0x12840b3801e8087 0x48c03c84ad093e 0x86433680e906ae 0x155c08b8215024a) (w 0xc4258837d04d6 0x7e2598043094a 0x1274135801b0949 0xc40eb84848063)) (q (w 0x165424240318942 0x44600d849c8087 0xa9200fc01f0061 0x7c25384b307fe) (w 0xa1c0ba854a8063 0x7c25384b30062 0x27c09684a28063 0x129c2598285094a))) (q (q (w 0xffc0644117803e 0x45c00f84a70966 0x12940e382a28193 0x45c06484a3013e) (w 0x129c25983ff0062 0x9c4021401f803e 0x42524031803e 0x416740438946)) (q (w 0x45e0c781f28193 0x49629b81510a09 0x168c19881ad0351 0x59e1cd809507fa) (w 0x46c06c807b0161 0xd6c0bc839880f7 0x85410c83470a02 0x6dc18d8329001e)))) (q (q (q (w 0x174087812b07ba 0x59c198825f0212 0x1ec2d180770b06 0xff404a83b70736) (w 0x5441e081250422 0x40a8829f0002 0x6ea03bc3c10192 0x3a03dc22507fe)) (q (w 0x34c00740c981b6 0x366331800e81a7 0x3a06dc0e1001d 0x19a400740e181c6) (w 0x3e0bd800e81c7 0x59e08982530049 0x1a94153801d01e5 0x40a00ec3a9063a))) (q (q (w 0x1342081c27f04ee 0x83c06c4175824e 0x34a0bac17509a2 0x3e40ba8093041e) (w 0x34c049417989a2 0x37a069c10b02ea 0x11141d680a303f2 0x55c02884110346)) (q (w 0x1acc2398015017a 0x42e1bf80b90b16 0x1394289817901a6 0x13f42688167017e) (w 0x11143174179894a 0x14c1d6867501be 0x55c07581a300a2 0x2e42398015017a)))))) (q (q (q (q (q (w 0x2fc272851301a6 0x13f41bf84d102ce 0x3e40a14051894a 0x5d404983ff00a2) (w 0x84028c1790236 0x1240dc82c081a7 0xc6c1a5817f06ce 0x120c0ec817300d2)) (q (w 0x123c075c2fd0166 0x8c417e801d0a1e 0x5d61bf851309ca 0xea415386a501e5) (w 0x4fc02a82ba82f3 0xd142b3856d0236 0x144c054861902f2 0xdfc11882fd09ca))) (q (q (w 0x4d202ac3a901a2 0xe8c2888305057e 0x1540ba836306de 0x1394289801d0a1e) (w 0xdfc11882fd00a2 0x2fc069809309fa 0x38c028401d82ce 0x13f400e800f0a1e)) (q (w 0x13b42528167017e 0x143400ec12d001f 0x69c341812a80a3 0xd742f840558802) (w 0x13ac0b280d381ce 0xea073c05305de 0x13aa01dc481071e 0x140c27e803b00ee)))) (q (q (q (w 0x14e02980d28077 0x14c08d80230099 0x8940d285608047 0x3c2864053850a) (w 0x123a069c1f5046a 0x13b4103822b0b26 0x1994064413580a2 0x59c107804682cf)) (q (w 0x162a023c11b0262 0xd204dc0970136 0x60c0cc80fb04ca 0x26c14b834d00be) (w 0x2a427681a903aa 0x129406982ff09ca 0x17e0fa800f0a1a 0x22c0c181cd043d))) (q (q (w 0x4140cc80a50216 0x143402f813f01f2 0x144c0fa80d3001e 0x129428c804709ca) (w 0x17c09a84fc80bf 0x2540ad851080bf 0x17c28b83fd0286 0x3642528519008e)) (q (w 0x17e0d5817e808f 0x129a045c37d0795 0x572018c12d0062 0x6ac0ea81d3048a) (w 0x2961748333068e 0x129c052831b0379 0xc1d38007006e 0x12b417483550b62))))) (q (q (q (q (w 0x12c41c784a5093e 0xc425185d3013e 0x150c0884003803e 0xc40478043003e) (w 0xe9c19b82b2814b 0x1612069c3df021a 0x26c04c807f00fa 0xc6c1a3834d066e)) (q (w 0xa5c116811301a6 0xed425381d502a6 0x127c256801f006e 0xc4251804306fe) (w 0x20c1af407d8172 0x7dc0fc809d0ad2 0x79c0ea82970466 0x7c01b807d094e))) (q (q (w 0x10c157849f095a 0xc425184a1011e 0x294258838f0006 0x29407084b08007) (w 0x23c02181110006 0x9c425340038062 0x1094022808c80fb 0x7140798433006a)) (q (w 0xea4068827704fe 0x1f40c584b10462 0xdfc157849f095a 0x38c01884a30942) (w 0x36a001c01f0006 0x127407480b9016e 0x127400f81270006 0x9fc0c340038006)))) (q (q (q (w 0x11c4064404584ee 0x129407c801b093a 0x7c1d4809f01be 0xc425182530962) (w 0x7a03ec0030456 0x8ac078401f87c6 0x12cc250807d094e 0x212001c003003e)) (q (w 0x129a00fc38d033e 0x2425880370b5a 0x128c0a7838901b2 0x12a425082f30062) (w 0x1af402c407d8006 0x1f423f804280b3 0x3a001c0310006 0x10e0fa8031813e))) (q (q (w 0x150203ec40102d5 0x8c1ad809307ca 0xc07382ab0be2 0xec0b282ed031a) (w 0xdc021800f09d6 0x13b2007c07d0802 0x544275809f006e 0xee402a402385fa)) (q (w 0x156200839107b6 0x173c04380050a15 0x594001804d0282 0x13f4275803b00ee) (w 0x10c087802300aa 0x384089800f006e 0x3e08e820e800b 0x8e14c82df04e5)))))))) (q (q (q (q (q (q (q (w 0x123a01dc63d099d 0x1342021c48d013e 0x1342026c0050316 0x11e1f18139008e) (w 0x202ac1c307f1 0xc7428d407785fe 0x1f605980eb0906 0x2160f680f50b49)) (q (w 0x52a00cc0190ad1 0x2e42fa81ed010a 0x7e402c8468810b 0x1661d8815500ea) (w 0x1d627680a109e5 0x5ba043c3b701fd 0x27c092408d82a2 0x1be1ce806e811f))) (q (q (w 0x41a04ec39b0321 0xe1411840a5861a 0x326178867a816f 0x2a004c3870011) (w 0xdfc10d400b8616 0xffc096809281a7 0x36c2bd801c81b7 0x37e0a6843081b7)) (q (w 0xdac094812101a2 0x137c1d480d904fa 0x134426684dd09b2 0x36e1ff840101b6) (w 0x4ea070c6970d71 0xe4c0b8814d0266 0x5f400183e304fa 0x4b427740e38366)))) (q (q (q (w 0x5f41c0843300f2 0xa6c21a8567066e 0xea4068827d0726 0x27c275815109f2) (w 0x38c13e806109ea 0x1e618e811e80c3 0x6c401240e385f2 0x57c16d84d2804b)) (q (w 0x45c34f854d0036 0x143427f81ef0a3a 0x81a073c4ef05fa 0x18406c40eb84ae) (w 0x3d62eb84ee81e7 0x2b40d7809706f5 0x13bc03e849081ff 0x84408485230736))) (q (q (w 0x3d203ec0f30a4a 0x147402782ef066a 0x35a027c00300fa 0x1f400140d781f6) (w 0x97c19880ee80fb 0x13bc0b282190b5e 0x14740798525025e 0xb404540ef80fa)) (q (w 0x6d40068017063e 0x16bc10c804103d6 0x147c27380e90ba2 0x13c10881090a46) (w 0x14740b280d90172 0x3bc26984ef00fa 0x1f428e82e90092 0xb4c1ad85d0801b))))) (q (q (q (q (w 0x13bc0b282ed001a 0x92006c07d0a3a 0x42404a8017813a 0x140c584ce804b) (w 0x89402981e0805b 0x174095404180f6 0x45c095404f81da 0x1372029c05300f6)) (q (w 0x17629f8533049e 0x143203dc19509e9 0x4268400d801a 0x7ec0c0407d899e) (w 0x11cc02b85688117 0x75405c829d0116 0x754045821e80af 0x4f204ec20f08e6))) (q (q (w 0x48c038407f80fe 0x27403f820f023a 0x8d4039407183aa 0x1fe0e4822280e7) (w 0x135a04ec01b09b9 0x76c24540e98036 0x6c26740ed846a 0x3ce0e6860a81df)) (q (w 0x4aa044c1e90111 0xedc0ef806f0156 0x21c09540ab87fa 0xff40ef838f00de) (w 0x1474050850c80df 0x15c0178494810f 0x961fe802480af 0x262004c1550011)))) (q (q (q (w 0x18dc008824b015e 0x11240c080c5063a 0x3cc05a822f08b2 0xbf40ea802f00ca) (w 0x33426a4011891a 0x6c08984cd00de 0x2860b4859a80df 0x1be074806f0005)) (q (w 0xbfc02c80ab0a4d 0x27c023815b07fa 0x11c037815b09e6 0x116202cc003013e) (w 0x28403f8265003e 0x8d40be8681016e 0x1dc0d0809d00df 0x3b427c409d8006))) (q (q (w 0x1d204ec059013a 0x27405f800300de 0xc03b81a100b2 0x135c00d851080df) (w 0x1be001807700de 0x56c299807309e5 0x166037800300b2 0x21a00ac01501a5)) (q (w 0x134a037c0590036 0x16428e806f02b6 0xc402980598006 0xff400b405380b2) (w 0x3da00bc053012a 0x2b401a818301f6 0x1b42cd800700d2 0x10cc22c8477003e)))))) (q (q (q (q (q (w 0x1fc10f82650052 0xa7434080b702fa 0x133400fc2ff03aa 0x8440d082c907c6) (w 0x137402984d30076 0x7a014c003002e 0x67c235401f846a 0x72c0b1817e8077)) (q (w 0xa600d802880b3 0x13e429b82ff00ad 0x5e0148003002e 0x7340e9803d018d) (w 0x17d403980650822 0xdfc30880b902fa 0xa400b8235002a 0x111405140178006))) (q (q (w 0xec33a81f90862 0x102a01dc37f08e6 0xf1c21880390112 0x19a01dc03b01f6) (w 0x12c04d80ad0246 0x304218403d8172 0x560be80150816 0x177c01f81fb01a9)) (q (w 0x17d401e80150076 0x2e417f80bd02fa 0x147c0128523002b 0xc02982c9002e) (w 0x11c00bc0410052 0x13b2012c00300ee 0x144c16483e3003e 0x2fc00180770a1a)))) (q (q (q (w 0xc400b8053004a 0x182200bc0d9002e 0x48c218401f8152 0x8a012c0b1023a) (w 0x5c0774023816a 0xa406580d88053 0x13fc2ca848c8063 0xc6018825f002e)) (q (w 0x138c282801109d5 0xa4018850909fe 0x46020801701b2 0x13f427f82cb0919) (w 0x16a014c0170022 0xc60ea868f033a 0xee13580850429 0x142400b802d0051))) (q (q (w 0x842674053802e 0xfd2010c0170052 0x13c0cb847b028e 0x46c21a815b0a06) (w 0x17d4107803d001e 0x14c05c80bd07fe 0x1414271801109fa 0x8401480170006)) (q (w 0x18c07c82e48023 0x83c08d85a5028a 0xd41a440178152 0x362010c275014a) (w 0x2e405e40118022 0xd607d86148053 0x14e1ce80550335 0x7bc27081bf0409))))) (q (q (q (q (w 0xd9410540558722 0x1332029c1ef00a6 0x14c08d820f0b36 0x440cd800302be) (w 0x5dc0c480e7073a 0x66c00181f50422 0x192029c011073a 0x13e426e81d50b8e)) (q (w 0x16e03c84d480af 0x15c071859b09e1 0xe740cd815f00aa 0x4402980030472) (w 0x146c071852280af 0x4402a823900ae 0x36400d80530006 0x8e402d40418082))) (q (q (w 0xa2c0b6801080a7 0x6c26f40418082 0x156020864d04e2 0x193413880710a15) (w 0x1560ca80550082 0x193414e82350101 0x156020805503aa 0x454020811909f5)) (q (w 0xbc24b405580aa 0x374244402f8082 0x15e02a802f0036 0x40202dc1270291) (w 0x22c23985690106 0x16c31040678886 0x8d414983b500ce 0x5c40be8057052a)))) (q (q (q (w 0x15401780410526 0x15c078802e80af 0x11c427d402f80aa 0xbc00d84cd0082) (w 0x133c1388554805f 0x104017850b0036 0xbc00d8184805f 0x15e020809080ab)) (q (w 0x49c19882dd0b3d 0xe8415682710be6 0x15c17185cd08fe 0x85a017c055005e) (w 0x3f421840558672 0x12c019405781f6 0xc04059806b00d2 0xb1c299404b828e))) (q (q (w 0xb6016850880b7 0x137a026c04d0a2d 0x14fa002c0050316 0x19e108809302a2) (w 0xcdc02a85e90131 0x35c21b80450ace 0x2ec15940458702 0xe041b5800b04fe)) (q (w 0x1542b3400b8752 0x7e400581210206 0x3442ac8279026e 0x7041b0400b8752) (w 0x33c0cf803900b2 0x11400580fb00ae 0xea40688381038a 0x1442004c009016e))))))) (q (q (q (q (q (q (w 0x145a005c5350082 0x64a01cc53f0082 0x10429240458702 0x23426e40558a1a) (w 0x1ae026850c80b3 0x1ac02080050a49 0x10428740058072 0x23c289406d8a5e)) (q (w 0x1c6008809280df 0x1ac04f81510059 0x40c2d8402d8212 0x199c36880d10af2) (w 0xea41c0833305d2 0x8ac18d80e080e7 0xd61c080350496 0x1d605e835901a1))) (q (q (w 0x145a03bc03709b9 0x30c28c408182a2 0xe610480388107 0x15428e824f09a5) (w 0x82401740558006 0x17401b8055010b 0xde00180410422 0x15600180410401)) (q (w 0x10426f8073006d 0xde02a84d709b2 0xe610884710071 0xc94113807f0131) (w 0x9c00983c50792 0x55c2ef811f0056 0x4740d1806d0046 0x83c2d282390246)))) (q (q (q (w 0x5f42a9853b09f6 0x10401c80290422 0x11c400240138006 0x4e00980058422) (w 0x11c411c80e300d9 0x4e10880030026 0x142a002c005005e 0x4e020801308e2)) (q (w 0x4c01b82c90029 0xa32011c0050006 0x8e0028023061a 0x4c011853b0029) (w 0xdc16480410006 0x2142694005800a 0x4e002807709ba 0x1400980530005))) (q (q (w 0x5400484ce802b 0x137c01b82c902fa 0x1426684d90082 0xc17f801b0026) (w 0x51c0198018800b 0x83c007826b0246 0x26002806f0006 0x2428b80470a31)) (q (w 0xc00285f508e2 0x1402c80b903ea 0x125412f804a8013 0x46c02d804f05a2) (w 0xc107800f02b6 0xffc002805900de 0xb4238806709f2 0x164004800d00d6))))) (q (q (q (q (w 0x17c04c4009800a 0x4e0be80fb0792 0x18c22480c5014d 0x16142d280250092) (w 0x19411b822f0026 0xab4276803d03aa 0x2c1cd81f50a1e 0x1464289802902b6)) (q (w 0x1400183810aa6 0x2c07180028017 0x2c01d80028017 0x144005c07b03ea) (w 0x3c06f4013800a 0xc014820f0246 0x13cc075804e802b 0x8200cc4fb07fe))) (q (q (w 0x36c00b801504f6 0x46c091815b0032 0xa40be820f001e 0x3400184710026) (w 0x3e00480050016 0x18442fe83ff0aed 0x34238800f0a76 0x241c080050016)) (q (w 0x5840a684588017 0x196411582370ca6 0xe540b98488801f 0x2c03c84d5099a) (w 0x1f2004c0030012 0x14008809308e2 0x1404040098012 0x132005c00509fa)))) (q (q (q (w 0x3740384013800a 0x1400581f5001a 0x1400581f50086 0xd418c400b8026) (w 0xb342878097000e 0x166c31b869d00d2 0x75403a848f0166 0x24072800309da)) (q (w 0x14006800b0a26 0x4404184fc800f 0x14005800d000e 0x1252003c005003a) (w 0x54400184f902e6 0xb2c245400b872a 0x9ac0074013800e 0x4c003819d02fa))) (q (q (w 0x1ec1ca81150016 0x562005c005001a 0x3540648057046e 0x13c401f846d01fe) (w 0x1140a8800109f2 0x14b2007c003000e 0x4e00185e305aa 0x166c18f803100d1)) (q (w 0x39424985e50c9e 0xc00380450012 0x18dc07c801e802b 0x24009801508da) (w 0x1400681d50006 0x340a8800b001e 0x142a002c12d000a 0x4002801100c2)))))) (w 0x36400182ff000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2518309 : (runProg 5 (evenMask 217) (s2518309,get4 s2518309 0) p2518309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h56 h59 h60 h64 h66 h76 h78 h92 h96 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u78 (R u76 (R u66 Z496 66) 76) 78)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u15 Z724 15)
  have u80 := (R u96 (R u78 (R u76 Z815 76) 78) 96)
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
  have u75 := (R (R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92) u108 108)
  have u68 := (R (R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92) u108 108)
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u76 (R u68 (R u66 Z178 66) 68) 76)
  have u84 := (R u76 (R u68 (R u66 Z181 66) 68) 76)
  have u100 := (R u76 (R u68 (R u66 Z182 66) 68) 76)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s2518309 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2141 u44 44) u170 170),(R u96 Z3306 96),(R u1 Z9 1)⟩,⟨(R u21 Z1080 21),Z2411,Z3871,(R u21 Z1080 21)⟩,⟨(R (R Z1524 u14 14) u32 32),(R u56 Z2666 56),Z4116,(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u164 164),(R u60 (R u57 Z2950 57) 60),(R (R (R Z1844 u4 4) u44 44) u164 164),(R (R (R Z1844 u4 4) u44 44) u164 164)⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u37 Z2284 37),Z3488,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u85 Z1157 85),(R (R Z2483 u80 80) u108 108),(R (R Z4022 u84 84) u100 100),(R u85 Z1157 85)⟩,⟨(R u15 Z1569 15),(R u56 Z2768 56),Z4136,(R u15 Z1569 15)⟩,⟨(R u37 Z1911 37),(R u121 Z3039 121),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z901,(R u78 Z2359 78),Z3602,Z901⟩,⟨(R u57 Z1251 57),(R (R Z2590 u82 82) u98 98),Z4042,(R u57 Z1251 57)⟩,⟨(R u96 (R Z1654 u92 92) 96),(R Z2855 u120 120),(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨(R u101 Z1995 101),Z3158,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u84 84),Z2383,Z3689,(R (R (R Z985 u67 67) u81 81) u84 84)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u92 92),Z2646,(R Z4079 u100 100),(R (R (R Z1338 u74 74) u82 82) u92 92)⟩,⟨Z1770,(R (R (R u57 Z2929 57) u59 59) u185 185),Z1770,Z1770⟩,⟨(R (R (R Z2060 u72 72) u100 100) u120 120),Z3210,(R (R (R Z2060 u72 72) u100 100) u120 120),(R (R (R Z2060 u72 72) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨(R Z323 u5 5),(R (R Z2166 u74 74) u108 108),Z3319,(R Z323 u5 5)⟩,⟨(R u85 Z1106 85),Z2420,(R Z3902 u72 72),(R u85 Z1106 85)⟩,⟨(R u96 Z1537 96),Z2700,Z4122,(R u96 Z1537 96)⟩,⟨(R u101 Z1889 101),(R u57 Z2954 57),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u15 Z728 15),(R u101 Z2304 101),Z3501,(R u15 Z728 15)⟩,⟨Z1182,(R u57 Z2490 57),(R Z4026 u84 84),Z1182⟩,⟨(R u15 Z1573 15),Z2796,Z4142,(R u15 Z1573 15)⟩,⟨(R u101 Z1939 101),(R u57 Z3106 57),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z936,Z2366,Z3635,Z936⟩,⟨(R u121 Z1274 121),Z2594,Z4048,(R u121 Z1274 121)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,⟨Z2016,Z3178,Z2016,Z2016⟩⟩,⟨⟨(R (R (R Z1014 u4 4) u28 28) u148 148),Z2388,Z3756,(R (R (R Z1014 u4 4) u28 28) u148 148)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u60 (R u56 Z2652 56) 60),Z4092,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩,⟨Z1775,(R u121 Z2933 121),Z1775,Z1775⟩,⟨(R u57 Z2074 57),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),Z2170,Z3327,(R u1 Z414 1)⟩,⟨(R u21 Z1133 21),Z2435,(R Z3909 u72 72),(R u21 Z1133 21)⟩,⟨(R u96 Z1541 96),(R u37 (R u21 Z2720 21) 37),Z4126,(R u96 Z1541 96)⟩,⟨(R u101 Z1896 101),(R u121 Z2978 121),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R (R (R Z803 u12 12) u14 14) u32 32),Z2335,Z3521,(R (R (R Z803 u12 12) u14 14) u32 32)⟩,⟨(R u56 Z1195 56),Z2547,(R Z4032 u84 84),(R u56 Z1195 56)⟩,⟨(R u96 Z1588 96),Z2806,Z4149,(R u96 Z1588 96)⟩,⟨(R u37 Z1970 37),(R u57 Z3118 57),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z944,(R u78 Z2370 78),Z3645,Z944⟩,⟨Z1296,(R (R Z2616 u59 59) u179 179),Z4055,Z1296⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u57 Z2916 57),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u56 Z2023 56),(R (R Z3182 u64 64) u190 190),(R u56 Z2023 56),(R u56 Z2023 56)⟩⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),(R u15 Z2392 15),Z3773,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u21 Z1449 21),(R u60 (R u56 Z2658 56) 60),(R Z4106 u100 100),(R u21 Z1449 21)⟩,⟨Z1788,(R u121 Z2937 121),Z1788,Z1788⟩,⟨(R u121 Z2096 121),Z3259,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u12 12) u14 14),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3415,(R (R (R Z481 u2 2) u12 12) u14 14)⟩,⟨(R u21 Z1143 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3981 u84 84),(R u21 Z1143 21)⟩,⟨(R u78 Z1546 78),(R u101 (R u85 Z2746 85) 101),Z4132,(R u78 Z1546 78)⟩,⟨(R u37 Z1906 37),(R u121 Z2982 121),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z2346,Z3561,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u57 Z1239 57),(R Z2563 u178 178),(R Z4038 u100 100),(R u57 Z1239 57)⟩,⟨(R u96 Z1634 96),(R u56 Z2815 56),Z4159,(R u96 Z1634 96)⟩,⟨(R Z1983 u167 167),(R u121 Z3137 121),(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨Z959,(R u78 Z2374 78),Z3665,Z959⟩,⟨(R (R Z1312 u28 28) u154 154),Z2630,Z4059,(R (R Z1312 u28 28) u154 154)⟩,⟨(R Z1734 u2 2),(R u57 Z2925 57),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u56 Z2030 56),Z3206,(R u56 Z2030 56),(R u56 Z2030 56)⟩⟩,⟨⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2399,Z3825,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1500,(R u60 Z2662 60),(R Z4112 u100 100),Z1500⟩,⟨Z1819,(R u121 Z2944 121),Z1819,Z1819⟩,⟨Z2124,Z3263,Z2124,Z2124⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z2143 u44 44) u170 170),(R (R Z3311 u120 120) u124 124),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u21 Z1081 21),Z2413,Z3872,(R u21 Z1081 21)⟩,⟨(R u96 Z1527 96),(R u60 Z2667 60),Z4117,(R u96 Z1527 96)⟩,⟨(R u37 Z1873 37),(R u57 Z2951 57),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u74 74) 78) u80 80),(R u37 Z2287 37),Z3491,(R (R u78 (R (R Z718 u70 70) u74 74) 78) u80 80)⟩,⟨(R u85 Z1159 85),(R (R Z2484 u80 80) u108 108),(R Z4023 u84 84),(R u85 Z1159 85)⟩,⟨(R u15 Z1570 15),(R u56 Z2769 56),Z4139,(R u15 Z1570 15)⟩,⟨(R u37 Z1913 37),(R u121 Z3040 121),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R Z904 u2 2),Z2361,Z3604,(R Z904 u2 2)⟩,⟨(R u57 Z1254 57),(R (R Z2591 u82 82) u98 98),Z4043,(R u57 Z1254 57)⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u56 Z2862 56),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩,⟨(R u101 Z1996 101),Z3166,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z990,Z2385,Z3742,Z990⟩,⟨(R (R (R Z1340 u74 74) u82 82) u92 92),Z2647,Z4081,(R (R (R Z1340 u74 74) u82 82) u92 92)⟩,⟨Z1772,(R u121 Z2930 121),Z1772,Z1772⟩,⟨Z2064,Z3211,Z2064,Z2064⟩⟩⟩,⟨⟨⟨Z363,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3321,Z363⟩,⟨Z1129,Z2425,(R (R Z3906 u72 72) u100 100),Z1129⟩,⟨(R u96 (R u78 Z1538 78) 96),(R u37 (R u21 Z2710 21) 37),Z4123,(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u101 Z1891 101),(R u57 Z2955 57),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u15 Z734 15),Z2329,Z3505,(R u15 Z734 15)⟩,⟨Z1188,Z2511,(R Z4027 u84 84),Z1188⟩,⟨(R u96 Z1583 96),Z2797,Z4143,(R u96 Z1583 96)⟩,⟨(R u37 Z1959 37),(R u57 Z3111 57),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z941,Z2367,Z3637,Z941⟩,⟨Z1288,Z2610,Z4049,Z1288⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2017 56),(R (R Z3179 u64 64) u190 190),(R u56 Z2017 56),(R u56 Z2017 56)⟩⟩,⟨⟨(R (R (R Z1015 u4 4) u28 28) u148 148),(R u15 Z2389 15),Z3765,(R (R (R Z1015 u4 4) u28 28) u148 148)⟩,⟨(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R u56 Z2654 56),(R Z4103 u100 100),(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155)⟩,⟨Z1782,(R u121 Z2934 121),Z1782,Z1782⟩,⟨(R u57 Z2076 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328,(R u1 Z415 1)⟩,⟨(R u21 Z1140 21),Z2439,(R Z3910 u72 72),(R u21 Z1140 21)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R u101 (R u85 Z2736 85) 101),Z4127,(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u101 Z1901 101),(R u121 Z2979 121),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z2340,Z3522,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u56 Z1201 56),Z2551,(R Z4033 u84 84),(R u56 Z1201 56)⟩,⟨Z1592,(R u56 Z2811 56),Z4152,Z1592⟩,⟨(R u37 Z1971 37),(R u57 Z3124 57),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨Z945,(R u78 Z2371 78),Z3651,Z945⟩,⟨Z1305,(R (R Z2618 u59 59) u179 179),Z4056,Z1305⟩,⟨Z1723,(R u57 Z2918 57),Z1723,Z1723⟩,⟨(R u56 Z2025 56),(R Z3183 u190 190),(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩,⟨⟨(R u85 Z1064 85),Z2394,Z3774,(R u85 Z1064 85)⟩,⟨(R u21 Z1452 21),(R u56 Z2659 56),(R Z4107 u100 100),(R u21 Z1452 21)⟩,⟨Z1808,(R u121 Z2940 121),Z1808,Z1808⟩,⟨(R u121 Z2102 121),Z3260,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R u76 (R u75 Z548 75) 76),(R u75 Z2214 75),Z3418,(R u76 (R u75 Z548 75) 76)⟩,⟨(R u21 Z1144 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4017 u84 84),(R u21 Z1144 21)⟩,⟨Z1553,Z2753,Z4133,Z1553⟩,⟨(R u37 Z1907 37),(R u121 Z3036 121),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z894,(R Z2353 u14 14),Z3598,Z894⟩,⟨(R u57 Z1242 57),(R Z2565 u178 178),Z4039,(R u57 Z1242 57)⟩,⟨(R u96 Z1636 96),Z2832,Z4160,(R u96 Z1636 96)⟩,⟨(R u101 Z1985 101),(R u121 Z3138 121),(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z962,(R u78 Z2375 78),Z3666,Z962⟩,⟨(R (R (R Z1335 u74 74) u82 82) u92 92),Z2641,Z4060,(R (R (R Z1335 u74 74) u82 82) u92 92)⟩,⟨(R Z1735 u2 2),(R u57 Z2926 57),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u56 Z2031 56),Z3207,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩,⟨⟨Z1076,(R u15 Z2400 15),Z3854,Z1076⟩,⟨Z1507,Z2663,(R Z4113 u100 100),Z1507⟩,⟨(R (R Z1839 u44 44) u164 164),(R u121 Z2945 121),(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩,⟨Z2135,Z3293,Z2135,Z2135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z2164 u98 98) u108 108),Z3317,(R u1 Z101 1)⟩,⟨(R u21 Z1083 21),Z2414,(R (R Z3900 u72 72) u84 84),(R u21 Z1083 21)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R (R Z2698 u84 84) u100 100) u120 120) u124 124),Z4118,(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u37 Z1879 37),(R u57 Z2952 57),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R (R u78 (R (R Z723 u70 70) u74 74) 78) u80 80),(R u37 Z2290 37),Z3495,(R (R u78 (R (R Z723 u70 70) u74 74) 78) u80 80)⟩,⟨(R u85 Z1168 85),(R (R Z2486 u80 80) u108 108),(R Z4024 u84 84),(R u85 Z1168 85)⟩,⟨Z1571,Z2770,Z4140,Z1571⟩,⟨(R u101 Z1933 101),(R u121 Z3041 121),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R Z906 u2 2),(R u78 Z2362 78),Z3613,(R Z906 u2 2)⟩,⟨Z1256,(R (R Z2592 u82 82) u98 98),Z4044,Z1256⟩,⟨(R u96 (R Z1656 u80 80) 96),(R u56 Z2863 56),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u101 Z1998 101),Z3167,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R (R Z1011 u28 28) u148 148),(R u15 Z2386 15),Z3746,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1341,(R u60 Z2649 60),Z4083,Z1341⟩,⟨Z1773,(R u121 Z2931 121),Z1773,Z1773⟩,⟨(R u57 Z2067 57),Z3231,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨Z373,(R (R Z2168 u74 74) u98 98),Z3322,Z373⟩,⟨(R u21 Z1130 21),(R Z2430 u79 79),(R Z3907 u72 72),(R u21 Z1130 21)⟩,⟨(R u96 Z1539 96),(R u37 (R u21 Z2716 21) 37),Z4124,(R u96 Z1539 96)⟩,⟨(R u101 Z1892 101),(R u57 Z2956 57),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R (R u15 (R Z745 u11 11) 15) u143 143),Z2330,Z3506,(R (R u15 (R Z745 u11 11) 15) u143 143)⟩,⟨(R u56 Z1189 56),(R u121 Z2516 121),(R Z4028 u84 84),(R u56 Z1189 56)⟩,⟨(R u96 Z1584 96),Z2798,Z4146,(R u96 Z1584 96)⟩,⟨(R u37 Z1960 37),(R u57 Z3112 57),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z942,(R u78 Z2368 78),Z3641,Z942⟩,⟨Z1293,Z2613,(R Z4053 u100 100),Z1293⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2019 56),(R (R Z3180 u64 64) u190 190),(R u56 Z2019 56),(R u56 Z2019 56)⟩⟩,⟨⟨(R u21 Z1044 21),Z2390,Z3767,(R u21 Z1044 21)⟩,⟨(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R u60 Z2655 60),(R Z4104 u100 100),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155)⟩,⟨Z1785,(R u121 Z2935 121),Z1785,Z1785⟩,⟨(R u57 Z2080 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨Z469,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3390,Z469⟩,⟨(R u21 Z1141 21),Z2450,(R Z3916 u72 72),(R u21 Z1141 21)⟩,⟨(R u78 Z1543 78),(R u101 (R u85 Z2742 85) 101),Z4128,(R u78 Z1543 78)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z2980 121),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z2341,Z3524,(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z2560,Z4034,(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z1597,(R u56 Z2813 56),Z4153,Z1597⟩,⟨(R u37 Z1972 37),Z3129,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z946,Z2372,Z3661,Z946⟩,⟨(R (R Z1310 u28 28) u154 154),(R (R Z2619 u59 59) u179 179),Z4057,(R (R Z1310 u28 28) u154 154)⟩,⟨Z1726,(R u57 Z2923 57),Z1726,Z1726⟩,⟨(R u56 Z2028 56),(R (R Z3184 u64 64) u190 190),(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩,⟨⟨(R u85 Z1068 85),(R u15 Z2395 15),Z3823,(R u85 Z1068 85)⟩,⟨(R u21 Z1456 21),(R u56 Z2660 56),(R Z4108 u100 100),(R u21 Z1456 21)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R u121 Z2941 121),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨Z2117,Z3261,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R (R u75 (R (R Z564 u67 67) u73 73) 75) u79 79),(R Z2217 u108 108),Z3449,(R (R u75 (R (R Z564 u67 67) u73 73) 75) u79 79)⟩,⟨(R Z1154 u151 151),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4018 u84 84),(R Z1154 u151 151)⟩,⟨(R u15 Z1565 15),(R u56 Z2764 56),Z4134,(R u15 Z1565 15)⟩,⟨(R u37 Z1908 37),(R u121 Z3037 121),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z896,Z2356,Z3599,Z896⟩,⟨(R u57 Z1245 57),(R Z2567 u178 178),Z4040,(R u57 Z1245 57)⟩,⟨(R u96 Z1647 96),Z2849,Z4161,(R u96 Z1647 96)⟩,⟨(R u101 Z1986 101),(R u121 Z3143 121),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z980,Z2376,Z3668,Z980⟩,⟨(R (R Z1336 u82 82) u92 92),Z2642,Z4063,(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z1737 u2 2),(R u57 Z2927 57),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2033,Z3208,Z2033,Z2033⟩⟩,⟨⟨(R u21 Z1077 21),(R u15 Z2401 15),Z3866,(R u21 Z1077 21)⟩,⟨Z1518,(R u60 (R u56 Z2664 56) 60),Z4114,Z1518⟩,⟨(R (R (R Z1842 u4 4) u44 44) u164 164),(R u60 (R u57 Z2947 57) 60),(R (R (R Z1842 u4 4) u44 44) u164 164),(R (R (R Z1842 u4 4) u44 44) u164 164)⟩,⟨(R (R Z2138 u44 44) u170 170),(R u96 Z3294 96),(R (R Z2138 u44 44) u170 170),(R (R Z2138 u44 44) u170 170)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R (R Z2165 u74 74) u98 98) u108 108),Z3318,(R u1 Z104 1)⟩,⟨(R u21 Z1085 21),Z2416,(R Z3901 u72 72),(R u21 Z1085 21)⟩,⟨(R u78 Z1536 78),(R (R (R (R Z2699 u84 84) u100 100) u120 120) u124 124),Z4119,(R u78 Z1536 78)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R u57 Z2953 57),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u15 Z727 15),(R Z2299 u173 173),Z3500,(R u15 Z727 15)⟩,⟨(R u85 Z1170 85),(R (R Z2487 u80 80) u108 108),(R Z4025 u84 84),(R u85 Z1170 85)⟩,⟨(R u15 Z1572 15),Z2771,Z4141,(R u15 Z1572 15)⟩,⟨(R u101 Z1934 101),Z3105,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R Z908 u2 2),(R u78 Z2365 78),Z3632,(R Z908 u2 2)⟩,⟨(R u121 Z1265 121),(R (R Z2593 u82 82) u98 98),Z4045,(R u121 Z1265 121)⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩,⟨Z2011,Z3168,Z2011,Z2011⟩⟩,⟨⟨(R (R (R Z1013 u4 4) u28 28) u148 148),Z2387,Z3749,(R (R (R Z1013 u4 4) u28 28) u148 148)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2651,Z4085,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1774,(R u121 Z2932 121),Z1774,Z1774⟩,⟨(R u57 Z2070 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R (R Z2169 u74 74) u98 98) u108 108),Z3325,(R u1 Z411 1)⟩,⟨(R u21 Z1131 21),(R Z2434 u79 79),(R Z3908 u72 72),(R u21 Z1131 21)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R u37 (R u21 Z2719 21) 37),Z4125,(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u101 Z1895 101),(R u121 Z2977 121),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u15 Z786 15),Z2332,Z3517,(R u15 Z786 15)⟩,⟨(R u56 Z1192 56),Z2541,(R Z4029 u84 84),(R u56 Z1192 56)⟩,⟨(R u96 Z1586 96),Z2799,Z4147,(R u96 Z1586 96)⟩,⟨(R u37 Z1969 37),(R u57 Z3117 57),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z943,Z2369,Z3644,Z943⟩,⟨Z1294,(R (R Z2615 u59 59) u179 179),Z4054,Z1294⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u57 Z2915 57),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2022,(R (R Z3181 u64 64) u190 190),Z2022,Z2022⟩⟩,⟨⟨(R u21 Z1050 21),(R u15 Z2391 15),Z3769,(R u21 Z1050 21)⟩,⟨(R Z1389 u92 92),(R u60 Z2656 60),(R Z4105 u100 100),(R Z1389 u92 92)⟩,⟨Z1787,(R u121 Z2936 121),Z1787,Z1787⟩,⟨(R u121 Z2093 121),Z3258,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u12 12) u14 14),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3412,(R (R (R Z480 u2 2) u12 12) u14 14)⟩,⟨(R u21 Z1142 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3917 u72 72),(R u21 Z1142 21)⟩,⟨(R u78 Z1545 78),(R u101 (R u85 Z2745 85) 101),Z4131,(R u78 Z1545 78)⟩,⟨Z1905,(R u121 Z2981 121),Z1905,Z1905⟩⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z2343,Z3525,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1235,(R Z2562 u178 178),Z4036,Z1235⟩,⟨(R Z1605 u79 79),(R u56 Z2814 56),Z4158,(R Z1605 u79 79)⟩,⟨(R u37 Z1974 37),(R u121 Z3132 121),(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨Z954,(R u78 Z2373 78),Z3663,Z954⟩,⟨(R (R Z1311 u28 28) u154 154),Z2627,Z4058,(R (R Z1311 u28 28) u154 154)⟩,⟨Z1729,(R u57 Z2924 57),Z1729,Z1729⟩,⟨Z2029,Z3205,Z2029,Z2029⟩⟩,⟨⟨(R u85 Z1073 85),(R u15 Z2398 15),Z3824,(R u85 Z1073 85)⟩,⟨(R Z1470 u157 157),(R u60 Z2661 60),(R Z4109 u100 100),(R Z1470 u157 157)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R u121 Z2942 121),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨Z2122,Z3262,Z2122,Z2122⟩⟩⟩,⟨⟨⟨(R (R Z643 u5 5) u14 14),(R u37 Z2278 37),Z3475,(R (R Z643 u5 5) u14 14)⟩,⟨(R u85 Z1156 85),Z2475,(R Z4020 u84 84),(R u85 Z1156 85)⟩,⟨Z1566,(R u56 Z2767 56),Z4135,Z1566⟩,⟨(R u37 Z1910 37),(R u121 Z3038 121),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z898,Z2358,Z3601,Z898⟩,⟨(R u57 Z1248 57),(R Z2589 u82 82),Z4041,(R u57 Z1248 57)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2850,Z4167,(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R u101 Z1987 101),(R u121 Z3144 121),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R (R (R Z983 u67 67) u81 81) u84 84),Z2382,Z3670,(R (R (R Z983 u67 67) u81 81) u84 84)⟩,⟨(R (R Z1337 u74 74) u92 92),Z2644,Z4064,(R (R Z1337 u74 74) u92 92)⟩,⟨Z1765,(R u57 Z2928 57),Z1765,Z1765⟩,⟨(R (R Z2058 u100 100) u120 120),Z3209,(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩⟩,⟨⟨(R u21 Z1078 21),(R u15 Z2402 15),Z3868,(R u21 Z1078 21)⟩,⟨(R (R Z1521 u14 14) u32 32),(R u60 (R u56 Z2665 56) 60),Z4115,(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u164 164),(R u60 (R u57 Z2949 57) 60),(R (R (R Z1843 u4 4) u44 44) u164 164),(R (R (R Z1843 u4 4) u44 44) u164 164)⟩,⟨(R (R Z2140 u44 44) u170 170),(R u96 Z3300 96),(R (R Z2140 u44 44) u170 170),(R (R Z2140 u44 44) u170 170)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2518309 ok2518309)
